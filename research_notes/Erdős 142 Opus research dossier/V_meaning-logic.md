# V_meaning-logic: adversarial logic and rigor ledger for 08a

**Target:** `08a_meaning_wellposedness_logic.md` (482 lines, read in full). **Checker:** an independent verifier (Opus), separate from the 08a author. **Date:** 2026-11-29.

**Method.**
- Every "[PROVEN, derived here]" argument was re-derived by hand.
- Every number was recomputed in Python (`py -3.12`), and the structural inequalities were tested against the OEIS A003002 b-file (r_3(N) for N ≤ 211).
- The cited primary sources listed below were opened on 2026-11-29. No file other than this ledger was created or edited in the project folder.

**Primary sources opened.**
- **formal-conjectures** `main` @ `d0fda0934a9d`:
  - files `142.lean`, `3.lean`, `139.lean`, `765.lean`, `FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean` and `CONTRIBUTING.md`;
  - the full commit history of `142.lean`, with its contents at `cd70885ba`, `dad14a4a1`, `bf0ea56fa`, `7ee1e6599` and `c252a4105`;
  - via the GitHub API: bodies, events, reviews and diffs of #379, #555, #2834, #3350, #4922, #5628, #5810, #7327, #7590, #7977 and #8176, plus commit `c55b4a316`;
  - `gh search code rothNumberNat` (no hits) and `gh search prs erdos_142 --state open` (none).
- **openai/math** @ `adc7f124`: `Model.lean`, `Conclusions.lean`, `README.md`, and `paper.pdf` (text extracted; Thm 1.1, Cor 1.2 and §1.2 read).
- **mathlib4** `master`: `AP/Three/Defs.lean`, `AP/Three/Behrend.lean`, `Corner/Roth.lean`, `HalesJewett.lean`.
- **erdosproblems.com:**
  - `/142`, live; it reads "This page was last edited 27 November 2026". A Tavily snapshot taken 2026-11-23 still read "04 April 2026".
  - `/3` and `/forum/discuss/142`.
- **arXiv:**
  - abstracts: 2302.05537, 2302.07211 (v1 and current), 2309.02353, 2603.27045, 2406.12290, 0811.3057, 1705.01703, 2402.17995, 2605.13171, 2606.02541, 1808.08449, 1704.03758, 1812.09259, 2501.01634 and math/9805045;
  - full PDF text: 2406.12290, 2501.01634 and 1803.06636;
  - also the msp.org Essential Number Theory page for Bloom–Sisask.
- **Other:**
  - full text: Wilf 1982 (JSTOR scan), HIS85, the Frittaion slides;
  - pages: Simpson's 1999 problem page, OEIS A003002 with its b-file and A065825, Borwein–Crandall (AMS PDF and bibliographies), Ryan (Cambridge Core), the LeanAPAP README, and plby/lean-proofs `Erdos139.lean`.

**Verdict legend.**
- **CORRECT:** the claim survives as stated. Minor wording notes may appear in the fix column.
- **CORRECTED:** the claim is right in substance but has a factual, attribution or logical defect that changes how it should be stated.
- **WRONG:** the claim is false.
- **UNVERIFIED:** I could not settle the claim either way.
- **MISLABELED:** the content is acceptable, but its epistemic tag or its strength (fact vs heuristic) is wrong.

**Tally: 114 claims checked.**

| Verdict | Count |
|---|---|
| CORRECT | 85 |
| CORRECTED | 19 |
| WRONG | 1 |
| MISLABELED | 5 |
| UNVERIFIED | 4 |

In the structured summary, the MISLABELED items are counted under "corrected", giving 24.

---

## Ledger

| ID | Claim as stated | Verdict | Correct version or fix | Evidence or reasoning (brief) |
|---|---|---|---|---|
| F-01 | Current 142.lean quoted verbatim:<br>• `noncomputable abbrev r := Set.IsAPOfLengthFree.maxCard`<br>• `def erdos_142.answer (k : ℕ) : ℕ → ℝ := sorry`<br>• `erdos_142 (k) : r k ~[atTop] answer k`<br>• `variants.lower (hk : 1 < k) : r k =o (N / log N)`<br>• `variants.isTheta`, `variants.three`<br>• `TODO(firsching)` comment | CORRECT | — | Raw file at main `d0fda09` matches the quoted declarations and the docstring gloss ("find f_k with r_k(N)/f_k(N) → 1"). |
| F-02 | Trivially satisfiable: set `answer k := r k`, then reflexivity. The same holds for `isTheta` and `three`. | CORRECT | — | `IsEquivalent.refl` and `isTheta_refl`; both sides carry the same coercion. |
| F-03 | FC definitions:<br>• `IsAPOfLengthWith`: `ENat.card s = l` and `s = {a + n•d ∣ n < l}`<br>• `IsAPOfLengthFree s l := ∀ t ⊆ s, t.IsAPOfLength l → l ≤ 1`<br>• `maxCard` is an sSup over `S ⊆ Icc 1 N`, noncomputable<br>• `maxCard_zero` and `maxCard_one` both equal N<br>• `Finset.maxAPFreeCard`<br>• for l ≥ 2 the cardinality clause forces d ≠ 0 | CORRECT | — | `AP/Basic.lean` read in full. |
| F-04 | CONTRIBUTING.md: filling the answer "*does not* by itself mean that the problem has been solved". It gives the trivial-set example. Meaningfulness is "outside of the scope of this repository". | CORRECT | — | Section "Problems that require answers" (lines 361–378). |
| F-05 | PR #5810:<br>• its "reviewer note" says `r k` "still closes these; per CONTRIBUTING.md that is out of scope"<br>• it switched to `~` (as in files 272 and 507) and replaced `upper` by `isTheta`, since "r_k = o(N)" defeats the linear bound<br>• merged 2026-09-12 | CORRECT | The "Reviewer note" is a paragraph of the PR body written by its author (smmercuri), not a review comment. mo271 approved and merged it. | GitHub API: PR body, the review (mo271 APPROVED), `merged_at` 2026-09-12T16:54Z. |
| F-06 | History dates:<br>• #379 opened 2025-07-15 by mo271; #555 merged 2025-08-27<br>• `bf0ea56fa` on 2025-11-11 (#1187)<br>• #4922 on 2026-08-13; #5628 on 2026-09-11<br>• #7327 merged 2026-10-14<br>• #7590 opened 2026-10-24, closed 2026-11-25<br>• `c55b4a316` on 2026-11-23<br>• #8176 opened 2026-11-22, still open | CORRECT | — | GitHub API metadata for each item, and the commit list of 142.lean. |
| F-07 | "Researcher 10 reports that variants.lower was false at k = 0 before this fix … I did not inspect the pre-fix file." | CORRECT (now verified, extended) | At `dad14a4a1`, `variants.lower (k : ℕ)` had no `hk`. It was false at k = 0 **and** at k = 1, since both give r = N. | File contents at `dad14a4a1` and `bf0ea56fa`; the fix added `(hk : 1 < k)`. |
| F-08 | #4922: `variants.upper … =O answer(sorry)` was closed by the trivial answer N, with a kernel-checked trivial proof attached. | CORRECT | — | The issue body contains a Lean4Web proof by KitaKen1, described as "kernel-checked", with axioms `[propext, Classical.choice, Quot.sound]`. |
| F-09 | #5628 says "Found by a language-model audit… Not reviewed by a human". #7590 says:<br>• after #7327 the type `answer : ℕ → ℝ` ignored k<br>• the statement was then false for every answer, because "r 0 N = N and r 2 N ≤ 1"<br>• Lean negation proofs were supplied<br>• found by Claude Code agents, per its disclosure | CORRECT | — | Issue bodies. The transitivity argument is sound for both `~` and `Θ`: r_0 ~ f and r_2 ~ f together force N ~ O(1), which is false. |
| F-10 | "#7590 … apparently fixed by commit c55b4a316, 'fix: more parameterized answers (#7990)' … I matched the two by commit message and date and did not read the diff." | CORRECTED | The diff does give both 142 answers the parameter `(k : ℕ)`, so the 142 defect was fixed on 2026-11-23. But the commit message says **"Fixes #7977"** (BoltonBailey, "More parametrized answers", closed 2026-11-23), not #7590. #7590 was closed by its own author on 2026-11-25, after a comment noting that its 142, 319 and 321 items "also appear in #7977". | Commit `c55b4a316`: message and patch (files 142, 319, 321, 409). Events and comments of #7590. |
| F-11 | #8176:<br>• reports the same arity defect<br>• proposes `hk : 2 < k`, absent on main<br>• asserts "r_1(N) = 0", contradicting `maxCard_one`<br>• is AI-generated, with local agent file paths in its links | CORRECT | — | The body has `file:///Users/…/.gemini/antigravity/…` links, the line "r_1(N) = 0, r_2(N) = 1", and the proposal `(hk : 2 < k)`. |
| F-12 | PRs #2834 and #3350 were closed unmerged on 2026-03-03, with the title "formally solved `erdos_142.variants.bloom_sisask`". The #3350 body says "Claude Sonnet 4.6 in OpenCode harness" and "Applies the `research formally solved` loophole pattern". | CORRECT | Additions:<br>• #2834 was closed by its own author<br>• #3350 was closed by maintainer mo271, about ten minutes after it was opened<br>• the two bodies are identical | GitHub API events. |
| F-13 | Gaps: "I did not verify what the old `variants.bloom_sisask` stated or why it was removed. It is absent from current main." Also: "PR #3350 explicitly tried a 'loophole pattern' for an earlier #142 variant." | CORRECTED | **There was no old variant.** No version of 142.lean on main ever contained `variants.bloom_sisask`. Both PRs *added* it (+11/−0):<br>`theorem erdos_142.variants.bloom_sisask : ∃ c > 0, r 3 =O[atTop] fun N => N / (log N)^(1+c)`<br>It was tagged `@[category research formally solved using formal_conjectures at "https://www.erdosproblems.com/142"]`, with body `sorry`. So the "loophole" was to self-certify a new statement, proved only by `sorry`, as formally solved, and to give a web page as the place where the proof lives. The statement itself is true (Bloom–Sisask 2020). | PR file diffs, and 142.lean at every historical commit. |
| F-14 | variants.lower follows from OpenAI's `QuantitativeDensityTheorem`:<br>• for k ≥ 3, r_k(N)·log N / N ≤ C·exp(log log N − c·(log log N)^{1+η}) → 0<br>• for k = 2, r_2 = 1<br>• the definitions agree for k ≥ 2 | CORRECT | — | Re-derived. The `Model.lean` statement was checked verbatim; it requires N ≥ 3, so log log N > 0. The definitions agree because for k ≥ 2 FC's set-AP of cardinality k forces d ≥ 1, which matches `HasAP`'s `0 < d`. ∅ is AP-free in both conventions, so the sup is over a nonempty finite family. |
| F-15 | "The same file thus has `erdos_3`, a strictly harder consequence of the same Lean development, marked solved, and `variants.lower` marked open." | CORRECTED | **Not the same file:** `erdos_3` is in 3.lean and `variants.lower` in 142.lean; they share only the repository.<br><br>**"Strictly harder" is asserted without argument, but the direction is right and provable.** For fixed k ≥ 3, let E(k) be "every A with divergent reciprocal sum contains a k-AP". Then:<br>• E(k) holds if and only if Σ_m r_k(2^m)/2^m < ∞<br>• r_k(2^m)/2^m is non-increasing, because r(2N) ≤ 2r(N)<br>• so convergence forces m·r_k(2^m)/2^m → 0, i.e. r_k(N) = o(N/log N)<br><br>Hence FC's own solved `erdos_3` already implies its open `variants.lower`, independently of OpenAI's density bound (proof in Notes, P2). The converse does not follow: a_m = 1/(m log m) is compatible with monotonicity. | Checker derivation: a sparse-block gluing construction plus Olivier's theorem. erdosproblems.com/3: "a bound like N/((log N)(log log N)^2) would be sufficient". |
| F-16 | The name `variants.lower` is inverted: it states an upper bound. The statement comes from the sentence about #3's prize. | CORRECT | — | The 142.lean docstring says "Show that r_k(N) = o_k(N/log N)". The site says Erdős offered "$5000 just for (essentially) showing that r_k(N)=o_k(N/log N) (see [3])". |
| F-17 | Mathlib:<br>• `ThreeAPFree` means ∀ a, b, c ∈ s, a + c = b + b → a = b, and is decidable on finsets<br>• `addRothNumber` is a plain `def` via `Nat.findGreatest`<br>• `rothNumberNat N := addRothNumber (range N)`<br>• `addRothNumber_Ico`<br>• `rothNumberNat_add_le`, whose docstring mentions Fekete<br>• the docstring names Bloom–Sisask 2020 "a significant refinement" and never mentions Kelley–Meka<br>• `rothNumberNat` is a bundled monotone map `ℕ →o ℕ`<br>• product lemma `le_mulRothNumber_product` | CORRECT | — | `Defs.lean` on master (lines 34, 262–284, 314–320, 396–461). A grep finds no "Kelley" or "Meka". |
| F-18 | Mathlib:<br>• `Behrend.roth_lower_bound` holds for all N, with a strict version for N ≥ 4096<br>• the constant 4 is cruder than 2√(2 ln 2) ≈ 2.355<br>• `rothNumberNat_isLittleO_id` is proved via the corners theorem and triangle removal<br>• `exists_mono_homothetic_copy` is called a generalization of van der Waerden's theorem | CORRECT | — | `Behrend.lean` lines 420–488; `Corner/Roth.lean` 189–196; `HalesJewett.lean` lines 43 and 457–460. 2√(2 ln 2) = 2.35482. |
| F-19 | k = 3 bridge: `rothNumberNat N = addRothNumber (Icc 1 N) = r 3 N`. Hence statement (i) is formally reachable from Behrend, the trivial upper bound, the bridge lemma and r_3 ≤ r_k. | CORRECT | — | `Ico 1 (N+1) = Icc 1 N`. `ThreeAPFree` is equivalent to `IsAPOfLengthFree _ 3` on ℕ. A k-AP contains a 3-AP when k ≥ 3. And log r_k ≥ log N − 4√(log N). |
| F-20 | OpenAI:<br>• `HasAP := ∃ a d, 0 < d ∧ ∀ i < k, a + i*d ∈ A`<br>• `extremalNumber` is noncomputable (classical `Finset.sup`)<br>• `QuantitativeDensityBound` and `…Theorem` are as quoted<br>• `Conclusions.lean` proves `QuantitativeDensityTheorem ∧ ReciprocalProgressionTheorem`<br>• the README says "Some of the unformalized results could have issues" | CORRECT | — | Files at `adc7f124`, read in full. |
| F-21 | OpenAI PDF:<br>• Thm 1.1: r_k(N) ≤ C_k·N·exp(−c_k·(log N)^{β_k})<br>• "the exponent is not optimized"<br>• "no improvement of the three-term exponent is claimed"<br>• nonconstant progressions with d > 0, and k ≥ 3 | CORRECT | — | `paper.pdf`, pp. 4–5 (via pdftotext). |
| F-22 | "The OpenAI PDF cites Raghavan as 'obtained', according to researcher 02, which I did not verify." | CORRECT (now verified) | p. 5 reads: "Raghavan subsequently obtained r_3(N) ≤ N exp(−(log N)^{1/6−o(1)}) [38, Theorem 1.4]". | `paper.pdf` §1.2. |
| F-23 | erdosproblems.com/3 and FC 3.lean:<br>• /3 reports a formalised proof and a companion PDF claiming exp(−(log N)^{c_k})·N<br>• /3 says the N/(log N)^C bound is "now known for all k ≥ 3" (see [140])<br>• /3 was last edited 16 Oct 2026<br>• FC 3.lean marks `erdos_3` research solved: "proved by an internal OpenAI model in September 2026 [OAI26]" | CORRECT | — | Page text and 3.lean. |
| F-24 | The Erdős #139 Lean proof imports `Wikipedia.SzemeredisTheorem`. Its header lists "Formal authors: Codex, GPT-5.6 Sol" and "Copyright (c) 2026 Boris Alexeev". FC's 139.lean links it. | CORRECT | Note that the file is a one-line wrapper around `SzemeredisTheorem.szemeredis_theorem`; the actual Szemerédi proof lives in the external library. | `Erdos139.lean` @ `8822f7d`, and the `formal_proof` tag in 139.lean. |
| F-25 | Firsching et al., arXiv:2605.13171, NeurIPS 2026 Datasets and Benchmarks track: 7559 statements, of which 1642 are open; AI proofs and disproofs serve as an auditing mechanism. | CORRECT | — | arXiv abstract and comments field. |
| F-26 | LeanAPAP aims to formalize Kelley–Meka via the Bloom–Sisask exposition, in both the finite-field and the integer case. Content is partial; completion status is [UNVERIFIED]. | CORRECT | — | README: source 2302.07211, "about 3k lines", and the integer case uses Bohr sets with exponent 1/9. |
| F-27 | Takeaway: the documented bug history is first "too weak" (Θ and a trivial O-variant), "then false" (the answer omitted k), "now merely tautology-loopholed". | CORRECTED | This omits the earliest documented defect: from 2025-08-27 to 2025-11-11, `variants.lower` lacked `hk` and was false for k ∈ {0, 1}. Full chronology:<br>• false for k ≤ 1 (fixed by #1187)<br>• too weak (fixed by #5810)<br>• false by arity (introduced by #7327, fixed by #7990)<br>• the loophole, which is permanent | Commit history and the historical file contents. |
| F-28 | Faithfulness verdict:<br>• faithful in the relation (~), the domain (`Icc 1 N`) and non-triviality for k ≥ 2<br>• the answer slot is empty<br>• ill-posed as a benchmark target | CORRECT | — | Consistent with the definitions and CONTRIBUTING.md. The [HEURISTIC] tag is appropriate. |
| F-29 | "It cannot express a negative or corrective answer". Also: "A negative answer cannot be expressed … the formal-conjectures framework has no statement to prove." | MISLABELED | Overstated. The current *value-question slot* cannot hold a negative answer. But the framework can state one as a separate variant once a class of "explicit" functions is formalized, e.g. ¬∃ f ∈ L, r_k ~ f. FC already does this for an analogous problem: 765.lean has `erdos_765.variants.second_term : ¬ (ex(n;C₄) − n^{3/2}/2 − n/4) =O n^{1/2}`. | FC 765.lean, read. |
| F-30 | "No bridging lemma between the two exists"; `gh search code rothNumberNat` returned nothing; no open PR updates `variants.lower`. | CORRECT | — | Re-ran both searches: zero `rothNumberNat` hits in FC, and no open PRs on `erdos_142`. |
| F-31 | Cited Findings header: "[PROVEN] `variants.lower` is probably stale." | MISLABELED | The cited facts are PROVEN. "Probably stale" is a conditional inference, depending on OpenAI's library compiling, and should be tagged [HEURISTIC] or conditional. With F-15, the staleness is in fact provable relative to FC's own solved `erdos_3`. | Label hygiene. |
| B-01 | Kelley–Meka, arXiv:2302.05537: sets of size ≥ 2^{−O((log N)^β)}·N contain a 3-AP. | CORRECT | — | arXiv abstract. |
| B-02 | Bloom–Sisask exposition, arXiv:2302.07211: size ≤ exp(−c(log N)^{1/12})·N; Ess. Number Th. 2 (2023) 15–44. | CORRECT | Add: arXiv **v1** (Feb 2023) stated **1/11**. v2/v3 (2025) and the published ENT abstract (2(1), 15–44, published 31 Dec 2023) state 1/12. Secondary sources that quote 1/11, such as arXiv:2408.02328, inherit it from v1. | arXiv v1 vs current abstract; msp.org ENT page. |
| B-03 | Bloom–Sisask improvement, arXiv:2309.02353: size ≤ exp(−c(log N)^{1/9})·N. | CORRECT | arXiv lists no journal reference; there is a single version, 5 Sep 2023. | arXiv abstract. |
| B-04 | Raghavan, arXiv:2603.27045: size ≤ exp(−c·(log N)^{1/6}·(log log N)^{−1})·N; v1 27 Mar 2026, v3 15 May 2026; no journal reference; tagged [UNVERIFIED]. | CORRECT | — | arXiv abstract and version history. |
| B-05 | EHPS Thm 1.1: r_3(N) ≥ N·2^{−(C+o(1))√(log₂N)} with C = 2√(log₂(24/7)) ≈ 2.667 < 2√2 ≈ 2.828. In natural logs the constant is 2√(ln(24/7)) ≈ 2.220, against Behrend's 2.355. | CORRECT | Add: the authors' pages list the paper as *Duke Math. J.*, to appear. | PDF Thm 1.1. Computed: 2.66654, 2.22004, 2.35482. |
| B-06 | O'Bryant, EJC 18 (2011) P59: the general-k lower bound with n = ⌈log₂k⌉, and the r_3 bound with the constant √360/(eπ^{3/2}). | CORRECT | — | arXiv abstract (logs are base 2). |
| B-07 | Green–Tao: r_4 ≪ N(log N)^{−c} (1705.01703). Leng–Sah–Sawhney: r_k ≪ N·exp(−(log log N)^{c_k}) for k ≥ 5 (2402.17995). | CORRECT | Add: OpenAI PDF §1.2 records 0 < c_k < 1 for LSS; this matters for S-06(3). | arXiv abstracts; `paper.pdf` p. 6. |
| B-08 | "Beating every power of log is known: k = 3 since 2020/2023." | CORRECTED | For k = 3, beating every power of log dates from **Kelley–Meka (Feb 2023)**. Bloom–Sisask 2020 only reached N/(log N)^{1+c}. | erdosproblems.com/3, the Mathlib docstring, OpenAI PDF §1.2, Raghavan's introduction. |
| B-09 | "(i) log r_k(N) ~ log N … is trivially known for all k ≥ 3." | CORRECT | Wording: "classically known". Salem–Spencer 1942 already gives N^{1−c/log log N}, and Behrend 1946 more; neither is trivial. | Standard. |
| B-10 | For k = 3 the exponent-of-saving lies in [1/9, 1/2], or [1/6, 1/2] if Raghavan is right; the exponent is unknown to within a factor of about 3 to 4.5. | CORRECT | — | Re-derived: (1/2)/(1/9) = 4.5 and (1/2)/(1/6) = 3. |
| B-11 | Hierarchy table:<br>• H1′ ⇔ h − A·log log N → ∞ for every A<br>• H2 ⇔ liminf λ > 0<br>• the k = 3 and k ≥ 4 statuses, including "formally only liminf λ_k ≥ 0" | CORRECT | — | Each equivalence re-derived. For H1′, use an A′ > A. |
| B-12 | "H5 with f in a Hardy field ⇒ … H3 … H4 ⇒ H3 ⇒ H1. No reverse implication holds in general." | CORRECTED | Three precisions:<br>• **H3 ⇒ H1 needs θ_k < 1.** h = (log N)/2 has λ → 1 and violates H1. The implication holds here only because Behrend forces θ_k ≤ 1/2.<br>• **H5 + Hardy ⇒ H3** needs log(N/f) and log log N in one Hardy field. That is fine for Hardy's L-field, or for any Hardy field closed under log.<br>• **H5 gives h ~ log(N/f), not the literal c·(log N)^θ form of H4.** The note's "H4-type … whatever shape f has" concedes this. | Logic check. |
| B-13 | The θ-bounds for k = 3: 1/9 ≤ liminf λ_3 ≤ limsup λ_3 ≤ 1/2. | CORRECT | — | Re-derived. |
| B-14 | Weak progress on [Er80]:<br>• ⌈log₂k⌉ ≥ 10, i.e. k ≥ 513, gives r_3 = o(r_k)<br>• telescoping the finite product then gives some j ∈ [3, 512] with liminf r_j/r_{j+1} = 0<br>• the thresholds become 65 under Raghavan and 4097 with exponent 1/12 | CORRECT | — | Re-derived. The rule is that 1/n must be below the upper-bound exponent: n ≥ 10, 7 and 13 respectively, so k ≥ 2^{n−1}+1 = 513, 65 and 4097. The pigeonhole step (a finite product tending to 0 forces some factor to have liminf 0) is valid. |
| B-15 | "I did not find this 'liminf for some j' remark in the literature." | UNVERIFIED | A targeted search by the checker also found nothing. The /142 page (edited 27 Nov 2026) still states the ratio question without this remark. Absence cannot confirm novelty. | Web search; live page. |
| B-16 | The site's framing:<br>• "An asymptotic formula is still far out of reach, even for k=3"<br>• the order of magnitude is asked "(much more reasonably)" in [Er80] and [Va99]<br>• the [Er80] ratio remark | CORRECT | The current page now says "For the current upper bounds on r_k(N), see [3]". The KeMe23/GrTa17/LSS24 sentence was removed in an edit made between 23 and 27 Nov 2026. | Live page (Exa, Parallel) vs the 23 Nov Tavily snapshot. |
| B-17 | Gap heuristic: about four rungs remain, and we are below "Chebyshev level". | CORRECT | — | Heuristic, fairly labeled. |
| B-18 | The OpenAI claim changes nothing at levels H3–H7, and makes "θ_k exists?" non-degenerate for k ≥ 4. | CORRECT | — | Heuristic. |
| C-01 | Wilf 1982 (Monthly 89, 289–292; JSTOR 2321713):<br>• the comparison with exhaustive search<br>• formulas are algorithms, and judgements are time-dependent<br>• the trivial formula Σ_{S_n} 1<br>• Definition 1: Count/List → 0<br>• restriction to superpolynomial f<br>• Definition 2: p-solved<br>• the "log n bits" remark<br>• "no effective solution" for π(n)<br>• Lagarias–Odlyzko as a "true formula", added in proof | CORRECT | — | Full text read. It says (2) "is unacceptable in polite society … just a restatement of the question", and "Added in proof … O(x^{1/2+ε}): a true 'formula' for π(x)". |
| C-02 | Pak (arXiv:1803.06636) "restates Wilf's 'good formulas'" (W1)–(W4), calls them Wilfian, and says (W1) targets at most exponential growth and (W2) polynomial growth. Also: "neither syntactic nor semantic", Conj. 1.1 and Question 1.2. | CORRECTED | (W1) poly(n) and (W2) o(a_n) are Wilf's. **(W3) poly(log n) and (W4) n^{o(1)} are Pak's own additions** ("Let us add two more notions…"). Everything else matches. | PDF §1.1–1.2. |
| C-03 | Klazar, arXiv:1808.08449: an effective formula is an algorithm polynomial in the combined binary size of n and f(n). | CORRECT | — | Abstract. |
| C-04 | Borwein–Crandall, Notices AMS 60(1) (2013) 50–65, DOI 10.1090/noti936: "closed form" is "community-varying and epoch-dependent"; the talks and preprints are titled "…Why They Matter". | CORRECT | — | AMS PDF; Borwein bibliography (2010 CARMA talks). |
| C-05 | Chow, Monthly 106(5) (1999) 440–448, arXiv:math/9805045: the EL numbers. | CORRECT | Bibliographic data confirmed, DOI 10.2307/2589148. The EL definition is in the paper body, not in the abstract. | arXiv; bibliographic listing. |
| C-06 | Hardy's L-functions; a Hardy field is a field of germs closed under differentiation "in which every element is eventually positive, negative or zero". | CORRECT | Minor: the sign property follows from the definition rather than being part of it. | Standard. |
| C-07 | "Wilf's framework does not apply directly to r_k. r_k(N) ≤ N has polynomial growth, which is exactly the class Wilf excluded." | CORRECTED | Wilf restricted to superpolynomial f **only for Definition 2** (p-solved). Definition 1 (Count/List → 0) has no growth restriction. The deeper mismatch is that r_k(N) is a maximum, not the count of a natural family S_N, although OEIS notes it is the counting function of A065825's values. | Wilf pp. 290–291. |
| C-08 | "π(x) has both (the Lagarias–Odlyzko algorithm and the prime number theorem), while r_k has neither." | CORRECTED | π(x) has a Wilf-effective O(x^{1/2+ε}) algorithm. That is not (W3), (W4) or PIO; whether π has a (W4) formula is Pak's open Question 1.2. So "both" holds only for the weaker algorithmic notion, not for the poly(log N) notion that the note uses as its main exact-algorithm benchmark. The logical independence of the two achievements is right. | Wilf, "Added in proof"; Pak, Question 1.2. |
| C-09 | "Pak's (W2): time o(r_k(N)), i.e. sublinear in N." | CORRECTED | o(r_k(N)) is strictly stronger than o(N), because r_k(N) ≤ N·exp(−c(log N)^{1/9}). | Definition. |
| C-10 | A menu of formalizations of "explicit f": the L-class, o-minimal classes, finite-parameter families, asymptotic Wilfian formulas, exact Wilfian formulas. | CORRECT | — | Heuristic; each item is a well-defined statement. |
| C-11 | Approximation-factor view: H1 is an N^{o(1)}-factor approximation, e.g. by N·exp(−C√(log N)); H5 a constant factor; H6 a 1+o(1) factor. | CORRECT | — | Re-derived. |
| C-12 | "The constant in any formula is 'limit-computable' … θ_k is a Δ⁰₂ real." | CORRECTED | **θ_k:** correct, as the limit of the uniformly computable λ_k(N).<br>**c_k under H4:** also Δ⁰₂, but the note gives no argument. One works: log c_k = lim (2·log h_k(N′) − log h_k(N)) with N′ = ⌊exp(√(log N))⌋ (Notes, P5).<br>**"Any formula" is too broad:** a parameter fixed only implicitly by a Π⁰₃ condition is arithmetical, but need not be Δ⁰₂ without such an argument. | Checker derivation. |
| C-13 | Wilf's Σ1 and `answer k := r k` are the same object, 44 years apart. | CORRECT | — | 1982 to 2026. |
| D-01 | r_k is primitive recursive and computable by brute force in 2^N·poly(N) time. | CORRECT | — | Standard. |
| D-02 | OEIS A003002:<br>• the b-file covers n = 0..211, with a(211) = 43<br>• it credits Dybizbański, EJC 19(2) (2012) P15, for the first 120 terms<br>• it is the counting function of A065825 | CORRECT | The b-file is by Fausto A. C. Cariboni. | OEIS pages; b-file downloaded. |
| D-03 | GGK Survey II (arXiv:2501.01634):<br>• general IP is NP-complete, and their IP packages could not solve the instances<br>• the problem is a maximum independent set in a 3-uniform hypergraph, which is hard to approximate<br>• "It is possible that our particular instance is easier" | CORRECT | GGK themselves give exact values to n = 186, by "intelligent backtracking". | PDF lines 937–1197. |
| D-04 | Meeks–Treglown (1704.03758) and Edwards–Noble (1812.09259):<br>• APX-hardness for 3-variable equations<br>• NP-completeness of the progression-free proportion problem<br>• extension to all linear equations and to polynomially bounded sets<br>• #P-completeness of counting | CORRECT | The Meeks–Treglown abstract itself states no specific hardness results; the summary is Edwards–Noble's account of them. | Abstracts. |
| D-05 | Mahaney, JCSS 25(2) (1982) 130–143; the tally case is a special case. | CORRECT | Standard [CONSENSUS]. Berman (1978) had already proved the tally case. | Consensus; not re-opened. |
| D-06 | "HIS85: there is a sparse (equivalently, tally) set in NP − P iff E ≠ NE. This relies on Book (1974) for the direction 'E = NE ⇒ every sparse NP set is in P'." | CORRECTED | The equivalence is right: HIS's EXPTIME is ∪_c TIME[2^{cn}], i.e. E. **The attribution is inverted:**<br>• HIS85 cite Book (1974) and Book–Wrathall–Selman–Dobkin (1978) for the other direction, NE ≠ E ⇒ a tally set in NP − P.<br>• The converse, E = NE ⇒ every sparse NP set is in P, is HIS's own argument.<br>• For the tally set T_k, the direction actually needed follows easily by translating between unary and binary.<br>The conclusion is unaffected. | HIS85 PDF, Theorem 1 and Corollary 4. |
| D-07 | Tally encoding:<br>• T_k = {1^{⟨N,m⟩} : r_k(N) ≥ m} with ⟨N,m⟩ = (N+m)² + m<br>• T_k ∈ NP and is tally<br>• if T_k were NP-complete then P = NP<br>• if E = NE then T_k ∈ P, giving a poly(N) algorithm<br>• so no (W1) formula ⇒ E ≠ NE ⇒ P ≠ NP | CORRECT | This is precise for many-one reductions. | The pairing is injective, since (s+1)² > s² + s ≥ s² + m. The verifier runs in time polynomial in the input length. P = NP ⇒ E = NE by padding. |
| D-08 | The binary language lies in NE; a (W3)/PIO formula would put it in P; NE-hardness would block P, since P ⊊ E ⊆ NE. | CORRECT | — | Time hierarchy theorem. |
| D-09 | "[HEURISTIC] No better algorithms are known. I know of no algorithm for r_3(N) faster than 2^{cN} with c < 1, i.e. 2^{o(N)} … Enumerating all 3AP-free subsets is hopeless, since there are at least 2^{r_3(N)} … of them." | **WRONG** | **A 2^{o(N)} exact algorithm follows from Roth/Szemerédi alone.**<br>• For m = 1, 2, …, test every m-subset of [N], and stop at the first m with no AP-free subset; that m is r_k(N)+1.<br>• The cost is at most Σ_{m ≤ r+1} C(N,m)·poly(N) ≤ 2^{N·H₂((r_k(N)+1)/N)+O(log N)}. This is 2^{o(N)} because r_k(N) = o(N).<br>• For k = 3 with Bloom–Sisask, the exponent is about r_3·log₂(eN/r_3) ≤ N·exp(−c(log N)^{1/9})·O(√(log N)), i.e. 2^{N^{1−o(1)}}.<br>• Backtracking over AP-free sets obeys the same bound, since every AP-free subset has size ≤ r. So even enumerating all of them is subexponential.<br><br>Still open: 2^{N^{1−ε}} for a fixed ε, which this method cannot reach because r_3 ≥ N·exp(−C√(log N)), and poly(N). Note also that "2^{cN} with c < 1" and "2^{o(N)}" are different classes. | Checker derivation (Notes, P1). N·H₂((r+1)/N) = 46.2, 85.5, 119.3 and 155.9 at N = 50, 100, 150 and 211 (OEIS values), already below N. |
| D-10 | "The 'dense interval' instance [N] is … structurally barred from being NP-hard." | MISLABELED | It is barred only conditionally. A sparse or tally NP-hard set under many-one reductions exists iff P = NP (Mahaney/Berman). The Takeaway states the conditional correctly; this bullet drops it. | Mahaney. |
| D-11 | An asymptotic formula would not give an algorithm, and vice versa; #142 is only the analytic question. | CORRECT | — | Heuristic. |
| E-01 | Arithmetical classification:<br>• explicit bounds are Π⁰₁, lower bounds too since "∃S ⊆ [N]" is bounded<br>• H5 is Σ⁰₂; H6 is Π⁰₃; H3 is Π⁰₃<br>• "∃e in an r.e. class with r_k ~ f_e" is Σ⁰₄<br>• real parameters reduce to an arithmetical statement | CORRECT | — | Re-derived. "≤" between computable reals is Π⁰₁, and C may be taken rational. |
| E-02 | Subadditivity gives r_k(qM+s) ≤ q·r_k(M) + s, so r_k(M) ≤ εM implies r_k(N) ≤ 2εN for N ≥ M/ε. Hence H0 ⇔ ∀ε ∃M: r_k(M) ≤ εM, which is Π⁰₂. | CORRECT | — | r(N) ≤ q·εM + s ≤ εN + M ≤ 2εN. |
| E-03 | Simpson 1999: van der Waerden's theorem is provable in RCA₀ "using a method of Shelah"; for Szemerédi's upper-density theorem "Essentially nothing is known", and ACA₀-provability is unknown. | CORRECT | Quotes verified; the page is dated 1999-12-15. | sgslogic.net page. |
| E-04 | Takeaway: "Van der Waerden's theorem is provable in RCA₀ via Shelah." | CORRECTED | **This holds for the *finite* vdW theorem** (Frittaion: "Folklore"). The infinite form that Simpson displays reads "one of the colors contains arithmetic progressions of arbitrary finite length":<br>• it implies the infinite pigeonhole principle RT¹_{<∞}<br>• Frittaion's slide 11 states that over RCA₀ (even RCA₀*) it is **equivalent to BΣ⁰₂**<br>• IΣ₁ does not prove BΣ₂, so that form is **not** provable in RCA₀<br><br>Simpson's sentence is imprecise, and the note inherited it. Szemerédi's density form has no such issue: a single set is given, so no colour has to be chosen. | Frittaion slides pp. 9–11; the standard equivalence RT¹_{<∞} ↔ BΣ⁰₂ over RCA₀ (Hirst). |
| E-05 | Frittaion:<br>• finite vdW is provable in RCA₀ ("Folklore")<br>• Gowers: W(r,l) ≤ 2^{2^{r^{2^{2^{l+9}}}}}<br>• provability in EFA is only conjectured<br>• exponential lower bounds rule out bounded arithmetic | CORRECT | — | Slides pp. 9–10. |
| E-06 | Fox–Hunter, arXiv:2606.02541: w(k;3) > 2^{k·log*k/4}. | CORRECT | — | Abstract (v1, 1 Jun 2026). |
| E-07 | Fox–Hunter tagged [PROVEN]. | MISLABELED | It is a single-version preprint from June 2026. Under the note's own legend, where unrefereed means [UNVERIFIED] (as applied to Raghavan), it should read "[UNVERIFIED — unrefereed preprint, abstract verified]". | Label consistency. |
| E-08 | Avigad–Towsner: Furstenberg's structure-theorem proof can be carried out in ID₁ [UNVERIFIED]. | UNVERIFIED | Not checked by me either. The related paper exists: Avigad–Towsner, "Metastability in the Furstenberg–Zimmer tower", Fund. Math. 2010, cited in Ryan's bibliography. | — |
| E-09 | Friedman's grand conjecture (FOM, April 1999): "Friedman's 'grand conjecture' would predict that any proof formalizes in EFA." | CORRECTED | The conjecture predicts that the finitary *theorem* is provable in EFA, not that any given *proof* formalizes there. | Avigad, Philos. Math. 11 (2003) 257–284. |
| E-10 | Ryan, Rev. Symb. Logic 16(3) (2023) 700–739. | CORRECT | Published online 3 Dec 2021; DOI 10.1017/S1755020321000538. | Cambridge Core. |
| E-11 | Independence risk is low but not provably zero; Π⁰₃ sentences can be independent. | CORRECT | — | Heuristic, fairly labeled. |
| E-12 | Szemerédi's finite theorem is Π⁰₂, and its density form follows from it in RCA₀. So Simpson's ACA₀ question reduces to whether PA proves the finite version. | CORRECT | **Strengthen: this is an equivalence.** Over RCA₀ the density form also implies the finite form: glue finite counterexamples into blocks [P_m, P_m + L_m) with P_m ≥ L_m + 2(P_{m−1} + L_{m−1}). Since ACA₀ is conservative over PA, ACA₀ ⊢ density form ⇔ PA ⊢ finite form. | Checker derivation (the same gluing as in P2). |
| E-13 | PA-provability of the finite theorem is "very likely given Szemerédi's original Ackermann-bounded combinatorial proof" [UNVERIFIED]. | UNVERIFIED | Plausible. Gowers's elementary-recursive bounds even suggest EFA, but even vdW in EFA is only conjectured (Frittaion). No formal confirmation was found. | — |
| E-14 | Lean proofs (dependent type theory with choice) say nothing about RCA₀, EFA or the effectivity of constants. | CORRECT | — | — |
| S-01 | Structural constraints:<br>• (a) monotone and 1-Lipschitz<br>• (b) subadditive<br>• (c) r((2M−1)N) ≥ r(M)·r(N), by a digit-splitting proof<br>• (d) reflection, translation and dilation symmetries | CORRECT | — | Proof of (c) re-checked: no carries can occur, because a_i + a_{i+2} − 2a_{i+1} has absolute value ≤ 2M − 2. On the OEIS data for N ≤ 211 there are zero violations of (a), (b) or (c). |
| S-02 | H(x) := h(e^x) is approximately subadditive, so H(x)/x converges by Fekete, to 0 by Behrend; this is just H1 again. | CORRECT | It needs the coarse-Lipschitz bound h(N′) − h(N) ∈ [−log 2, log 2] for N ≤ N′ ≤ 2N, which follows from (a) and (b). The conclusion follows directly from Behrend anyway. | Re-derived. |
| S-03 | δ(N) := h(2N) − h(N) lies in [0, log 2]. | CORRECT | — | On the data, the maximum δ is 0.470 for N ≤ 105. |
| S-04 | Telescoping along N_j = 2^j·N₀ gives Σδ = O(J^{1/⌈log₂k⌉}), so #{j < J : δ > ε} = o(J). | CORRECT | Wording: "δ(N) → 0 for every N" should read "δ(N) → 0 as N → ∞ through all N". Given subadditivity, r(2N) ~ 2r(N) does imply full regular variation of index 1. | Re-derived. |
| S-05 | Subsequence asymptotics upgrade to full asymptotics along N_{j+1}/N_j → 1 when f is regularly varying of index 1; lacunary sequences need regular variation of r itself. | CORRECT | — | Uniform convergence theorem. N·exp(−c(log N)^θ) with θ < 1 is regularly varying of index 1. |
| S-06 | "No formula of type X" exclusions (1)–(6), including the EHPS threshold 2.220 and the k ≥ 4 windows. | CORRECT | Precision for (3): before 2026, Green–Tao excludes only A < c₄ for k = 4. For k ≥ 5, LSS (with 0 < c_k < 1) excludes only A ≤ 0. So "only exclude small A" is loose. | Each case re-derived. |
| S-07 | The greedy set {n : base-3 digits in {0,1}} has ratio 1 at N = 3^j and 2^{1−log 2/log 3} ≈ 1.29 at N = 2·3^j. | CORRECT | This counts n ∈ [0, N). | Computed 1.29152 for j = 3 to 6. |
| S-08 | Takeaway: "They do **not** force r_k(2N)/r_k(N) → 2 (regular variation) or the existence of θ_k." | MISLABELED | Stated as a fact, but the note's own inference reads "[HEURISTIC; I have no counterexample of the specific form]". It should say "are not known to force". | Internal inconsistency. |
| S-09 | Forum: jleng01 asked on 09 Aug 2026, "Is there a good reason why we should expect an asymptotic at all (and not merely one on a subsequence of N's)?"; it is the only comment. | CORRECT | "Posting is now suspended" was not checked. | `forum/discuss/142`. |
| S-10 | Regular variation, r_k(2N) ~ 2r_k(N), is "believed open" [UNVERIFIED]. | UNVERIFIED | No source found either way. | — |
| S-11 | A003002(n) equals the k with A065825(k) ≤ n < A065825(k+1). | CORRECT | — | OEIS comment (Shreevatsa R, 2009). |
| K-01 | Conventions: FC gives r_0 = r_1 = N, OpenAI gives r_0 = r_1 = 0, and both give r_2 = min(N, 1). | CORRECT | — | `HasAP A 0` holds for every A, since ∀ i < 0 is vacuous (take d = 1), so the filter is empty and `Finset.sup ∅ = 0`. `HasAP A 1` holds iff A ≠ ∅. |
| K-02 | ℤ/Mℤ vs [N]:<br>• r_3(ℤ/Mℤ) ≤ r_3(M)<br>• [0, N) embeds 3AP-isomorphically into ℤ/(2N−1)ℤ<br>• hence r_3(N) ≤ r_3(ℤ/(2N−1)ℤ) ≤ r_3(2N−1) ≤ 2r_3(N) | CORRECT | — | Proof re-checked; a brute-force computation for N ≤ 11 agrees. |
| K-03 | "'Prove an asymptotic formula' is the one level of the hierarchy at which the precise domain matters." | CORRECTED | It is the **lowest** such level. H6, H7 and exact values (H8) all depend on ℤ/Nℤ vs [N]. {1..N} vs {0..N} shifts r by at most 1, which matters only for error terms finer than 1/r_k(N). | — |
| K-04 | "Mathlib's ThreeAPFree excludes only a = b = c." | CORRECTED | Backwards: ThreeAPFree *permits* only the trivial solutions a = b = c (a + c = 2b ⇒ a = b), and so excludes every non-trivial one. | `Defs.lean`. |
| K-05 | Uniformity in k is unspecified; the formal shape is ∀k ∃f, via a per-k answer. | CORRECT | — | — |
| K-06 | #8176's "r_1 = 0" matches OpenAI's convention and contradicts FC's `maxCard_one`. | CORRECT | — | — |
| W-01 | "Hardy fields as the 'judge' … Equivalently, 'explicit' could be defined as 'definable in an o-minimal structure'." | CORRECTED | **Not equivalent.** Germs definable in o-minimal structures such as ℝ_{an,exp} strictly extend Hardy's L-field; Q3 itself says "slightly broader". And "definable in some o-minimal structure" is not one class: there is no largest o-minimal expansion of ℝ, so a structure must be fixed. | — |
| W-02 | "Opposite question … Q6 shows that set is log-sparse." | CORRECTED | Q6's chain argument only bounds bad scales along each chain N₀·2^j. That does not control all N: making j = 0 bad for every odd N₀ is consistent with it. The conclusion, that {N : δ(N) > ε} has logarithmic density 0, is true, but needs a block-average argument (Notes, P4). | Checker derivation. |
| W-03 | Data cannot see the asymptotics: ln 211 ≈ 5.35, (ln 211)^{1/9} ≈ 1.20, (ln 211)^{1/2} ≈ 2.31. | CORRECT | — | Computed 5.3519, 1.2049, 2.3134. |
| W-04 | Inverse problem: r_3 is the counting function of A065825, so under regular variation the asymptotics invert. | CORRECT | — | OEIS. |
| W-05 | "PR #3350 … attempted to apply a 'research formally solved loophole pattern' to a #142 variant and was rejected." | CORRECTED | See F-13. The PR *created* the variant, self-tagged it as solved with a `sorry` proof and a web page as the "proof" location, and a maintainer closed it about ten minutes after it was opened. | GitHub API. |
| W-06 | Distorted readings: "log r_k ~ log N" and "N − r_k ~ N" are trivially true asymptotic formulas. | CORRECT | — | — |
| W-07 | Prizes: $1000 [Er97c], $10000 [Er81], and $5000 via #3; the site calls the $1000 "odd". | CORRECT | — | Live page. |
| W-08 | Mixed reactions: RaziqStark and satsun93 marked #142 both "Looks difficult" and "Looks tractable". | CORRECT | — | Live page reaction lists. |
| W-09 | Fetch log: /142 last edited 27 Nov 2026; /3 last edited 16 Oct 2026; FC main at `d0fda09`; 142.lean last changed by `c55b4a316` on 2026-11-23. | CORRECT | — | A live fetch shows "This page was last edited 27 November 2026". A Tavily snapshot from 2026-11-23 still showed 04 April 2026, so the edit fell in between. |
| W-10 | An uncomputable-constant world is consistent with everything known. | CORRECT | — | Speculative and fairly labeled. θ_k is Δ⁰₂, and nothing excludes it being non-computable. |

---

## Logical gaps and fallacies

1. **A false "nothing better is known" claim** (D-09). Hedging does not make it acceptable. The note's own premises (r_k = o(N), Q2) imply a 2^{o(N)} exact algorithm in one line. This is the only outright refuted claim. It also undercuts the "Enumerating all 3AP-free subsets is hopeless" sentence: that enumeration is 2^{O(r_3(N)·h_3(N))} = 2^{N^{1−o(1)}}, which is subexponential.
2. **An unproved strength comparison, inside a misplaced file reference** (F-15).
   - "The same file" is false: the statements sit in 3.lean and 142.lean.
   - "Strictly harder" was asserted with no argument. The direction turns out to be provable (P2), but as written it is an argument from authority.
3. **Inherited imprecision from a source** (E-04).
   - The note relays Simpson's "vdW is provable in RCA₀" without separating the finite and infinite forms.
   - Its own second source (Frittaion, slide 11) states that the infinite form is equivalent to BΣ⁰₂, which RCA₀ cannot prove.
   - This is a fallacy of equivocation between two statements that share the name "van der Waerden's theorem".
4. **Inverted attribution of the two directions of a biconditional** (D-06). The main argument survives, because the tally case needs only the easy direction. But a reader checking HIS85 would find the citation backwards.
5. **Conclusions stated more strongly than the argument supports:**
   - S-08: "do **not** force", with no counterexample;
   - W-02: "Q6 shows … log-sparse", whose chain argument does not cover all N;
   - D-10: "structurally barred", with the P ≠ NP condition dropped;
   - F-29: "cannot be expressed", although FC #765 states a negated asymptotic variant.
6. **Hidden premises in implications** (B-12).
   - H3 ⇒ H1 needs θ < 1.
   - H5 + Hardy ⇒ H3 needs a Hardy field closed under log.
   - The note lists "H4 ⇒ H3 ⇒ H1" as plain implications.
7. **Overgeneralization** (C-12). "The constant in *any* formula is limit-computable" is shown only for θ_k. For c_k it is true but unproved in the note. For arbitrary implicitly defined parameters it is not established.
8. **Equivalence asserted where the note itself said "broader"** (W-01). The note contradicts itself: Q3 says the o-minimal class is "slightly broader", while the weird-angles list says "equivalently".
9. **False presupposition** (F-13, W-05). The Gaps question "what did the old `variants.bloom_sisask` state, and why was it removed?" presupposes a variant that never existed on main.
10. **Chronology gap** (F-27). The bug-history narrative omits the first documented falsity (`variants.lower` at k ≤ 1), which happens to be the very statement the note later calls stale.
11. **Inconsistent evidence standard** (E-07). Fox–Hunter (an unrefereed 2026 preprint) is tagged [PROVEN], while Raghavan (an unrefereed 2026 preprint) is tagged [UNVERIFIED].
    - Likewise, Bloom–Sisask's 1/9 (arXiv only) is tagged [PROVEN] in Q2.
    - The legend defines [PROVEN] as "theorem with a citation" and [UNVERIFIED] as "rests on an unrefereed claim". These overlap, so the tags are applied ad hoc.
12. **Attribution slips:**
    - C-02: (W3) and (W4) are Pak's, not Wilf's;
    - F-10: the fixing commit references #7977;
    - B-08: every power of log dates from 2023, not 2020.
13. **Precision slips that do not change conclusions:**
    - C-07: Wilf's growth restriction applies only to his Definition 2;
    - C-08: π(x) "has both" only in the weak sense;
    - C-09: o(r_k) is not "sublinear";
    - K-03: H6 is the "lowest" level at which the domain matters, not "the one";
    - K-04: the ThreeAPFree wording is backwards;
    - E-09: Friedman's conjecture concerns theorems, not proofs.
14. **No game-theoretic, Bayesian or decision-theoretic claims appear in 08a.** Those belong to 08b. The nearest item is the "benchmark gaming" angle, which is factual (F-12, F-13).

## Ideas that survive scrutiny (and why)

- **The Lean statement is formally trivial, and the answer-slot loophole is acknowledged policy** (F-01–F-04). The quotes were checked verbatim, and reflexivity closes all three value statements.
- **The hierarchy H0–H8 and its status table** (B-10, B-11, B-13). Each equivalence was re-derived; only the H3 ⇒ H1 premise needed a fix. The key quantitative message stands: #142 demands h_k(N) to within additive o(1), while its exponent is known only within a factor of 3 to 4.5.
- **`variants.lower` is stale** (F-14, F-15). It follows from OpenAI's Lean bound, and now also from FC's own solved `erdos_3`, by an elementary argument (P2). This is the most actionable formalization finding.
- **The k-convention clash** (K-01, F-11). FC gives r_0 = r_1 = N and OpenAI gives r_0 = r_1 = 0; #8176 asserts the OpenAI value against FC's own lemma. Verified from the definitions.
- **The tally-language corollaries** (D-07, D-08). These are clean and correct: a proof that no poly(N) algorithm exists would yield E ≠ NE, hence P ≠ NP. NP-completeness of T_k would yield P = NP. If E = NE, a poly(N) algorithm exists.
- **The arithmetical-hierarchy placement** (E-01), and **the subadditivity collapse of H0 to Π⁰₂** (E-02). Both correct.
- **"θ_k exists" as a well-posed value question that resists the loophole.** The trivial answer `limUnder …` still requires proving that the limit converges. This is a good design suggestion for FC.
- **The structural constraints (a)–(d), including the product inequality** (S-01). Proved, and confirmed on all OEIS data.
- **Averaging over doubling scales** (S-03, S-04), and **the subsequence-to-full upgrade criterion** (S-05). A precise and correct reformulation of the forum question.
- **"No formula of type X" exclusions** (S-06). All six were checked.
- **The [Er80] weak progress** (B-14). Some j ∈ [3, 512] has liminf r_j/r_{j+1} = 0, with thresholds 513, 65 and 4097. The mathematics is correct; novelty is unverified.
- **The cyclic-vs-interval sandwich** (K-02), and the point that the domain first matters at H6.
- **Δ⁰₂-ness of θ_k**, and the coherent "asymptotic formula with a non-computable constant" scenario (C-12, W-10).
- **Wilf's Σ1 equals the Lean `answer := r k`** (C-01, C-13). The quotation and the analogy both hold.

## Ideas that fail (and why)

- **"No algorithm faster than 2^{cN}, c < 1, i.e. 2^{o(N)}, is known"** (D-09). Refuted by an elementary subexponential algorithm (P1).
- **"vdW is provable in RCA₀" stated without qualification** (E-04). False for the infinite colour-class form, which is equivalent to BΣ⁰₂.
- **"A negative answer cannot be expressed"** (F-29). Only the value slot is limited; FC already states negated asymptotic variants (765.lean).
- **"Equivalently, definable in an o-minimal structure"** (W-01). These are different classes, and the note contradicts its own Q3.
- **"The same file has erdos_3 … marked solved"** (F-15). They are different files. The "strictly harder" direction is salvageable only with P2.
- **"The old variants.bloom_sisask … removed"** (F-13). It never existed on main.
- **"Beating every power of log … since 2020"** (B-08). That dates from 2023.
- **"Pak restates Wilf's (W1)–(W4)"** (C-02). (W3) and (W4) are Pak's.
- **"π(x) has both"** (C-08). True only for the Wilf-effective notion, not for (W3), (W4) or PIO.
- **"Book (1974) for E = NE ⇒ sparse NP ⊆ P"** (D-06). The attribution is inverted.
- **"Q6 shows that set is log-sparse"** (W-02). The conclusion is true but needs P4.
- **"They do not force regular variation or θ_k"** (S-08). Unproven; there is no counterexample.
- **"The constant in any formula is limit-computable"** (C-12). Overbroad.

## Notes for the report writer

**Highest-priority corrections**, in order: D-09, F-15 and F-13, E-04, D-06, B-08, C-02, W-01, F-10, then the MISLABELED items (F-29, F-31, D-10, E-07, S-08).

**Proof sketches for the checker's derivations** (please mark these "derived by the verifier"):

- **P1. A subexponential exact algorithm.** For m = 1, 2, …, test all m-subsets of [N] for k-AP-freeness, and stop at the first failure, m = r_k(N)+1. The property is closed under taking subsets, so this is correct.
  - The work is at most Σ_{m≤r+1} C(N,m)·O(N²) ≤ 2^{N·H₂((r+1)/N)}·O(N³) when (r+1)/N ≤ 1/2.
  - Szemerédi gives r = o(N), hence 2^{o(N)}.
  - For k = 3 with Bloom–Sisask, using H₂(x) ≤ x·log₂(e/x) and h_3 = O(√(log N)), the exponent is at most N·exp(−c(log N)^{1/9})·O(√(log N)).
  - The method cannot go below 2^{r_3} ≥ 2^{N·exp(−2.23√(log N))}.
  - Computed at the OEIS frontier: N·H₂ = 155.9 at N = 211, already below N.
- **P2. Erdős #3(k) ⇔ Σ_m r_k(2^m)/2^m < ∞, and therefore #3 ⇒ `variants.lower`.** Write a_m = r_k(2^m)/2^m.
  - (⇐) A k-AP-free A has Σ_{a∈A} 1/a ≤ Σ_m a_m, by translation invariance on each [2^m, 2^{m+1}).
  - (⇒) Take extremal k-AP-free sets A_m ⊆ [L_m] with L_m = 4^m. Translate each into a block [P_m, P_m + L_m), where P_m = L_m + 2Q_{m−1}, Q_m = P_m + L_m and Q_0 = 0.
    - Let x < y < z be a 3-AP in the union. If y and z lie in different blocks, then z < 2y < 2Q_{b(z)−1} < P_{b(z)}, a contradiction. If y and z share block m and x lies in an earlier block, then x = 2y − z ≥ P_m − L_m + 1 > Q_{m−1}, a contradiction.
    - So every 3-AP, and hence every k-AP for k ≥ 3, lies in one block, and the union is k-AP-free.
    - Q_m ≤ 4L_m by induction, so Σ 1/a ≥ (1/4)·Σ_m r_k(4^m)/4^m.
    - Because a_m is non-increasing (r(2N) ≤ 2r(N)), Σ_m a_m and Σ_m a_{2m} converge together.
  - If the series converges, then (m/2)·a_m ≤ Σ_{j=⌈m/2⌉}^{m} a_j → 0, so r_k(N) = o(N/log N).
  - This makes the "$5000 for (essentially) o(N/log N)" remark on the site precise. It also shows FC is internally inconsistent: `erdos_3` is research solved, while `variants.lower`, a consequence of it, is research open.
- **P3. vdW and BΣ⁰₂.** The infinite colour-class vdW implies RT¹_{<∞}, because the chosen colour class is infinite. RT¹_{<∞} ↔ BΣ⁰₂ over RCA₀ (Hirst), and IΣ₁ does not prove BΣ₂. Frittaion's slide 11 states the full equivalence. Only the finite vdW theorem is in RCA₀.
- **P4. Logarithmic density 0 of the bad doubling scales.**
  - Let A(X) be the mean of h over [X, 2X).
  - Since h(N+1) − h(N) is at most 1/r(N) + 1/N in absolute value, the mean of δ over [X, 2X) equals A(2X) − A(X) + O(1/r(X)).
  - Telescoping over X = 2^j·X₀ gives Σ_{j<J} (fraction of [2^j X₀, 2^{j+1} X₀) with δ > ε) = O(√J/ε) for k = 3, which is o(log X).
- **P5. Why c_k is Δ⁰₂ under H4.** If log h = a + θ·L + o(1) with L = log log N, then choose N′ with L(N′) = L(N)/2, i.e. N′ = exp(√(log N)). Then 2·log h(N′) − log h(N) = a + o(1), so a = log c_k is the limit of a computable sequence.

**Safe to cite as verified, with exact values:**
- **Numerical constants:**
  - EHPS: C = 2√(log₂(24/7)) = 2.66654, or 2.22004 in natural logs; Behrend 2√(2 ln 2) = 2.35482. EHPS is listed as *Duke Math. J.*, to appear.
  - The greedy-set ratio 2^{1−log 2/log 3} = 1.29152.
  - (ln 211)^{1/9} = 1.2049 and (ln 211)^{1/2} = 2.3134.
  - The thresholds 513, 65 and 4097.
  - OEIS: a(211) = 43, with the b-file covering n = 0..211.
- **Repository and site facts:**
  - All formal-conjectures issue and PR dates and quotes, except that #7990 fixes #7977.
  - The OpenAI Lean definitions and PDF quotes, including "Raghavan subsequently obtained … 1/6−o(1)" and "0 < c_k < 1" for LSS.
  - Simpson's and Frittaion's quotes.
  - The HIS85 theorem, taking care over which direction is attributed to whom.

**Version trap.** The Bloom–Sisask exposition's arXiv v1 abstract said 1/11; the current arXiv versions and the published ENT 2023 abstract say 1/12. Cite 1/12 for refereed Kelley–Meka-type results, and expect secondary sources to say 1/11.

**A useful precedent the note missed.** FC's Erdős #765 ("Give an asymptotic formula for ex(n; C₄)") is a value question formalized with its explicit answer, `~[atTop] n^{3/2}/2`, tagged research solved with a formal proof. It also carries a negated second-order variant. This shows concretely:
- what a "solved #142" would look like in FC;
- that corrective or negative answers are expressible as ¬-variants.

**Suggested rephrasings:**
- "a 2^{o(N)} exact algorithm is elementary; whether 2^{N^{1−ε}} or poly(N) is achievable is open, and a proof that poly(N) is impossible would separate E from NE";
- "the finite van der Waerden theorem is provable in RCA₀; the infinite form is equivalent to BΣ⁰₂";
- "the current value-question formalism cannot register a negative answer; a separate negated variant could".

**Scope notes:**
- Cross-references to researchers 02, 04, 08b, 10 and 14 were not checked; they belong to other ledgers.
- Mathlib was checked at current `master`, not at the commit pinned in the note; the cited content was unchanged.
- No numbers or claims were taken from model memory without a source.
