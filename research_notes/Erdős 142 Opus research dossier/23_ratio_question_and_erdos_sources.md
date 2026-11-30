# 23 · Erdős's question whether r_k(N)/r_{k+1}(N) → 0, and the original Erdős sources for #142

> **AI-assisted working document, not peer-reviewed.** Prepared for the user by claude-opus-5-5 (round-2 researcher "R3 · ratio-question-and-erdos-sources"), 2026-11-29 PT / 2026-11-30 UTC. "I" means that model. This file builds on, and tries not to duplicate, [01_primary_sources_history.md](01_primary_sources_history.md) (primary sources), [04_k_ge4_bounds_and_ratio_question.md](04_k_ge4_bounds_and_ratio_question.md) (k ≥ 4 and the ratio), [08a_meaning_wellposedness_logic.md](08a_meaning_wellposedness_logic.md) (where the telescoping corollary was first derived in this dossier) and [91_subproblems_attack_plans.md](91_subproblems_attack_plans.md). The task text came from [90_completeness_critique.md](90_completeness_critique.md) §R3.
>
> **Tags.** [PROVEN] = theorem with citation, or a documentary fact I read myself in the primary source today. [PROVEN-elementary, own] = a short argument I derived and checked by hand; unreviewed, novelty unverified. [CONSENSUS], [HEURISTIC], [SPECULATION], [UNVERIFIED] as usual. Source tiers: **P** primary (scan, arXiv page, official site), **S** reputable secondary, **W** weak (search-engine summary, aggregator).
>
> **Copyright.** Erdős's prose and erdosproblems.com text are paraphrased. One short phrase is quoted (the Er76g attribution sentence), because its exact wording is the object of the research.
>
> **Method (re-runnable).** Rényi-archive scans (renyi.hu/~p_erdos) were downloaded with curl in resumable chunks: the server resets connections, and one earlier truncated download looked like a "broken PDF". Page images were extracted with pypdf and read visually, with no OCR. The scans have no text layer, and Firecrawl's OCR was unavailable because its credits ran out mid-task. arXiv papers came from arXiv HTML or PDF (pdftotext), with a keyword-in-context search. erdosproblems.com rejected WebFetch (403) and was intermittently 502. The LaTeX pages (/latex/N) and the bibliography endpoint (/bibs/KEY) were fetched with curl on 2026-11-30 UTC. Citation counts came from the zbMATH Open REST API (`ci:` queries). Problem files came from google-deepmind/formal-conjectures (`main`, raw.githubusercontent.com, 2026-11-30 UTC). Notation: r_k(N) = max size of a k-AP-free subset of [N]; δ_k(N) := r_k(N)/N; n(k) := ⌈log₂ k⌉.

---

## Q1. Has anyone proved or stated r₃ = o(r_k) for large k, the telescoping liminf corollary, or r_{k+1}(N) − r_k(N) → ∞?

### Takeaway
I found **no human-written source** that states r₃(N) = o(r_k(N)) for large k, the corollary "some j has liminf r_j/r_{j+1} = 0", or r_{k+1} − r_k → ∞. The ingredients are all published (Rankin/O'Bryant lower bounds with exponent 1/⌈log₂k⌉, and the Kelley–Meka line of upper bounds), and the deduction takes a few lines. Even so, **none of the three key k = 3 upper-bound papers cites Rankin or O'Bryant or compares r₃ with r_k for k ≥ 4** (keyword check of the full texts), and neither do Green's 2026 survey, Green's *100 open problems*, Pohoata–Roche-Newton, Fox–Pohoata or Hunter. The only appearances are AI-generated documents inside this project. New here:
- the refereed-only threshold, which is j ≤ 2048, not 512; **[Correction, Finalize pass 2026-11-30 PT: the refereed-only threshold is j ≤ 4096 (k ≥ 4097), because the published Bloom–Sisask exposition states 1/12 and 1/11 is only in its arXiv v1 and v2 abstracts (register E142-X-212; gap E142-G-0024; note 26b §4). The original wording is kept.]**
- a density strengthening: a fixed j ≤ 64 has r_j/r_{j+1} → 0 along a set of N of upper density ≥ 1/62, if Raghavan's preprint holds;
- an elementary proof that r_{k+1}(N) − r_k(N) → ∞ along a set of N of natural density 1.

As far as I can find, the multiplicative statement limsup r_4/r_3 > 1 is **not known**. The additive statement is now proved on a density-one set.

### Cited Findings
- **Lower bound (O'Bryant, refining Rankin).** For k ≥ 3, n = ⌈log₂ k⌉, log = log₂, N large:
  r_k(N) > C·N·2^{−n·2^{(n−1)/2}·(log N)^{1/n} + (1/(2n))·log log N}.
  For k = 3 the explicit form is r₃(N) > N(√360/(eπ^{3/2}) − ε)·(2 log N)^{1/4}·4^{−√(2 log N)}. arXiv:0811.3057 v3 (21 Jun 2010), Electron. J. Combin. 18 (2011) P59. — [arXiv abstract](https://arxiv.org/abs/0811.3057) [PROVEN, P]
- **The k = 3 upper-bound chain I used, with exact forms:**
  - Kelley–Meka: r₃(N) ≤ N·exp(−c(log N)^{1/12}). "Strong Bounds for 3-Progressions", arXiv:2302.05537; 2023 IEEE 64th FOCS, 933–973, per the reference list of [Fox–Hunter 2606.02541](https://arxiv.org/html/2606.02541). The exponent is as reported in [Bloom–Sisask 2309.02353, intro](https://arxiv.org/html/2309.02353). [PROVEN, P]
  - Bloom–Sisask exposition: exponent 1/11, Essential Number Theory 2 (2023). — [MSP page (search snippet)](https://msp.org/ent/2023/2-1/p02.xhtml) [PROVEN, S] **[Correction, Finalize pass 2026-11-30 PT: the published version states 1/12; 1/11 is only in the arXiv v1 and v2 abstracts (E142-X-212; ledger E142-C-0116).]**
  - Bloom–Sisask, "An improvement to the Kelley-Meka bounds on three-term arithmetic progressions": r₃(N) ≤ N·exp(−c(log N)^{1/9}). The note adds that a more elaborate version of its idea would give the exponent 5/41. — [arXiv:2309.02353 HTML](https://arxiv.org/html/2309.02353) [PROVEN, P, preprint; the 5/41 claim is UNVERIFIED]
  - Raghavan (UCLA), "Improved Bounds for 3-Progressions", Theorem 1.4: |A| ≤ exp(−Ω((log N)^{1/6}(log log N)^{−1/6}))·N, i.e. exp(−(log N)^{1/6−o(1)})·N. Submitted 27 Mar 2026, v3 15 May 2026. Its Theorem 1.3 restates the 1/9 bound as the previous record. — [arXiv:2603.27045v3 HTML](https://arxiv.org/html/2603.27045v3); [abs page](https://arxiv.org/abs/2603.27045) [PROVEN as preprint; not refereed]
- **Negative full-text checks** (my keyword search of the arXiv HTML, 2026-11-30 UTC): the strings "Rankin", "O'Bryant", "longer progressions" and r_{k+1} occur **nowhere** in Raghavan 2603.27045v3, Bloom–Sisask 2309.02353 or Kelley–Meka 2302.05537. None of these papers draws the consequence for r_k with k ≥ 4. — [2603.27045v3](https://arxiv.org/html/2603.27045v3), [2309.02353](https://arxiv.org/html/2309.02353), [2302.05537](https://arxiv.org/html/2302.05537) [PROVEN as a negative search of these three texts]
- **Green 2026 JLMS survey.** Gives Behrend's constant (any c > 2√(2 log 2) ≈ 2.355) and the EHPS 2024 value 2√(log(24/7)) ≈ 2.218, and says Rankin obtained stronger lower bounds for larger k. No discussion of r_k versus r_{k+1} (my text search of the ORA PDF). — [ORA PDF](https://ora.ox.ac.uk/objects/uuid:6a36bf38-fd56-449e-b21a-6fd36bb4e6a4/files/r8p58pg48j); [doi:10.1112/jlms.70483](https://doi.org/10.1112/jlms.70483) [PROVEN, P]
- **Green, *100 open problems*, Problem 9.**
  - (i) r₃ ≪ N(log N)^{−10}: marked solved.
  - (ii) r₅(N) ≪ N(log N)^{−c}?
  - (iii) r₄(F₅ⁿ) ≪ N^{1−c} with N = 5ⁿ? The 2024 update says the Croot–Lev–Pach / Ellenberg–Gijswijt method has not been made to work for 4-APs.
  - No ratio question. Green adds that he disagrees with commentators who say Kelley–Meka essentially resolved r₃.
  — [open-problems.pdf](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf) [PROVEN, P]
- **Closest published analogue: van der Waerden numbers.** Fox (Stanford) and Hunter (ETH), "Three-color van der Waerden numbers grow super-exponentially", arXiv:2606.02541v1, 1 Jun 2026. They note that Rankin's construction gives w(k;r) ≥ 2^{c_k(log r)^{⌈log k⌉}}, and that with Kelley–Meka w(3;r) = 2^{(log r)^{Θ(1)}}. Put together, these give the coloring analogue of r₃ = o(r_k) for large k (w(3;r) = o(w(k;r))). The paper does not draw that comparison. — [arXiv:2606.02541 HTML](https://arxiv.org/html/2606.02541) [PROVEN, P; the combination is my inference]
- **Prove2Me** restates the ratio question as a "weaker open question", attributes it to [Er80, p.92], and says it has no counterpart in formal-conjectures. It does **not** claim that the ratio statement implies #3. — [Prove2Me #142](https://prove2.me/missions/Erd%C5%91s_Problem_142:_Asymptotics_for_Sets_Free_of_k-Term_Arithmetic_Progressions) [PROVEN, W]
- **formal-conjectures** `ErdosProblems/142.lean` on `main` (fetched 2026-11-30 UTC) contains exactly four theorems: `erdos_142` (~ answer), `variants.lower` (o(N/log N), k > 1), `variants.isTheta` and `variants.three`. There is no ratio statement, which agrees with researcher 04's check of all commits. — [142.lean](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/142.lean) [PROVEN, P]
- **Web searches** (several phrasings: "r_k(n)/r_{k+1}(n)", "r_3(N) = o(r_4(N))", "r_4(n) − r_3(n)", Kelley–Meka + Rankin + "longer progressions") returned no source for any of the three statements. [UNVERIFIED-negative; WebSearch only. MathSciNet was not accessible; zbMATH citation data is sparse, see Q4]
- **Inside this project** the telescoping corollary appears in several AI-generated documents, and none cites a human source:
  - 08a B-14 (thresholds 513/65/4097);
  - 91 SP (i)–(iii);
  - the Codex/Astra atlas, row F37 (j ∈ {3..64});
  - the GLM atlas FRONTIER, as reported in [X_other_opus_dossier.md](X_other_opus_dossier.md) D001.
  — [08a](08a_meaning_wellposedness_logic.md), [91](91_subproblems_attack_plans.md), [X_codex_astra_top_level.md](X_codex_astra_top_level.md) [PROVEN as project record]
- **Small-N data (dossier file 04, from OEIS).** r₃/r₄ lies between 0.57 and 0.75 for N ≤ 142, and r₅(N) = r₆(N) at N = 43, 44, 69, 92, 93, 94. Trivially r₃(4) = r₄(4) = 3 and r₃(5) = r₄(5) = 4. — [04 Q5](04_k_ge4_bounds_and_ratio_question.md) [PROVEN numerically per 04]

### Inferences
- **D1 — threshold table** [PROVEN-elementary, own; the same deduction as 08a]. If r₃(N) ≤ N·exp(−c(log N)^{θ}) and n(k) = ⌈log₂k⌉ > 1/θ, then O'Bryant's bound gives r₃(N)/r_k(N) ≤ exp(−c(log N)^{θ} + O((log N)^{1/n(k)})) → 0. The limit is full, over all N. Telescoping, r₃/r_k = ∏_{j=3}^{k−1} r_j/r_{j+1}, with every factor ≤ 1. So some j ∈ [3, k−1] has liminf_N r_j(N)/r_{j+1}(N) = 0.

  | Upper-bound source (status) | θ | first k with r₃ = o(r_k) | j-range for the liminf |
  |---|---|---|---|
  | Kelley–Meka (FOCS 2023, refereed proceedings) | 1/12 | 4097 | [3, 4096] |
  | Bloom–Sisask exposition (Essential Number Theory 2023, journal) | 1/11 | 2049 | [3, 2048] **[Correction, Finalize pass 2026-11-30 PT: the journal version states 1/12, so this row is the Kelley–Meka row above: k ≥ 4097 and j ∈ [3, 4096]; E142-X-212]** |
  | Bloom–Sisask 2309.02353 (preprint; journal status not established) | 1/9 | 513 | [3, 512] |
  | Bloom–Sisask's announced 5/41 (not checked) | 5/41 | 257 | [3, 256] |
  | Raghavan 2603.27045v3 (preprint; has a (log log N)^{−1/6} loss) | 1/6 − o(1) | 65 | [3, 64] |

  The k = 65 threshold survives the log log loss: (log N)^{1/7} = o((log N/log log N)^{1/6}). Removing that loss (the unverified Kıral claim recorded in the project atlas) would **not** lower the threshold to k = 33. That would need c > a₆ ≈ 6·2^{5/2} ≈ 33.9 in base-2 units, and no such constant is in sight.
- **D2 — the refereed-only answer is j ≤ 2048, not 512** [PROVEN-elementary, own]. The dossier's "j ≤ 512" rests on the Bloom–Sisask preprint and "≤ 64" on Raghavan's preprint. Unconditionally from refereed work: j ∈ [3, 2048] via Essential Number Theory's 1/11, or [3, 4096] via FOCS. **[Correction, Finalize pass 2026-11-30 PT: the refereed-only answer is j ≤ 4096: the published Essential Number Theory version states 1/12, so the clause 'j ∈ [3, 2048] via Essential Number Theory's 1/11' is wrong and only the FOCS clause stands (E142-X-212, resolved; E142-G-0024; E142-C-0783). The original wording is kept.]**
- **D3 — density strengthening of the corollary** [PROVEN-elementary, own; conditional on Raghavan].
  - For every large N, min_{3≤j≤64} r_j(N)/r_{j+1}(N) ≤ (r₃(N)/r₆₅(N))^{1/62} ≤ exp(−(c/62 − o(1))(log N/log log N)^{1/6}). This is the geometric mean bound.
  - Let S_j be the set of N where the j-th ratio is at most that bound. The S_j cover all large N, so some fixed j* ∈ [3, 64] has **upper density of S_{j*} ≥ 1/62**. Along S_{j*}, r_{j*}/r_{j*+1} → 0 at that quantitative rate.
  - This is strictly stronger than "liminf = 0". It does **not** give positive lower density: the index may switch between scales. It is also non-constructive: it does not say which j.
  - Unconditional versions hold with 512 in place of 64 (upper density ≥ 1/510, preprint) or 2048 (≥ 1/2046, refereed). **[Correction, Finalize pass 2026-11-30 PT: the refereed version uses 4096, with upper density ≥ 1/4094; E142-X-212.]**
- **D4 — Proposition D: r_{k+1}(N) − r_k(N) → ∞ on a set of N of natural density 1** [PROVEN-elementary, own, unreviewed; makes 04's heuristic inference 10 rigorous]. Fix k ≥ 3 and a large X. Put λ = δ_k(X)^{−1/2} and L = ⌊1/(8kλδ_k(X))⌋, so L → ∞ and L = X^{o(1)}. For N ∈ [X, 2X] let Δ(N) = r_k(N) − r_k(N−L).
  1. *Averaging.* Each unit increment of r_k is counted in at most L of the Δ(N). So Σ_{N∈[X,2X]} Δ(N) ≤ L·r_k(2X) ≤ 2L·r_k(X), by subadditivity. Hence all but at most X/λ = X·δ_k(X)^{1/2} = o(X) values of N have Δ(N) ≤ 2λLδ_k(X) ≤ 1/(4k).
  2. *Construction.* Take A′ ⊆ [1, N−L] extremal and k-AP-free. Take B ⊆ (N−L, N] at random, each point independently with probability p = 1/(2r_k(kL)). A (k+1)-AP in A′ ∪ B with 0 B-terms contains a k-AP of A′. With exactly 1 B-term, that term is the top one and the other k terms form a k-AP in A′. So every bad AP has ≥ 2 B-terms.
     - Those that also have an A′-term are fixed by their top two terms (gap d < L), and their bottom term lies in A′ ∩ (N−kL, N−L]. That set is k-AP-free, so it has ≤ r_k(kL) elements, giving ≤ L·r_k(kL) candidates, each surviving with probability ≤ p².
     - APs lying entirely in B: ≤ L² candidates, each with probability ≤ p^{k+1}.
     - Deleting one B-point per surviving AP leaves E|B′| ≥ pL − p²L·r_k(kL) − p^{k+1}L² = (1 − o(1))·L/(4r_k(kL)).
  3. *Conclusion.* r_{k+1}(N) ≥ r_k(N) − Δ(N) + (1 − o(1))/(4kδ_k(kL)) ≥ r_k(N) − 1/(4k) + (1 − o(1))/(4kδ_k(kL)). The gain tends to ∞, because δ_k(kL) → 0 by Szemerédi's theorem. For k = 3, Raghavan and Behrend give a gain ≥ exp(c(log N)^{1/36−o(1)}) for density-one N.
  - The gain is N^{o(1)}, negligible against r_k(N) = N^{1−o(1)}. Proposition D says **nothing** about the ratio.
  - It is **not** a statement for all N. Equalities r_{k+1}(N) = r_k(N) do occur at small N (r₃(4) = r₄(4); r₅ = r₆ up to N = 94 per file 04).
- **D5 — what is still not known, as far as I can find** [HEURISTIC, negative].
  - liminf r_{k+1}/r_k > 1 for any *specified* k.
  - Even limsup_N r₄(N)/r₃(N) > 1: nothing excludes r₄(N) ≤ (1+o(1))·r₃(N).
  - The telescoping corollary only guarantees limsup r_{j+1}/r_j = ∞ for an unknown j ≤ 64 (or ≤ 2048 refereed). **[Correction, Finalize pass 2026-11-30 PT: refereed j ≤ 4096; E142-X-212.]**
- **D6 — a dichotomy for the pair (3,4)** [PROVEN-elementary, own].
  - If A ⊆ [N] is k-AP-free, then A ∪ (A + 2N) ⊆ [3N] is (k+1)-AP-free (k ≥ 3): a crossing AP needs d > N and then spans more than 3N. So r_{k+1}(3N) ≥ 2r_k(N), and limsup_N r₄(3N)/r₃(3N) ≥ 2 / liminf_N (r₃(3N)/r₃(N)).
  - So either r₃ has "flat stretches" (liminf r₃(3N)/r₃(N) < 2), which would give limsup r₄/r₃ > 1, or r₃ satisfies the regularity r₃(3N) ≥ (2 − o(1))·r₃(N). Neither branch is proved (cf. 91 SP-34).
  - Mixed product, for comparison: r₄((2M+1)L) ≥ r₃(M)·r₄(L), using base-(2M+1) digits with no carries.
- **D7 — the ratio cannot fall faster than the Rankin density.** Trivially r_k(N)/r_{k+1}(N) ≥ r_k(N)/N ≥ exp(−C_k(log N)^{1/n(k)}). [PROVEN-elementary] The #201 (KSS) route gives the same order; see Q6.
- **D8 — conditional on the OpenAI 2026 claim (L1 in file 04)** [UNVERIFIED input]. For every k, some j ≥ k has liminf r_j/r_{j+1} = 0, so infinitely many such j exist. This is 91 SP (iii).
- **Folklore risk** [HEURISTIC]. Any expert who knows Rankin's exponent would see D1 at once. Its absence from print suggests it is too trivial to state, not that it is new. Novelty should not be claimed.

### Gaps
- MathSciNet and Google Scholar "cited by" lists for Kelley–Meka, Bloom–Sisask and Raghavan were not searched; a remark could sit in a later paper.
- The publication status of Bloom–Sisask 2309.02353 and Raghavan 2603.27045 was not established, so the "refereed" column of D1 may be stale.
- Bloom–Sisask's 5/41 was not traced to a written proof.
- Proposition D (D4) and the D3 density statement are unreviewed own derivations: they need an independent check, and ideally a Lean formalisation.
- Whether r_{k+1}(N) − r_k(N) → ∞ for **all** N is open to me. The averaging step is the only obstruction.

---

## Q2. What do arXiv:1905.08457 (Pohoata–Roche-Newton) and arXiv:1908.09905 (Fox–Pohoata) prove, and do they bear on r_k versus r_{k+1}?

### Takeaway
Neither paper addresses r_k(N) versus r_{k+1}(N) for intervals. They are the **hereditary** and **counting** shadows of the ratio question.
- **Pohoata–Roche-Newton (PRN)** build (k+1)-AP-free sets whose k-AP-free subsets are much smaller (k = 3): polynomially smaller in F_qⁿ, and by a factor of (log N)^{1+c} in ℤ. They state the general question in exactly the "is f_k(A) large when A is (k+1)-AP-free?" form.
- **Fox–Pohoata (FP)** show that k-AP-free sets can contain n^{2−o(1)} s-APs for s < k, answering a question Erdős posed in [Er73, p.119]. Their bounds are expressed through r_k(n)/n.

Both use only interval-free ambient sets, so neither separates r₃(N) from r₄(N).

### Cited Findings
- **PRN.** C. Pohoata and O. Roche-Newton, "Four-term progression free sets with three-term progressions in all large subsets", arXiv:1905.08457v2, 16 Sep 2020 (my pdftotext read). — [arXiv](https://arxiv.org/abs/1905.08457) [PROVEN, P, preprint]
  - Notation: f_k(A) = size of the largest k-AP-free subset of A, and r_k(N) = f_k([N]).
  - Framing question (Introduction): if A has no (k+1)-AP, can one always find a large k-AP-free subset, i.e. is f_k(A) large? They answer it negatively for k = 3 in ℤ and F_qⁿ.
  - **Theorem 1.1 (F_qⁿ).** For ε > 0 and n ≥ n₀(ε) there is a 4-AP-free A ⊆ F_qⁿ with f₃(A) ≤ |A|^{1−c′_q+ε}, where c′_q is explicit in C_q := 1 + 1/c_q and c_q is the Ellenberg–Gijswijt constant. For q = 5, C₅ ≈ 15.12589, and every subset larger than |A|^{0.962} contains a 3-AP. (The extraction garbled the exact exponent, so I give only its shape.)
  - **Theorem 1.2.** A random-subset Roth theorem in F_qⁿ, down to density q^{n(−1/2+ε)}. It improves Kohayakawa–Łuczak–Rödl and Tao–Vu [26, Thm 10.18], and the p-range is optimal.
  - **Theorem 1.3 (ℤ).** There is c > 0 such that for all large N some set A of N integers is 4-AP-free with f₃(A) ≤ N/(log N)^{1+c}. Here c depends on the constant in the then-current Bloom–Sisask 2020 bound r₃ ≪ N/(log N)^{1+c}.
  - **Proposition 5.1 (transfer principle).** An upper bound r₃(N) ≤ N/h(N), with h monotone, invertible and subject to growth conditions (5.1)–(5.2), yields 4-AP-free n-sets with f₃(A) ≤ 3n/[h(·)]^{1−ε}. The argument of h is garbled in my extraction. The proof is a single application of the hypergraph container theorem with a 3-AP supersaturation lemma.
  - **Remarks.** The integers below N whose base-6 digits are all 0, 1 or 2 form a 4-AP-free set with f₃ = o(|A|), by density Hales–Jewett, but with no good rate. Balogh, Liu and Sharifzadeh [1, Thm 1.7] give, for every k ≥ 3, a (k+1)-AP-free set S of primes with f_k(S) = o(|S|). §6 adds results on additive energy versus 3-APs in all large subsets.
  - The paper never mentions Erdős's ratio question, r₄(N) as a function, or Komlós–Sulyok–Szemerédi (my text search).
- **FP.** J. Fox and C. Pohoata, "Sets without k-term progressions can have many shorter progressions", arXiv:1908.09905v2, 7 Aug 2020 (my pdftotext read). — [arXiv](https://arxiv.org/abs/1908.09905) [PROVEN, P, preprint]
  - **Definition.** f_{s,k}(n) = max number of s-APs in an n-element integer set with no k-AP.
  - **Theorem 1.1.** For all k > s ≥ 3, log f_{s,k}(n)/log n → 2.
  - **Theorem 1.2.** c·(r_k(n)/n)^{2(s−2)}·n² ≤ f_{s,k}(n) ≤ (r_k(n)/n)^{C}·n², with absolute c and C; the proof gives C = 1/25.
  - **Upper-bound proof.** A Gowers-type Balog–Szemerédi lemma, proved via dependent random choice, then Freiman–Ruzsa modelling and subadditivity.
  - **Lower-bound construction.** s randomly shifted, widely spaced translates of an extremal k-AP-free set S ⊆ [N]. Any AP meeting two translates has a huge difference, so every AP longer than s lies in one translate.
  - **Elementary lemmas.** Subadditivity, monotonicity, r_k(2mn) ≥ r_k(m)·r_k(n), and r_k(N)/N ≥ (1/8)(r_k(n)/n)² for n ≥ N^{1/2}.
  - **History.** The question they answer is from [Er73, p.119]: Erdős observed log f_{3,4}(n)/log n > 1.4649 infinitely often, and asked whether the limit is < 2. Simmons–Abbott (Amer. Math. Monthly 84 (1977)) improved this to f_{3,4}(n) ≥ n^{1.623} infinitely often, and showed the limit → 2 as k → ∞.
  - FP compare r_k with r_{k+1} nowhere.
- **Er73 p.119** (my read of the scan) confirms the origin. Erdős defines f_k(n) for k > 3 as the maximum number of 3-APs in an n-term sequence with no k-AP, and notes f₄(3ⁿ) ≥ 5^{n−1}, an exponent of log 5/log 3 ≈ 1.4649. G. Simmons improved this. lim log f_k(n)/log n = c_k exists, but it is unknown whether c_k < 2, or even whether f₄(n) = o(n²). — [Er73 scan](https://www.renyi.hu/~p_erdos/1973-21.pdf) [PROVEN, P]

### Inferences
- **What PRN means for the ratio** [PROVEN-elementary, own]. Let A_N be an extremal 4-AP-free subset of [N]. Then f₃(A_N) ≤ r₃(N), so f₃(A_N)/|A_N| ≤ r₃(N)/r₄(N).
  - If Erdős's r₃/r₄ → 0 held, extremal 4-AP-free subsets of intervals would be PRN-type sets with f₃(A)/|A| → 0.
  - The converse fails: r₃(N) may be attained by a set unrelated to A_N.
  - PRN's sets are not intervals and are not near-extremal in an interval. Their hereditary loss (log N)^{1+c} is far *weaker* than the loss N/r₃(N) ≥ exp(c(log N)^{1/6−o(1)}) that [N] itself shows.
- **Why the integer analogue of PRN's polynomial loss is impossible** [PROVEN-elementary, own, using KSS75 via #201]. Every n-element integer set has a 3-AP-free subset of size ≫ r₃(n) ≥ n·exp(−C√log n) = n^{1−o(1)}. So in ℤ, f₃(A) ≥ |A|^{1−o(1)} always, while F_qⁿ allows |A|^{1−c}. This matches PRN's own contrast between the settings.
- **What FP means for the ratio** [HEURISTIC]. An extremal 4-AP-free A ⊆ [N] of size m = r₄(N) has at most (r₄(m)/m)^{1/25}·m² 3-APs. That is ≫ m, so deleting one point per 3-AP cannot produce a large 3-AP-free subset. The counting route does not separate r₃ from r₄.
- The two papers are the cleanest published statements of the hereditary and counting versions of "do (k+1)-AP-free sets have many k-APs that cannot be removed cheaply?". Erdős's ratio question is the interval-extremal version of the same theme. [HEURISTIC]

### Gaps
- PRN abstract versus body: see Contradictions.
- Whether Prop. 5.1's growth conditions accept the Kelley–Meka or Raghavan bounds (h(x) = exp(c(log x)^θ)), so that Theorem 1.3 improves to f₃(A) ≤ N·exp(−c′(log N)^{θ′}), was not checked. Read literally, the condition N^{1/10} ≥ h(N)^{3/2}·[h^{−1}(4h(N))]² looks hostile to fast-growing h.
- The Balogh–Liu–Sharifzadeh Theorem 1.7 was not read (only PRN's description of it).
- Whether either paper has since appeared in a journal was not checked.

---

## Q3. Is any 4-AP-free construction strictly better than the best 3-AP-free bound (cubic surfaces or other non-Behrend ideas)? Is there a reason none can exist within O'Bryant's shape?

### Takeaway
**No such construction is known.** The best lower bound for r₄ is literally the best lower bound for r₃: EHPS 2024, which improves Behrend's constant 2√(2 log 2) ≈ 2.355 to ≈ 2.218, transferred by monotonicity. In O'Bryant's formula k = 3 and k = 4 share n = 2. Hunter's 2024 extension to k-APs improves every k by the *same* absolute factor (1 − η).

Cubic level sets **are** 4-AP-free while allowing 3-APs, but they are provably *worse*: exponent constant 2√(3 log 2) against 2√(2 log 2) (own derivation). Within level-set paradigms a strictly convex quadratic kills 3-APs and 4-APs at the same price, and any invariant that distinguishes them has degree ≥ 3 and costs more [HEURISTIC].

The one visible opening is a **4-AP-specific EHPS-type building block**. Hunter's barrier for building blocks is tied to the Ellenberg–Gijswijt cap-set bound, which exists only for 3-APs, and Green's Problem 9(iii) says no exponential bound for 4-APs in F₅ⁿ is known. Even such a block would not prove r₃ = o(r₄) without an upper bound for r₃ that is sharp to within its constant.

### Cited Findings
- **O'Bryant**: one formula per n = ⌈log₂k⌉, so k = 3 and 4 (n = 2) get identical bounds, and so do k = 5–8 (n = 3). — [arXiv:0811.3057](https://arxiv.org/abs/0811.3057) [PROVEN, P]
- **EHPS.** Elsholtz, Hunter, Proske and Sauermann, "Improving Behrend's construction: Sets without arithmetic progressions in integers and over finite fields", arXiv:2406.12290 (v1, 18 Jun 2024). It is the first improvement on Behrend beyond lower-order factors (a quasipolynomial gain), and gives (cp)ⁿ with c > 1/2 in F_pⁿ. It replaces arXiv:2401.12802 and 2401.16106. The abstract concerns 3-APs only. — [arXiv:2406.12290](https://arxiv.org/abs/2406.12290) [PROVEN, P]
- **Constants.** Green (2026): Behrend allows any c > 2√(2 log 2) ≈ 2.355; EHPS obtained 2√(log(24/7)) ≈ 2.218. — [Green 2026 ORA PDF](https://ora.ox.ac.uk/objects/uuid:6a36bf38-fd56-449e-b21a-6fd36bb4e6a4/files/r8p58pg48j) [PROVEN, P]
- **Hunter**, "New lower bounds for r₃(N)", arXiv:2401.16106 (v1 29 Jan 2024, v3 2 Jul 2024, merged into EHPS). — [arXiv HTML v3](https://arxiv.org/html/2401.16106v3); [abs](https://arxiv.org/abs/2401.16106) [PROVEN, P, preprint]
  - Theorem 1: r₃(N) ≫ N·2^{−(c+o(1))·2√(2 log₂N)} with c = √(log₂√(32/9)) ≈ 0.9567.
  - §5.1, a "natural barrier": building blocks of efficiency above 1/2 cannot push past an η tied to the Ellenberg–Gijswijt constant, so a fixed block cannot go further.
  - **§5.2 "Longer progressions"**: a routine modification of O'Bryant's method, using the new block in the final bootstrapping stage, gives r_k(N) ≫ N·exp(−(1−η)·c_k·(log N)^{p_k}) for an absolute η > 0 and **all k ≥ 3**. Without a better block one cannot reach a factor like 1/10. Forthcoming work is announced for all sufficiently large k with increasingly efficient blocks.
  - No mention of Erdős or of r_k versus r_{k+1}.
- **Elsholtz–Proske–Sauermann**, arXiv:2401.12802 (23 Jan 2024): 3-AP-free sets of size (cm)ⁿ in Z_mⁿ with c = 0.54, built from a (7/24)m² subset of Z_m² with a "reducibility" property that lifts it despite its own 3-APs. — [arXiv](https://arxiv.org/abs/2401.12802) [PROVEN, P]
- **No published forthcoming Hunter paper on large k** was found (search, 2026-11-30). The search surfaced only van der Waerden papers, e.g. Hunter, Israel J. Math. 267 (2025), and Fox–Hunter 2026. [UNVERIFIED-negative]
- **Taranchuk**, "A Constructive Lower Bound on Szemerédi's Theorem", arXiv:1711.04183 (Nov 2017): n^{1−c_k/(k ln k)} < r_k(n) for prime k, with c_k → 1, called best known on a growing interval of n. This is a finite-range, prime-k phenomenon, not an asymptotic improvement. — [arXiv](https://arxiv.org/abs/1711.04183) [PROVEN, P, preprint]
- **Green, Problem 9(iii)**: is r₄(F₅ⁿ) ≪ N^{1−c}? Open; the polynomial method has not been adapted to 4-APs. — [open-problems.pdf](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf) [PROVEN, P]
- **Conflicting claim.** Hongze Li, "The large k-term progression-free sets in Z_qⁿ", arXiv:1610.00247 (v3 8 Dec 2016, no journal reference), claims that every k-AP-free A ⊆ Z_qⁿ with q a prime power, q ≥ k ≥ 3, has |A| ≤ c_k(q)ⁿ, with c_k(q) = 0.8415q for large q. That would be an exponential bound for 4-APs, which Green's 2024 update treats as unachieved. — [arXiv](https://arxiv.org/abs/1610.00247) [UNVERIFIED; plausibly erroneous or nonstandard; see Contradictions]
- **A phantom in Erdős's own survey.** [Er73, p.119] prints Rankin's bound as r_k(n) > n·exp(−c(log n)^{1/(k−1)}). For k = 4 that would be exponent 1/3, a 4-AP construction beating every 3-AP one. Modern statements of Rankin all have exponent 1/⌈log₂k⌉ (or 1/log₂k):
  - Fox–Pohoata eq. (1.2) gives Rankin's bound with exponent 1/log k (log base 2; the rest of the display is garbled in my extraction) — [arXiv:1908.09905](https://arxiv.org/abs/1908.09905);
  - Fox–Hunter 2026: w(k;r) ≥ 2^{c_k(log r)^{⌈log k⌉}} — [arXiv:2606.02541](https://arxiv.org/html/2606.02541);
  - O'Bryant. — [Er73 scan](https://www.renyi.hu/~p_erdos/1973-21.pdf) [PROVEN as a documentary discrepancy; Rankin 1960/61 original not read]
- [ErGr79, p.327] says only that Rankin "has slightly better bounds for r_k(n), k > 3". That is vague, and false for k = 4, where Rankin = Behrend. — [ErGr79 scan](https://www.renyi.hu/~p_erdos/1979-07.pdf) [PROVEN, P]

### Inferences
- **Cubic level sets are 4-AP-free but worse** [PROVEN-elementary, own].
  - Construction: A = {x ∈ [0,d)^D : Σx_i³ = c}, with integers written in base 2d (no carries in the relations x₀ + x₂ = 2x₁ and x₁ + x₃ = 2x₂).
  - *Why it is 4-AP-free.* An AP x + jy (j = 0…3) on the level set makes g(j) = Σ(x_i + jy_i)³ a polynomial of degree ≤ 3 that takes the same value 4 times, so g is constant. Then Σx_iy_i² = 0 forces x_iy_i = 0 for every i (since x_i ≥ 0). Next, x_i + 3y_i ≥ 0 forces y_i > 0 wherever y_i ≠ 0, so Σy_i³ = 0 forces y = 0.
  - 3-APs are allowed, since a cubic can repeat a value three times.
  - *Size.* The best level has ≥ d^D/(D·d³) points, against Behrend's d^D/(D·d²). Optimising gives log(N/|A|) ≈ 2√(3 ln 2·ln N), against Behrend's 2√(2 ln 2·ln N). Strictly worse.
  - In general, a level set of degree m costs about d^m.
- **The "reason within the shape"** [HEURISTIC]. Behrend, Rankin, Elkin and O'Bryant all pull back thin shells of strictly convex quadratics. Along a line a convex quadratic repeats a value at most twice, so it kills 3-APs and 4-APs together. Rankin's nesting adds one quadratic level per doubling of k, hence exponent 1/⌈log₂k⌉, with k = 3, 4 on the same level.
  - To profit from allowed 3-APs one needs an invariant that is constant on 3-APs but not 4-APs, i.e. degree ≥ 3 or a non-polynomial "reducibility" trick, and every degree-3 version above loses.
  - This is a heuristic about a paradigm, not a theorem: EHPS's reducible blocks already sit outside the pure level-set paradigm.
- **Naive digit sets show a toy, polynomial-size separation** [PROVEN-elementary, own].
  - Integers whose base-5 digits lie in {0,1,2} are 4-AP-free (no carries; each digit coordinate would be a 4-AP inside {0,1,2}, so it is constant). Size N^{log 3/log 5} ≈ N^{0.683}.
  - The best digit-set analogue for 3-APs is base-3 digits {0,1}: N^{log 2/log 3} ≈ N^{0.631}.
  - PRN's base-6 example is worse than base 5.
  - This separation disappears once constructions are optimised: everything is N^{1−o(1)}. It is an "uncanny" small-scale gap that matches the small-N OEIS ratios of 0.57–0.75.
- **Why a better r₄ construction is necessary but not sufficient** [PROVEN, elementary logic; = 04 inference 2]. Proving r₃ = o(r₄) needs a lower bound for r₄ above *every* valid upper bound for r₃. Today the r₃ upper bound has exponent 1/6 − o(1) and the r₄ lower bound has exponent 1/2. So a 4-AP construction with a better constant would matter only after someone proves r₃(N) = N·exp(−(c₃ + o(1))√log N) with c₃ matching the r₃ construction constant.

### Gaps
- No search of the F₅ⁿ literature for 4-AP-free sets larger than the Ellenberg–Gijswijt bound for 3-APs (≈ 4.4618ⁿ). The trivial product construction {0,1,2}ⁿ gives 3ⁿ. Such a set would settle the F₅ⁿ analogue of the ratio question (cross-link → 06).
- Hunter's announced large-k work was not found.
- Rankin's original paper (doi:10.1017/S0080454100017726) was not read, so the exponent 1/⌈log₂k⌉ rests on modern restatements.
- Nobody, including me, has run a numerical search for 4-AP-reducible blocks of efficiency above the 3-AP optimum (→ R4 / computation).

---

## Q4. Where did Szemerédi's ratio remark originate, and who cites Er80 and Er76g?

### Takeaway
**The remark is older than Er80.** The earliest print I found is **[Er76g] p.288**: a lecture at the annual meeting of the Indian Mathematical Society, Powai (Bombay), December 1974; received 25 April 1975; J. Indian Math. Soc. (N.S.) 40 (1976), pp. 285–298.
- Right after calling an asymptotic formula for r_k(n) very desirable but seemingly hopeless at present, Erdős writes: "Szemerédi pointed out to me that we cannot even prove" lim r_k(n)/r_{k+1}(n) = 0.
- [Er80] p.92 (Ann. Discrete Math. 6, 1980; the conference proceedings, per 01 probably Fort Collins 1978 [UNVERIFIED]) repeats it as a remark of Szemerédi's and adds that, as far as Erdős knows, it has not been proved for k = 3.
- It is absent from [Er73] pp.118–119 (1971 conference), [Er75b] pp.295–298 (Bordeaux 1974) and [ErGr79] p.327.
- [Er77c] could not be read: the Rényi archive serves the wrong paper under its file name.
- No Szemerédi-authored source was found.
- zbMATH Open records almost no citations of Er80 (2) or Er76g (1), and none concerns the ratio. Today the remark is propagated by erdosproblems.com (citing Er80 and attributing the remark to Erdős) and by Prove2Me.

### Cited Findings
- **Er76g, identity.** The site bibliography gives P. Erdős, *Problems and results on combinatorial number theory II*, J. Indian Math. Soc. (N.S.) (1976), 285–298, MR 444552. — [erdosproblems /bibs/Er76g](https://www.erdosproblems.com/bibs/Er76g) [PROVEN, P]. The Rényi archive lists it as item 1977-26: vol. 40 (1976) no. 1–4, printed 1977, MR 56 #2902, Zbl 434.10003. — [archive index](https://www.renyi.hu/~p_erdos/Erdos.html) [PROVEN, P]
- **Er76g, content** (my visual read of the scan, pp. 285–288). — [Er76g scan](https://www.renyi.hu/~p_erdos/1977-26.pdf) [PROVEN, P]
  - Masthead: "[Received April 25, 1975]"; footnote: lecture at the Indian Mathematical Society's annual meeting, Powai, Bombay, December 1974. The paper says it avoids overlap with Er73 except where progress had been made.
  - p.286 bottom to p.287: r_k(n) is defined as the **maximum** number of integers ≤ n without a k-AP. Turán and Erdős conjectured more than 40 years earlier that r_k(n)/n → 0 for every k.
  - p.287 bounds: n/exp(c₁(log n)^{1/2}) < r₃(n) < c₂n/log log n (Behrend, Roth). Szemerédi had proved the case k = 4, and better upper and lower bounds would be very desirable.
  - p.287 prize: Erdős had offered 1000 dollars for proof or disproof of r_k(n) = o(n); Szemerédi had recently proved it, with the proof to appear in Acta Arithmetica.
  - p.287 bottom to p.288: an asymptotic formula for r_k(n) would be very desirable but seems hopeless at present. Then the Szemerédi sentence quoted in the Takeaway, with the displayed limit lim_{n=∞} r_k(n)/r_{k+1}(n) = 0. There is **no quantifier over k** and **no "k = 3" restriction**.
  - p.288 references for §1: Behrend 1946; Roth 1953; Szemerédi 1969; Berlekamp, Canad. Math. Bull. 11 (1968); Abbott, Liu and Riddell, J. Austral. Math. Soc. 18 (1974) 188–193.
  - p.288, §2 (#3): proving r_k(n) < π(n) would give k primes in AP. Erdős offers **2500 dollars** for the reciprocal-sum conjecture, which he says he formulated recently, and defines g_k(n) and G(k).
- **Er80 p.92** (my visual read; agrees with 01). — [Er80 scan](https://www.renyi.hu/~p_erdos/1980-03.pdf) [PROVEN, P]
  - Furstenberg's ergodic proof, simplified by Katznelson, Ornstein and Varadhan.
  - Erdős's conjecture (6), Σ1/a_i = ∞ ⇒ arbitrarily long APs, with **3000 dollars**.
  - Then a sentence opening "In fact": an asymptotic formula for r_k(n) would be very desirable, and Erdős would be pleased with reasonably good upper and lower bounds.
  - Then Szemerédi *remarks* that one cannot even prove r_k(n)/r_{k+1}(n) → 0 as n → ∞, and Erdős adds that, as far as he knows, this has not been proved for k = 3.
  - Then the finite version A_k, with Gerver's A_k ≥ (1+o(1))·k log k.
- **Er73 pp.118–119** (Fort Collins 1971; North-Holland 1973; my read). No ratio remark. — [Er73 scan](https://www.renyi.hu/~p_erdos/1973-21.pdf) [PROVEN, P]
  - Defines r_k(n) as a maximum and dates the first publication to Erdős–Turán 1936.
  - Gives Behrend and Roth in the form n^{1−c₁/(log n)^{1/2}} < r₃(n) < c₂n/log log n, plus Moser's infinite sequence and the f₃(n) lattice problem.
  - Szemerédi 1969 (r₄ = o(n)); Roth 1970; r₅ = o(n) just proved by Szemerédi; Rankin [1962] with the 1/(k−1) misprint (Q3).
  - Riddell's g_k(n) (#201): Szemerédi wrote that he had proved g₃(n) > n^{1−ε}.
  - f_k(n) (FP's question).
- **Er75b pp.295–298** (Journées Arithmétiques de Bordeaux 1974; Astérisque 24–25 (1975), 295–310; archive item 1975-30; my read). No ratio remark on these pages; pp. 299–310 not read. — [Er75b scan](https://www.renyi.hu/~p_erdos/1975-30.pdf) [PROVEN, P]
  - Defines r_k(n) as the **smallest** s forcing property A(k).
  - Notes subadditivity r_k(a+b) ≤ r_k(a) + r_k(b), so lim r_k(n)/n exists.
  - Says the Salem–Spencer and Behrend bounds and Roth's upper bound had "never been improved", and that better bounds for r₃ would be desirable.
  - Dates Roth's theorem to 1951 and Szemerédi's k = 4 result to 1967.
  - Then van der Waerden numbers f(k, ℓ) and the statement of Szemerédi's regularity lemma.
- **ErGr79 p.327** (Erdős–Graham, Enseign. Math. 25 (1979) 325–344; my read). No ratio remark. — [ErGr79 scan](https://www.renyi.hu/~p_erdos/1979-07.pdf) [PROVEN, P]
  - Defines r_k(n) as the least r forcing a k-AP.
  - Same Behrend/Roth bounds, Rankin "slightly better" for k > 3, Szemerédi 1975, Furstenberg, Katznelson–Ornstein.
  - Asks whether perhaps r_k(n) = o(n/(log n)^t) for every t.
  - Footnote: US $3000 for #3.
- **Archive bug.** The Rényi index lists Er77c (*Problems and results on combinatorial number theory III*, Number Theory Day, LNM 626 (1977) 43–72) as 1976-34.pdf. That file is an 8-page Erdős–R. R. Hall paper, "Probabilistic methods in group theory II" (Houston J. Math. 2 (1976)), going by its text layer. — [archive index](https://www.renyi.hu/~p_erdos/Erdos.html); [1976-34.pdf](https://www.renyi.hu/~p_erdos/1976-34.pdf) [PROVEN, P]
- **erdosproblems.com/142** (LaTeX fetched 2026-11-30 UTC, unchanged from the task statement): cites [Er80] for the remark, written as "he remarks", with scope "for any k ≥ 3". Sources listed: Er80, Er81, Er97c, Va99. **Er76g is not cited.** — [erdosproblems /latex/142](https://www.erdosproblems.com/latex/142) [PROVEN, P]. formal-conjectures cites Er76g in `164.lean` (a different problem). — [164.lean](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/164.lean) [PROVEN, P (via GitHub code search)]
- **zbMATH Open citation data** (API `ci:` queries, 2026-11-30 UTC):
  - Er80 (Zbl 0448.10002): **2** citing documents, Ahlswede–Khachatrian (Acta Arith. 72, 1995) and Di Nasso–Goldbring–Lupini (LNM 2239, 2019).
  - Er76g (Zbl 0434.10003): **1**, Bourgain, "Around the sum-product phenomenon" (Erdős centennial, 2013).
  - Er73 (Zbl 0263.10001): 4, including Er76g and Er77c.
  - Er77c (Zbl 0368.10002): 1 (Host 2019).
  - Er81 (Zbl 0486.05001): 12, mostly graph theory.
  - None concerns the ratio question.

  — [API: Er80](https://api.zbmath.org/v1/document/_search?search_string=ci%3A0448.10002); [API: Er76g](https://api.zbmath.org/v1/document/_search?search_string=ci%3A0434.10003) [PROVEN, P; coverage clearly incomplete]
- **Green 2026** cites Er80 only for Erdős's p.94 historical remark on Schur, not for the ratio. — [Green 2026](https://ora.ox.ac.uk/objects/uuid:6a36bf38-fd56-449e-b21a-6fd36bb4e6a4/files/r8p58pg48j) [PROVEN, P]

### Inferences
- **Date of origin** [HEURISTIC]. The remark arose between Szemerédi's general proof (written up around 1973–74; Acta Arith. 27, 1975) and December 1974. The phrasing ("pointed out to me") is that of a conversation; no Szemerédi paper of the period is known to contain it.
- **Drift across sources** [PROVEN, documentary]:
  - *Attribution*: Szemerédi in both Er76g and Er80 → "he [Erdős] remarks" on the site.
  - *Scope*: no quantifier in Er76g → "not proved for k = 3" in Er80 → "for any k ≥ 3" on the site.
  - *Mode*: full limit throughout. No source mentions liminf, subsequences or existential-k forms, which are exactly where the 2023–26 bounds give partial answers.
- **Er76g could reasonably be added to #142's sources** [HEURISTIC]. It holds the earliest asymptotic-formula request I found, with "hopeless at present", which anticipates "probably unattackable at present" in Er97c. It also holds the earliest ratio remark. The wording of the asymptotic-formula request evolved as follows:

  | Source | Date | Wording (paraphrase) | Prize |
  |---|---|---|---|
  | Er76g | 1974/75 | very desirable, but seems hopeless at present | none |
  | Er80 | 1978/80 | very desirable; would be pleased with reasonably good bounds | none |
  | Er81 | 1979/81 | probably enormously difficult | 10 000 dollars |
  | Er97c | ≤ 1996 | probably unattackable at present | $1000 |
  | Va99 | 1999 | order of magnitude only | none |

- **#3 prize timeline** (cross-link → 01): 2500 dollars (Er76g, "recently formulated", 1974/75) → $3000 (ErGr79 footnote; Er80) → $5000 (Er97c, per 01). [PROVEN for Er76g, ErGr79 and Er80 by my reads]
- **Er80's "In fact" sentence** ties the asymptotic-formula wish textually to the 3000-dollar reciprocal conjecture. That may explain why the site sends readers to #3 for #142's bounds. [HEURISTIC reading]

### Gaps
- Er77c (LNM 626), the Erdős–Graham book (Monographie de L'Enseignement Math. 28, 1980) and pp. 299–310 of Er75b were not read; any of them could contain the remark.
- MathSciNet "cited by" lists (MR0444552 for Er76g, MR 81m:10001 for Er80) and Google Scholar were not accessible.
- Szemerédi's own papers of 1974–1990, for example Acta Math. Hungar. 56 (1990), were not checked for a version of the remark.

---

## Q5. What do Er97c pp.50–52 and Va99 §1.27 say? (Licensed copy needed for Er97c.)

### Takeaway
I **re-verified Va99 1.27** from the public booklet scan:
- attribution "(Erdős, Turán)";
- r_k(n) defined as the **maximum** size of a subset of {1,…,n} with no k-AP;
- the task is to find the **order of magnitude**;
- a bracketed note that Roth (k = 3) and Szemerédi (all k) proved r_k(n) = o(n);
- **no prize**, and no ratio remark.

**Er97c was not re-read.** I had no licensed copy. Researcher 01's reading of an unofficial scan stands: p.51 offers $500 for r₃(n) < n/(log n)^c for every c, and $1000 for any asymptotic formula for r_k(n), followed by "probably unattackable at present". The task's premise that Er97c defines r_k as the smallest size forcing a k-AP is **unverified**: 01 recorded the convention as "(context)". Erdős's own sources switch between the two conventions, as the table below shows.

### Cited Findings
- **Va99** (page 4 of the 9-page scan, rotated two-up layout). Section 1.4, *Arithmetic progressions*, item 1.27, as summarised above. Item 1.28 is the reciprocal-sum conjecture with no prize; 1.29 is Erdős–Stein; 1.30 is discrepancy. — [Va99 scan](https://web.math.pmf.unizg.hr/~vjekovac/EP/Some_of_Pauls_favorite_problems.pdf) [PROVEN, P]
- **Er97c** (1st ed.): Algorithms and Combinatorics 13, Springer 1997, pp. 47–67, DOI 10.1007/978-3-642-60408-9_3; prizes per 01 as above. — [Springer chapter](https://link.springer.com/chapter/10.1007/978-3-642-60408-9_3); [01 Q1](01_primary_sources_history.md) [PROVEN per 01; not re-checked by me]
- **Definition conventions in Erdős's own sources** (my reads unless marked):

  | Source | Year | r_k(n) means | Read by |
  |---|---|---|---|
  | Er73 p.118 | 1971/73 | maximum size | me |
  | Er75b p.296 | 1974/75 | smallest size forcing a k-AP (= max + 1) | me |
  | Er76g p.286–287 | 1974/76 | maximum size | me |
  | ErGr79 p.327 | 1979 | least size forcing a k-AP | me |
  | Er80 §1 | 1978/80 | smallest size forcing a k-AP | 01 |
  | Er81 §II | 1979/81 | smallest size forcing a k-AP | 01 |
  | Er97c | ≤ 1996 | "(context)" | 01 |
  | Va99 1.27 | 1999 | maximum size | me |
  | erdosproblems /142 | — | maximum size | me |
  | formal-conjectures `142.lean` | — | maxCard | 04 |

  — [Er73](https://www.renyi.hu/~p_erdos/1973-21.pdf), [Er75b](https://www.renyi.hu/~p_erdos/1975-30.pdf), [Er76g](https://www.renyi.hu/~p_erdos/1977-26.pdf), [ErGr79](https://www.renyi.hu/~p_erdos/1979-07.pdf), [01](01_primary_sources_history.md) [PROVEN, P]

### Inferences
- The off-by-one convention is irrelevant to every asymptotic statement, including the ratio question: (a+1)/(b+1) ~ a/b when a, b → ∞. It matters only for exact values and small-N tables. [PROVEN-elementary]
- The prize "$10000" on the site rests on Er81 alone. Er97c, the last word, says $1000. Er76g and Er80 have no prize for the asymptotic formula. [PROVEN, documentary, combining 01 and my reads]

### Gaps
- **Human task.** Read Er97c pp. 50–52 in a licensed copy (1st edition 1997; 2nd edition 2013, pp. 51–70). Record the exact definition of r_k on p. 50 or 51, the exact sentence carrying $500 and $1000, and whether "This is probably unattackable at present" refers to one offer or both.
- Va99's compilers are still unnamed.

---

## Q6. Do #201, #1178 or #1186 give an indirect route to the ratio question?

### Takeaway
None gives a route to the full ratio question.
- **#201** (G_k(N), the largest k-AP-free subset guaranteed in *any* N integers; Komlós–Sulyok–Szemerédi: R_k ≪ G_k) yields only the trivial-order lower bound r_k(N)/r_{k+1}(N) ≫ δ_k(r_{k+1}(N)).
- **#1178** (Brown–Erdős–Sós, d_r(e) = (r−2)e + 3) carries a *portal*. Erdős asked in [Er75b] whether ex₃(n, F_k) ≍ n·r_{k−3}(n), where F_k is the family of 3-graphs on k vertices with k − 3 edges. If that held for consecutive k with uniform constants, the ratio question would become equivalent to a ratio question for hypergraph Turán numbers. Only lower-bound transfers are known, by Ruzsa for k = 6, 7, 8 according to Erdős.
- **#1186** (δ_k, the minimal density of monochromatic k-APs in 2-colourings) is a sibling "asymptotic formula" wish from the same Er80 passage (p. 93), not a route.

### Cited Findings
- **#201.** For N integers, G_k(N) is the size of the largest k-AP-free subset that is always guaranteed. How does it relate to R_k(N)? Is R₃(N)/G₃(N) → 1?
  - First studied by Riddell [Ri69].
  - G_k ≤ R_k trivially. G₃(5) = 3 while R₃(5) = 4; G₃(14) ≤ 7 while R₃(14) = 8.
  - Komlós–Sulyok–Szemerédi [KSS75] showed R_k(N) ≪_k G_k(N).
  — [erdosproblems /latex/201](https://www.erdosproblems.com/latex/201) [PROVEN, P]. Er73 p.119 already records g_k ≤ r_k, Riddell's g₃(n) > c√n and g_k(n) > cn^{1−2/k}, g₄(n) > cn^{2/3} (Erdős–Riddell), and Szemerédi's claimed g₃(n) > n^{1−ε}. — [Er73 scan](https://www.renyi.hu/~p_erdos/1973-21.pdf) [PROVEN, P]
- **#1178** (fetched 2026-11-30 UTC). Prove d_r(e) = (r−2)e + 3 for all r, e ≥ 3 (Brown–Erdős–Sós).
  - Known: BES proved ≥; Ruzsa–Szemerédi d₃(3) = 6; Erdős–Frankl–Rödl d_r(3); Sárközy–Selkow d_r(e) ≤ (r−2)e + 2 + ⌊log₂e⌋; Solymosi–Solymosi d₃(10) ≤ 14; Conlon–Gishboliner–Levanzov–Shapira d₃(e) ≤ e + O(log e/log log e).
  - **Er75b:** is ex₃(n, F) ≍ n·r_{k−3}(n) for F = all 3-graphs on k vertices with k − 3 edges? Ruzsa proved the lower bound for k = 6, 7, 8 (per Erdős). See #1157 for the general case.
  — [erdosproblems /latex/1178](https://www.erdosproblems.com/latex/1178); [1178.lean](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1178.lean) [PROVEN, P]
- **#1157** (general (k vertices, s edges) BES problem; the general lower bound ex_r(n, F) ≫ n^{(rs−k)/(s−1)}), **#716** (the (6,3) problem, solved by Ruzsa–Szemerédi) and **#1076** ((k, k−2) ~ n²/6, proved by Bohman–Warnke and by Glock–Kühn–Lo–Osthus) are the neighbouring entries. — [/latex/1157](https://www.erdosproblems.com/latex/1157), [/latex/716](https://www.erdosproblems.com/latex/716), [/latex/1076](https://www.erdosproblems.com/latex/1076) [PROVEN, P]
- **#1186.** Find reasonable bounds, or even an asymptotic formula, for δ_k, where every 2-colouring of [n] has ≥ (δ_k + o(1))n² monochromatic k-APs. — [/latex/1186](https://www.erdosproblems.com/latex/1186); [1186.lean](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1186.lean) [PROVEN, P]
  - In [Er80] Erdős suggests an asymptotic formula might be obtainable; the site calls this unlikely.
  - Van der Waerden gives δ_k ≫_k 1; a random colouring gives δ_k ≤ 1/((k−1)2^k).
  - Parrilo–Robertson–Saracino: 1675/32768 ≈ 0.0511 ≤ δ₃ ≤ 117/2192 ≈ 0.0533. Graham offered $100 for δ₃ in 1999.
  - Over F_p: δ̃₃ = 1/8; Wolf: 1/32 ≤ δ̃₄ ≤ (1 − 1/259200)/16; Lu–Peng: 7/192 ≤ δ̃₄ ≤ 17/300.
  - The formal-conjectures file pins the definition to [Er80, p. 93].

### Inferences
- **#201 route** [PROVEN-elementary, own]. Let A ⊆ [N] be extremal (k+1)-AP-free, with |A| = M := r_{k+1}(N). By KSS, A contains a k-AP-free subset of size ≥ c_k·r_k(M), and that subset lies in [N]. So r_k(N) ≥ c_k·r_k(r_{k+1}(N)), i.e. r_k(N)/r_{k+1}(N) ≥ c_k·δ_k(M). Since log M = (1 − o(1))·log N, this is the trivial bound r_k/r_{k+1} ≥ δ_k(N) up to lower-order terms. **#201 cannot separate r_k from r_{k+1}.** Its open question (R₃/G₃ → 1?) concerns the k-AP-free hereditary constant, not the step from k to k+1. This is an instructive "looks like a route, isn't one" case.
- **#1178 portal** [HEURISTIC]. Suppose ex₃(n, F_{e+3}) ≍ n·r_e(n) held for e and e+1, with constants uniform in n. Then r_e/r_{e+1} → 0 would be equivalent to ex₃(n, F_{e+3}) = o(ex₃(n, F_{e+4})).
  - The derived corollary of Q1 (some j ≤ 64 has liminf r_j/r_{j+1} = 0) would then transfer to "some e ≤ 64 has liminf ex₃(n, F_{e+3})/ex₃(n, F_{e+4}) = 0".
  - Only the lower-bound direction (Ruzsa-type constructions) exists. The upper bound n·r_e(n) is open even for (6,3): removal-lemma bounds lose a tower. So the portal is closed today.
  - Hypergraph upper bounds of BES type are the natural place where a "degree-3 invariant" (Q3) might be cheaper.
- **#1186** [HEURISTIC]. δ_k is a constant, not an N-dependent function, so no ratio question in N exists. In k, δ_{k+1}/δ_k ≤ (something)/2 is plausible from the random-colouring bound, but nothing about r_k follows. The connection is only the shared Er80 page and the shared "asymptotic formula" phrasing.
- **arXiv:2606.24139** (a suggested source; checked). S. Korsky, "Arithmetic Progression-Free Subset-Sum Sets", 23 Jun 2026. It studies the Erdős–Sárközy function g_k(n), the least N such that some n-subset of [N] has a k-AP-free subset-sum set.
  - k = 3: a lower bound via central trinomial coefficients.
  - k ≥ 4: a lower bound ((k−1)/(k−2))ⁿ, and a carry-free digit upper construction.
  - Tangential: an exponential-scale "k versus k+1" family where k = 3 and k ≥ 4 provably behave differently, which is the opposite of the r_k situation. — [arXiv:2606.24139](https://arxiv.org/abs/2606.24139) [PROVEN, P, preprint]

### Gaps
- #1157's full commentary was read only as fetched; Er75b's hypergraph passage (pp. 299–310) and Ruzsa's lower-bound constructions for k = 6, 7, 8 were not read.
- Whether any published result gives ex₃(n, F_k) ≤ C·n·r_{k−3}(n) for some k was not searched.
- #1186's site page was read; its forum thread was not.

---

## Gaps, holes and blindspots

- **gap** — No access to MathSciNet or Google Scholar citation lists. zbMATH Open `ci:` data is sparse: 2 citers for Er80, 1 for Er76g. "Nobody has stated the corollary" is an absence-of-evidence claim over a few databases and about a dozen full texts.
- **gap** — Er97c pp. 50–52 were not re-read (licensed copy needed; human task). The premise "Er97c defines r_k as the smallest forcing size" is unverified.
- **gap** — Er77c (LNM 626, 1977) is unreadable from the Rényi archive, because 1976-34.pdf holds the Erdős–Hall group-theory paper. The Erdős–Graham 1980 monograph and Er75b pp. 299–310 were not read. The ratio remark could be in any of them.
- **gap** — Rankin 1960/61 (doi:10.1017/S0080454100017726) was not read. The exponent 1/⌈log₂k⌉ rests on O'Bryant, Fox–Pohoata and Fox–Hunter restatements, against Er73's 1/(k−1).
- **gap** — The journal status of Bloom–Sisask 2309.02353 and Raghavan 2603.27045 is unknown, so the refereed threshold could already be 512 or 64.
- **gap** — Bloom–Sisask's 5/41 is untraced.
- **gap** — Hunter's announced large-k building-block paper was not found.
- **gap** — Whether PRN's transfer principle accepts the Kelley–Meka or Raghavan bounds was not checked.
- **gap** — The F₅ⁿ (or F_pⁿ) analogue of the ratio question is unexplored: are there 4-AP-free sets above the 3-AP Ellenberg–Gijswijt bound (≈ 4.4618ⁿ for p = 5)? (→ 06)
- **hole** — Proposition D (D4), the D3 density refinement and the D6 dichotomy are unreviewed own derivations. Nobody has checked them independently or formalised them.
- **hole** — The cubic-level-set computation (Q3) and the "paradigm reason" are mine. The reason is a heuristic about one family of constructions, not a theorem about all constructions.
- **blindspot** — Non-English and older literature (Hungarian Mat. Lapok surveys, Soviet-era work), conference abstracts and talk slides were not searched for the ratio remark or the corollary.
- **blindspot** — Szemerédi's own writings from 1974–1990 were not checked.
- **blindspot** — No numerical exploration of r_{k+1}(N) − r_k(N) beyond 04's OEIS ratios. The point where Proposition D's gain exceeds 1 is not estimated.
- **gap** — Whether r_{k+1}(N) − r_k(N) → ∞ for **all** large N, and whether limsup r₄/r₃ > 1, remain open to me.
- **concern** — Tooling: Firecrawl credits ran out mid-task (the daily allowance resets later), so no OCR. erdosproblems.com refused WebFetch (403) and was intermittently 502. Rényi-archive downloads reset repeatedly, and one truncated file looked like a corrupt PDF. A less careful agent could conclude "PDF broken, source unreadable".
- **concern** — Search-engine summaries distorted sources twice:
  - one summary claimed Prove2Me says the ratio statement implies #3, which the page does not say;
  - one rendered O'Bryant's n-th root as a square root.

  AI-summarised search output is not evidence.
- **dilemma** — Which threshold to report: refereed only (j ≤ 2048), preprint (512), or a 2026 preprint (64)? Reporting only "64" overstates certainty, and reporting only "4096" understates the state of the art. Keep all rows, as D1 does. **[Correction, Finalize pass 2026-11-30 PT: the refereed-only threshold is j ≤ 4096; E142-X-212.]**
- **issue** — The site's #142 omits Er76g, which holds the earliest version of both the asymptotic-formula request and the ratio remark. It also attributes the remark to Erdős rather than Szemerédi.

## Contradictions / disputed points

- **Attribution.** Er76g says Szemerédi "pointed out" the limit could not be proved, and Er80 says Szemerédi "remarks" it; erdosproblems.com/142 says "he [Erdős] remarks". Resolved in favour of Szemerédi by both primary sources.
- **Scope of the remark.**
  - Er76g states the limit without a quantifier on k or a "k = 3" restriction.
  - Er80 adds that, as far as Erdős knows, it is not proved for k = 3.
  - The site says it is not known "for any k ≥ 3".
  - Since 2023–26 a weakened form *is* known: liminf = 0 for an unknown j. Taken literally the site's sentence remains true, but it can mislead.
- **Rankin's exponent.** Er73 p.119 prints 1/(k−1); modern sources print 1/⌈log₂k⌉. For k = 4 the Er73 version would be a strictly better 4-AP construction (exponent 1/3), and combined with Raghavan it would put the r₃ = o(r_k) threshold at k = 8 instead of 65. Treated as an Erdős misprint or misremembering, but the original was not read.
- **Rankin's date.** Er73 "[1962]"; ErGr79 "(60)"; Fox–Pohoata and Fox–Hunter "65 (1960/61), 332–344". Consistent with 04's unresolved conflict.
- **Dates in Er75b.** Roth's theorem is dated 1951 (the paper is 1953) and Szemerédi's r₄ = o(n) 1967 (published 1969). These are probably dates of discovery, not publication.
- **Erdős–Turán "for every k".** Er76g (and Er75b) say they conjectured r_k = o(n) "for every k" more than 40 years earlier. Green 2026 notes that the k-general conjecture is not written in ET36 and first appears in print in 1961. Erdős's later recollection versus the documentary record.
- **PRN integer exponent.**
  - The theorem statement in the body of v2 (Theorem 1.3) is f₃(A) ≤ N/(log N)^{1+c}.
  - Dossier file 04 reports "every subset of size ≫ N/(log N)^{1−ε} contains a 3-AP" (probably from the abstract or v1).
  - My extraction of the v2 abstract shows "(log N)^{1+?}" with an unreadable glyph, quantified "for all ε > 0".
  - Unresolved: the abstract and v1 should be read by eye. The body statement (1 + c) is the one to cite.
- **Exponential bounds for 4-APs in Z_qⁿ.** Hongze Li 1610.00247 (unpublished v3, 2016) claims them for all q ≥ k, prime power, with c = 0.8415q for large q. Green's *100 open problems* (2024 update) says such bounds for 4-APs over F₅ have not been achieved. Either Li's argument fails, or it uses a different notion, or its constant is trivial for small q.
- **Archive labelling.** The Rényi index entry "1976-34 = Problems and results on combinatorial number theory III" versus the file's content, Erdős–Hall, "Probabilistic methods in group theory II".
- **Threshold claims inside the project.** 08a and 91 say "≤ 512, or ≤ 64 if Raghavan"; the Codex atlas says "j ∈ {3..64}" (conditional on Raghavan, as it notes). The audit in X_codex_astra_top_level.md (row X2) says the robust unconditional version is 513 (from Bloom–Sisask). D2 here adds that the *refereed* version is 2049/2048. These are consistent once each row's source status is stated; they conflict only when reported without it. **[Correction, Finalize pass 2026-11-30 PT: the refereed version is 4097/4096; E142-X-212.]**

## Weird, opposite and distorted angles in this scope

- **The existential ghost.** We know non-constructively that some j ∈ [3, 64] (Raghavan) or [3, 2048] (refereed) satisfies liminf r_j/r_{j+1} = 0, and even that r_j/r_{j+1} → 0 along a set of upper density ≥ 1/62. We cannot name j. The answer to a 1974 question exists as a pigeonhole shadow: a partial result that looks like an answer. **[Correction, Finalize pass 2026-11-30 PT: refereed [3, 4096]; E142-X-212.]**
- **The opposite conjecture is alive.** No theorem excludes r₄(N) = (1 + o(1))·r₃(N), or even r₄(N) ≤ 2r₃(N) for all N. "liminf r₃/r₄ > 0" is consistent with all known mathematics. Meanwhile the small-N data (r₃/r₄ ≈ 0.57) and naive digit sets (N^{0.683} against N^{0.631}) suggest a large gap. An uncanny valley: obvious on data, invisible to theory.
- **Additive, not multiplicative.** We *can* now prove that the gap r_{k+1} − r_k is unbounded on almost all N (Proposition D), but not that it is ≥ 1% of r_k. The gap grows like N^{o(1)}, which is invisible at the scale of r_k.
- **Erdős's phantom construction.** The 1/(k−1) misprint in Er73 describes exactly the "strictly better 4-AP-free construction" that Q3 asks about. If it were real, Raghavan's 2026 bound would settle "r₃ = o(r₈)". A source error that would have answered part of the question.
- **The ratio question inverts difficulty.** Proving r_k/r_{k+1} → 0 for small k needs strong upper bounds for short progressions (k = 4 needs exponent > 1/3, double the present record for r₃). For large k = 2ⁿ it needs only θ > 1/(n+1), but for longer progressions, where upper bounds are weakest. The easiest-looking case (k = 3) is structurally the hardest: r₃ and r₄ share O'Bryant's block, so no comparison of bounds can ever settle it.
- **A route that isn't one.** #201 (KSS) looks like a bridge from r_{k+1}-extremal sets to r_k, but returns only the trivial bound. #1178 is a real portal (hypergraph Turán ratios), but it is locked on the upper-bound side by tower-type removal lemmas.
- **The coloring mirror.** For van der Waerden numbers the analogue "w(3;r) = o(w(k;r)) for large k" follows from Kelley–Meka and Rankin, and the 2026 paper of Fox and Hunter states both ingredients side by side without drawing the conclusion. Experts write the premises and leave out the corollary in both worlds.
- **Exponential-scale cousin.** In Korsky's subset-sum problem (2606.24139) k = 3 and k ≥ 4 behave provably differently: central-trinomial growth against ((k−1)/(k−2))ⁿ. There, "k versus k+1" separation is easy because the problem lives at exponential scale.
- **Definitions that drift between max and max + 1 inside one author's papers** (Er73/Er76g/Va99 versus Er75b/ErGr79/Er80/Er81). The difference is harmless asymptotically, but it would quietly corrupt any exact table or Lean statement that mixes sources.
- **Archives that lie.** The Rényi archive serves the wrong paper for Er77c. Truncated downloads look like broken PDFs. Search engines summarise papers into claims they do not make. A research agent's "primary source" can be corrupted at three layers before any mathematics is read.
- **Nonsense-but-instructive.** Asking for r_k(N)/r_{k+1}(N) → 0 "uniformly in k" is meaningless: for k > N both sides equal N. Any meaningful version must fix k, or let k grow slowly with N. The latter is an unexplored regime: with k = k(N), Rankin's exponent 1/⌈log₂k⌉ → 0, which suggests the ratio of r₃ to r_{k(N)} tends to 0 extremely fast. [SPECULATION: O'Bryant's C_k and main-term coefficient n·2^{(n−1)/2} are not uniform in k, so a uniform statement needs a check.]

## Leads not followed (and why)

- **Er77c** (Number Theory Day, LNM 626, 1977, pp. 43–72): the archive file is mislabelled. A licensed Springer copy or a library is needed.
- **Erdős–Graham monograph (1980)** and **Er75b pp. 299–310**: time and tool budget. Er75b also holds the hypergraph question behind #1178.
- **Szemerédi's own papers** (Acta Arith. 27 (1975); Acta Math. Hungar. 56 (1990)): budget. They are unlikely to contain a conversational remark.
- **MathSciNet / Google Scholar citers of Er76g (MR0444552) and Er80 (MR 81m:10001)**: no access. Needs a human with a subscription.
- **Er97c pp. 50–52 in a licensed copy**: human task, as specified.
- **Rankin 1960/61 original**: paywalled (Cambridge). It would settle the Er73 misprint question definitively.
- **Łaba–Lacey (arXiv math/0108155)** statement of Rankin's exponent: not fetched; the three modern sources already agree.
- **Abbott–Liu–Riddell 1974** (cited in Er76g's §1 references): only the Cambridge landing page was seen, which defines h(m, n, ℓ), f(n, ℓ) and g(n, ℓ) (the #201 circle). Full text not read; it may contain relations between different k.
- **Balogh–Liu–Sharifzadeh Thm 1.7** ((k+1)-AP-free sets of primes with f_k = o(|S|)): not read beyond PRN's description.
- **PRN Prop. 5.1 with Kelley–Meka or Raghavan inputs**: would need a careful reading of conditions (5.1)–(5.2). Budget.
- **The F₅ⁿ analogue of the ratio question**: handed to 06. It needs a survey of 4-AP-free constructions in F_pⁿ.
- **Numerical evaluation of Proposition D's gain at feasible N**, and an exact-computation check of r_{k+1} − r_k growth: handed to the computation agents (C1/R4).
- **Formalising D1–D4 in Lean** (the telescoping identity is already in Neon4's `Reductions.lean` per X_neon_4 N017): handed to R5.
- **Firecrawl OCR and research tools**: credits exhausted during the task; visual reading of page images was used instead.
- **zbMATH full-text search of reviews for "r_{k+1}"**: the API syntax for review full text was not explored. Only `ci:` citation queries were run.
