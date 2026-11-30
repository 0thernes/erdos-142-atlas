# 04 · Bounds for r_k(N) with k ≥ 4, and Erdős's question whether r_k(N)/r_{k+1}(N) → 0

> **AI-assisted working document, not peer-reviewed.**
> Prepared for the user by claude-opus-5-5 (Claude Opus 5.5, workflow research subagent "04"), 2026-11-29 PT (2026-11-30 UTC). "I" means that model. Scope: upper and lower bounds for r_k(N), k ≥ 4; quantitative Gowers-norm inverse theorems as they bear on r_k; the "exponent of the exponent" table; everything I could find on comparing r_k with r_{k+1}. Cross-links to other scopes are marked → 0x.

**Conventions.**
- r_k(N) = max |A| over A ⊆ {1,…,N} with no k-term AP a, a+d, …, a+(k−1)d, d ≠ 0. All logs natural unless "log₂". n = n(k) := ⌈log₂ k⌉.
- S_k(N) := log(N / r_k(N)) is the "saving". α_k := the exponent in S_k(N) = (log N)^{α_k+o(1)}, i.e. log S_k(N) / log log N (the task's "log log(N/r_k)/log log N"). β_k := log S_k(N) / log log log N (a finer scale needed for k ≥ 4).
- Epistemic tags: [PROVEN] (with citation), [CONSENSUS], [HEURISTIC], [SPECULATION], [UNVERIFIED]. Provenance qualifiers: *peer-reviewed*, *arXiv preprint vN*, *unrefereed AI manuscript*, *Lean (not re-checked by me)*, *own derivation (unreviewed)*. Source tiers: (P) primary, (S) secondary, (W) weak.
- Finding classes in the last sections follow the dossier standard (bug, error, issue, problem, concern, dilemma, conflict, gap, hole, blindspot).
- Pinned versions (fetched 2026-11-29 PT): openai/math `main` = 3344da59991e (2026-11-25); the Szemerédi paper and its Lean model are unchanged since commit adc7f1241b42 (2026-10-06), paper.pdf SHA-256 481eaf7730dc…59be. google-deepmind/formal-conjectures `main` = d0fda0934a9d (2026-11-29); `ErdosProblems/142.lean` last changed in c55b4a316a00 (2026-11-23). teorth/erdosproblems `main` = 9ccd48d72179 (2026-11-30 UTC). erdosproblems.com/142 "last edited 27 November 2026"; /3 "last edited 16 October 2026"; /140 "last edited 20 December 2025".
- All ten DOIs cited below resolve at doi.org (HTTP 302). Nine of the ten Crossref records parsed and carry no retraction or update flag; Gowers 1998 (doi:10.1007/s000390050065) resolves, but its Crossref record failed to parse on my side (character encoding), so its retraction status is unchecked (checked 2026-11-29 PT). arXiv-only items cannot be retraction-checked this way.

---

## Q1 — Upper bounds for r_k(N), k ≥ 4: the full chain to November 2026

### Takeaway
The best **human, refereed** bounds are: k = 4, r_4(N) ≪ N/(log N)^c (Green–Tao 2017); k = 5, r_5(N) ≪ N·exp(−(log log N)^c) (Leng–Sah–Sawhney, MPCPS 2024); k ≥ 6, only Gowers 2001 (N/(log log N)^{c_k}) is refereed, while Leng–Sah–Sawhney's N·exp(−(log log N)^{c_k}) for all k ≥ 5 is an accepted but still "Submitted" preprint. I found no human improvement for any k ≥ 4 during 2024–2026 beyond LSS. On 6 Oct 2026 OpenAI released an **unrefereed, AI-generated** 198-page manuscript claiming r_k(N) ≤ C_k·N·exp(−c_k(log N)^{ε_k}) for every k ≥ 3, with a Lean library that claims to machine-check only the much weaker r_k(N) ≤ C·N·exp(−c(log log N)^{1+η}) and the Erdős #3 corollary. Nobody (including me) has publicly reported building that Lean code, and the community database records #3 as "open (Lean)", i.e. not yet digested by a human reader.

### Cited Findings

**Classical chain (all [PROVEN], peer-reviewed unless noted)**
- Szemerédi 1969: r_4(N) = o(N). Acta Math. Acad. Sci. Hungar. 20 (1969), 89–104, doi:10.1007/BF01894569 (P) — citation as listed in the OpenAI paper's bibliography [44] and confirmed by Crossref title "On sets of integers containing no four elements in arithmetic progression" — [Crossref via doi.org](https://doi.org/10.1007/BF01894569); [OpenAI paper refs](https://github.com/openai/math/blob/main/preprints/Quasipolynomial-Bounds-for-Arithmetic-Progressions-September-23-2026/paper.pdf).
- Szemerédi 1975: r_k(N) = o(N) for every k. Acta Arith. 27 (1975), 199–245, doi:10.4064/aa-27-1-199-245 — [doi.org](https://doi.org/10.4064/aa-27-1-199-245). No usable rate; Green's 2026 JLMS survey table lists both Szemerédi results simply as o(N) — [Green 2026, JLMS, doi:10.1112/jlms.70483](https://londmathsoc.onlinelibrary.wiley.com/doi/10.1112/jlms.70483) ([ORA PDF](https://ora.ox.ac.uk/objects/uuid:6a36bf38-fd56-449e-b21a-6fd36bb4e6a4/files/r8p58pg48j); my reading was an automated extraction, see Contradictions).
- Gowers 1998 (k = 4): r_4(N) ≪ N(log log N)^{−c}, GAFA 8 (1998), 529–551, doi:10.1007/s000390050065 — stated in [Green–Tao III abstract](https://arxiv.org/abs/1705.01703); citation per [OpenAI paper refs](https://github.com/openai/math/blob/main/preprints/Quasipolynomial-Bounds-for-Arithmetic-Progressions-September-23-2026/paper.pdf).
- Gowers 2001 (all k): r_k(N) ≪ N/(log log N)^{c_k}, GAFA 11 (2001), 465–588, doi:10.1007/s00039-001-0332-9 — form and citation from the [erdosproblems #3 LaTeX source](https://www.erdosproblems.com/latex/3). The constant c_k = 2^{−2^{k+9}} is reported by text extractions of the paper and later surveys (e.g. [typeset.io rendering](https://www.typeset.io/pdf/a-new-proof-of-szemeredi-s-theorem-44wwn5wfko.pdf)); I did not read the primary page myself → constant **[UNVERIFIED in primary, consistent across ≥2 secondary renderings]**.
- Green–Tao 2005/2009 ("New bounds II", [arXiv math/0610604](https://arxiv.org/abs/math/0610604)): r_4(N) ≪ N·exp(−c√(log log N)) — stated in [Green–Tao III abstract](https://arxiv.org/abs/1705.01703). Book/page details of the published version: [UNVERIFIED].
- Green–Tao 2017 ("New bounds III"): r_4(N) ≪ N(log N)^{−c}, which the authors say "appears to be the limit of our methods"; Mathematika 63 (2017), no. 3, 944–1040, doi:10.1112/S0025579317000316; [arXiv 1705.01703v3](https://arxiv.org/abs/1705.01703) (10 Aug 2017). c is not explicit in the abstract [UNVERIFIED whether explicit in the body].
- Leng–Sah–Sawhney, five-term paper: r_5(N) ≪ N·exp(−(log log N)^c); [arXiv 2312.10776](https://arxiv.org/abs/2312.10776); Math. Proc. Cambridge Philos. Soc. 177 (2024), no. 3, 371–413, doi:10.1017/S0305004124000264 (listed under "Publications" on [Sawhney's page](https://www.mit.edu/~msawhney/publications.html)). The general-k paper's introduction calls its main result "an extension of this bound for all k≥5" — [arXiv 2402.17995 HTML](https://arxiv.org/html/2402.17995). [PROVEN, peer-reviewed; the exact form is inferred from that sentence and from Green's 2026 survey table, as I did not read the five-term abstract directly]
- Leng–Sah–Sawhney, general k: for every k ≥ 5 there is c_k > 0 with r_k(N) ≪ N·exp(−(log log N)^{c_k}); proof = quasipolynomial U^k inverse theorem + the Heath-Brown/Szemerédi density-increment strategy as reformulated by Green–Tao — [arXiv 2402.17995v2](https://arxiv.org/abs/2402.17995) (28–29 Feb 2024, 13 pp). The OpenAI paper summarises it as 0 < c_k < 1. Status: "Submitted" in the Preprints list of [Sawhney's page](https://www.mit.edu/~msawhney/publications.html) (fetched 2026-11-29). **[PROVEN as preprint; CONSENSUS acceptance]**: cited as the state of the art by [erdosproblems #3](https://www.erdosproblems.com/3), Green's 2026 survey, and the OpenAI paper.
- k = 4 check: an LSS-shape bound N·exp(−(log log N)^{c}) with c < 1 is *weaker* than Green–Tao's N(log N)^{−c} = N·exp(−c log log N), so for k = 4 the human record remains Green–Tao 2017 [PROVEN — comparison of shapes].

**2024–2026 developments for k ≥ 4**
- Human literature: I found **no** human paper improving any k ≥ 4 upper bound after LSS (searches 2026-11-29 PT: WebSearch, Firecrawl, arXiv abstract pages). Independent corroboration: the OpenAI paper's own "Prior density bounds" section (dated 23 Sep 2026) lists only Gowers, Green–Tao (k = 4) and LSS (k ≥ 5) — [OpenAI paper §1.2](https://github.com/openai/math/blob/main/preprints/Quasipolynomial-Bounds-for-Arithmetic-Progressions-September-23-2026/paper.pdf); and T. Bloom's 8 Oct 2026 post says that for k ≥ 4 the known bounds "were much weaker" than the new claim — [erdosproblems blog:10](https://www.erdosproblems.com/forum/thread/blog:10). [CONSENSUS; my negative search is UNVERIFIED-negative.]
- 2026 arXiv items with "Szemerédi" in the title (random differences / arithmetic Kakeya arXiv 2610.18859; polynomial Szemerédi arXiv 2610.12032) do not concern r_k(N) for k ≥ 4 — [search results](https://arxiv.org/pdf/2610.18859). [PROVEN as titles; content not read]
- **OpenAI family 159** (P; unrefereed AI manuscript). Repo README: manuscripts "produced by an unnamed internal OpenAI model", ~3 hours of ChatGPT Pro thinking compute per result on average, ~4,000 problems posed, 730 manuscripts in 375 families, ~42% of top-line results formalised; unformalised results "could have issues" — [openai/math README](https://github.com/openai/math/blob/main/README.md). Catalogue entry 159 "Erdős's reciprocal-sum conjecture and quasipolynomial Szemerédi bounds" — [CONTENTS.md](https://github.com/openai/math/blob/main/CONTENTS.md#family-159).
  - Paper Theorem 1.1 (manuscript dated 23 Sep 2026, author "OpenAI", 198 pp.): for each fixed k ≥ 3 there are C_k, c_k, ε_k > 0 with r_k(N) ≤ C_k·N·exp(−c_k(log N)^{ε_k}) for all N ≥ 2; equivalently a δ-dense subset of [N] has a k-AP once log N ≥ A_k(2 + log(1/δ))^{A_k}. The paper says the exponent "is not optimized" and claims no improvement of the 3-term exponent. Corollary 1.2 = Erdős #3 (divergent reciprocal sum ⇒ APs of every length), via Σ_m 2^{−m} r_k(2^m) < ∞ — [paper.pdf](https://github.com/openai/math/blob/main/preprints/Quasipolynomial-Bounds-for-Arithmetic-Progressions-September-23-2026/paper.pdf). **[UNVERIFIED]**
  - Further claimed consequences in the same paper (all [UNVERIFIED]): Σ_{a∈A}(log(2+a))^B/a = ∞ already forces APs of every length; it "recovers" the Green–Tao relative-density theorem for primes; van der Waerden numbers satisfy W_r(k) ≤ exp(A_k(2 + log r)^{A_k}); a companion OpenAI paper claims W_r(k) > exp((log r)²/(64 log 2)) for r ≥ 256, k ≥ 3 — [paper §1.1, §1.4](https://github.com/openai/math/blob/main/preprints/Quasipolynomial-Bounds-for-Arithmetic-Progressions-September-23-2026/paper.pdf).
  - Claimed mechanism (paraphrase of §1.3): density increments are taken on "triangular polynomial cells" (integer blocks b_1,…,b_D determined successively by narrow polynomial constraints of weighted degree ≤ h), not on sub-progressions, so the total logarithmic loss of length across the O_k(1 + log 1/δ) increments stays polynomial in log(1/δ). External inputs: the LSS interval inverse theorem [35, Thm 1.2], Schoen–Sisask almost-periodicity (Forum Math. Sigma 4 (2016) e5), Kelley–Meka unbalancing/sifting (degree one), a cube version of Conlon–Fox–Zhao densification, Leng's equidistribution (arXiv 2312.10772) — [paper §1.3, refs](https://github.com/openai/math/blob/main/preprints/Quasipolynomial-Bounds-for-Arithmetic-Progressions-September-23-2026/paper.pdf). [UNVERIFIED]
  - Lean layer. `lean/OAI/Combinatorics/Progressions/Model.lean` defines `extremalNumber k N` (max card of an AP-free subset of `Finset.Icc 1 N`, AP meaning ∃ a d : ℕ, 0 < d, a + i·d ∈ S for all i < k) and `QuantitativeDensityBound k`: ∃ C, c, η > 0 such that for all N ≥ 3, extremalNumber k N ≤ C·N·exp(−c·(log log N)^{1+η}). `Results/Conclusions.lean` states `theorem manuscript_main_theorems : QuantitativeDensityTheorem ∧ ReciprocalProgressionTheorem` (QuantitativeDensityTheorem := ∀ k ≥ 3, QuantitativeDensityBound k) — [Model.lean](https://github.com/openai/math/blob/main/lean/OAI/Combinatorics/Progressions/Model.lean), [Conclusions.lean](https://github.com/openai/math/blob/main/lean/OAI/Combinatorics/Progressions/Results/Conclusions.lean). The Comparator challenge [ErdosReciprocal.lean](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/ErdosReciprocal.lean) contains only the Erdős #3 statement (with `sorry`); its JSON names solution module `OAI.Combinatorics.Progressions.Main`, permitted axioms propext, Quot.sound, Classical.choice, and `enable_nanoda: false`. The repo's own scope note: the paper's quantitative bound "is outside this statement" — [lean/docs/159.md](https://github.com/openai/math/blob/main/lean/docs/159.md). **[UNVERIFIED by me: I did not build the library or run Comparator.]**
  - Bloom (8 Oct 2026): has not checked that any formalisation compiles or that challenge statements are faithful; the Lean code "appears to prove the weaker bound" |A| ≤ exp(−(log log N)^{1+c_k})·N; the PDF uses "essentially all of the existing techniques" (density increments, almost-periodicity, Kelley–Meka ideas, Gowers inverse theory, LSS) — [blog:10](https://www.erdosproblems.com/forum/thread/blog:10). (P, curated)
  - Status in the community database: #3 informal status "open" (2025-08-31); formal status "Lean" (2026-10-16), linked to Conclusions.lean#L38 at commit adc7f124 and "linked as the formal proof of erdos_3 in formal-conjectures (#6898)", with the note that it is not yet digested by a human reader; overall state "open (Lean)" — [teorth/erdosproblems data/problems.yaml](https://github.com/teorth/erdosproblems/blob/main/data/problems.yaml). [PROVEN as recorded status]
  - erdosproblems #3 now says a formalised proof of Erdős's original conjecture "is available" and that r_k(N) ≪_C N/(log N)^C for every C is "now known for all k ≥ 3" — [erdosproblems.com/3](https://www.erdosproblems.com/3) (edited 16 Oct 2026).
  - Withdrawal base rate in the same release: three Hodge-related manuscripts were withdrawn on 7 Oct 2026 for a sign error, and 14 others were revised — [history.md](https://github.com/openai/math/blob/main/history.md). Family 159 has no recorded revision (paper.pdf unchanged since the initial commit). [PROVEN as repository record]

**Fidelity ladder for the 2026 claims (one row per strength; user sign-off: pending)**

| Layer | Statement (my notation) | Where | State on 2026-11-29 PT |
|---|---|---|---|
| L1 paper | ∀k≥3 ∃C_k,c_k,ε_k>0: r_k(N) ≤ C_k N exp(−c_k (log N)^{ε_k}), N ≥ 2 | paper.pdf Thm 1.1 | unrefereed AI manuscript; ε_k unspecified; no human report of having checked it |
| L2 Lean model | ∀k≥3 ∃C,c,η>0 ∀N≥3: r_k(N) ≤ C N exp(−c (log log N)^{1+η}) | Model.lean + Conclusions.lean | claimed kernel-checked; *not* covered by the Comparator challenge; no public build log found (repo CI has only a PR-lock workflow) |
| L3 Comparator | ∀A⊆ℕ: Σ_{n∈A}1/n = ∞ ⇒ ∀k, A has a k-AP with d>0 | ErdosReciprocal.lean/.json | linked as formal proof of erdos_3 (formal-conjectures #6898, per teorth db); nanoda disabled in the config |
| L4 site summary | "formalised proof … available"; PDF "claims" exp(−(log N)^{c_k}) | erdosproblems.com/3 | summary only |
| L5 site parenthetical | r_k ≪_C N/(log N)^C "now known for all k ≥ 3" | erdosproblems.com/3 | follows from L2 if L2 is valid (own inference); #140 page not updated |

My read-only audit of L2's definitions: `extremalNumber` uses {1,…,N}, nonconstant APs (d > 0), natural-number start a (harmless because S ⊆ [1, N]) — faithful to r_k(N) as defined on erdosproblems.com/142 [HEURISTIC — own reading, not a formal fidelity proof].

### Inferences
- If L2 is valid, then for every k ≥ 4 the best *machine-checked* bound is r_k(N) ≤ C N exp(−c(log log N)^{1+η}), which beats Green–Tao for k = 4 (since (log log N)^{1+η} ≫ log log N) and LSS for k ≥ 5 (since c_k < 1 < 1+η). It still has α_k = 0: (log log N)^{1+η} = (log N)^{o(1)}. [PROVEN as comparison, conditional on L2]
- L2 alone suffices for Erdős #3 and for r_k(N) = o(N/log N) (Σ_m 2^{−m}r_k(2^m) ≤ Σ_m C·exp(−c(log m)^{1+η}) < ∞). The Lean `Reciprocal.lean` file implements exactly this dyadic argument — [Reciprocal.lean](https://github.com/openai/math/blob/main/lean/OAI/Combinatorics/Progressions/Results/Reciprocal.lean). [PROVEN as the argument; validity of the inputs is the open point]
- Why LSS stops at exp(−(log log N)^{c}) and what L1 changes [HEURISTIC]: with a multiplicative density increment there are O(log 1/δ) steps. If each step passes to a sub-progression of length N^{θ(δ)} with θ quasi-polynomially small, one needs log log N ≳ poly(log 1/δ), giving δ ≈ exp(−(log log N)^{c}) (the LSS shape). To reach exp(−(log N)^{c}) one must lose only a factor exp(poly log 1/δ) in *size* per step, not a power of N. That is precisely the problem L1's "polynomial cells" claim to solve (paper §1.3), in the same way that Bourgain's Bohr sets beat sub-progressions for k = 3. (The Bourgain analogy is mine.)
- Green–Tao's own "limit of our methods" remark for N(log N)^{−c} at k = 4 and the OpenAI paper's remark that the LSS saving "does not give the dyadic summability" together mark a recognised barrier at α_k = 0 for human k ≥ 4 methods up to Sept 2026. [CONSENSUS]
- Practical stance for the dossier [HEURISTIC]: report three tiers separately (refereed / human preprint / AI-claimed), never merge them, and do not describe L2 as "quasipolynomial", because it is not.

### Gaps
- Nobody has publicly reported compiling the OAI Lean library or running Comparator on it; I did not either (heavy Mathlib build of untrusted code). Bloom explicitly had not.
- ε_k (and A_k) in L1 are not extracted anywhere; the paper says they are unoptimised. This is the single number that decides whether L1 bears on the ratio question (Q5).
- Whether Green–Tao's c (k = 4) and LSS's c_k are explicit in the bodies: not checked.
- Journal status of LSS 2402.17995/2402.17994 after "Submitted": unknown.
- Gowers 2001 constant read only through secondary renderings.
- No independent human verification, exposition or critique of family 159 found (the blog:10 comment threads discuss other families; comments are now suspended).

---

## Q2 — Lower bounds for r_k(N), k ≥ 4

### Takeaway
All lower bounds for k ≥ 4 are Behrend-type: r_k(N) ≥ N·exp(−a_n(log N)^{1/n} + O(log log N)), n = ⌈log₂ k⌉ (Rankin 1960/61; rediscovered in the Łaba–Lacey form; sharpened by O'Bryant 2011). The only 2024–2026 improvement in the area (Elsholtz–Hunter–Proske–Sauermann) is for k = 3, but because r_4 ≥ r_3 it is now also the best known lower bound for r_4. So the best 4-AP-free sets we know are 3-AP-free.

### Cited Findings
- Rankin, "Sets of integers containing not more than a given number of terms in arithmetical progression", Proc. Roy. Soc. Edinburgh Sect. A 65, 332–344 (P): constructs, for every n ≥ 3, sets in which n terms are in AP only if all are equal; earlier results covered only n = 3 — [Cambridge article page](https://www.cambridge.org/core/journals/proceedings-of-the-royal-society-of-edinburgh-section-a-mathematics/article/xxivsets-of-integers-containing-not-more-than-a-given-number-of-terms-in-arithmetical-progression/7CB49707304932619FC2F3FB4A6BDE81). Year given as 1960/61 by most citers and as 1962 by at least one (see Contradictions). Exact form of Rankin's own bound: [UNVERIFIED — primary not read]; O'Bryant describes it as Rankin generalising Behrend to k-term APs — [O'Bryant abstract](https://arxiv.org/abs/0811.3057).
- Łaba–Lacey ([arXiv math/0108155v1](https://arxiv.org/abs/math/0108155), 22 Aug 2001, 8 pp.): subsets of {1,…,N} of size ≥ N·exp(−C(log N)^{1/(m+1)}) with no AP of length 2^m + 1 (their k renamed m). For length 5 this gives exponent 1/3, for length 9 exponent 1/4, matching n = ⌈log₂ k⌉ at the bottom of each dyadic block. [PROVEN, preprint; journal status UNVERIFIED]
- O'Bryant, "Sets of integers that do not contain long arithmetic progressions", Electron. J. Combin. 18 (2011), no. 1, Paper 59 ([arXiv 0811.3057v3](https://arxiv.org/abs/0811.3057), 21 Jun 2010). With log = log₂ and n = ⌈log₂ k⌉, for N large: r_k(N) > C·N·2^{−n·2^{(n−1)/2}·(log N)^{1/n} + (1/(2n))·log log N}. For k = 3, explicitly r_3(N) > N(√360/(eπ^{3/2}) − ε)(2 log N)^{1/4}·4^{−√(2 log N)}. It combines Elkin's 2008 refinement with Rankin's generalisation in the Green–Wolf framework, inducting through sets without long *polynomial* progressions. The improvement for general k is in the log log term. [PROVEN, peer-reviewed]
- Natural-log coefficients (my arithmetic, numerical_approximation): S_k(N) ≤ a_n(log N)^{1/n} − (ln 2/(2n))·log₂log₂N + O_k(1) with a_n = n·2^{(n−1)/2}·(ln 2)^{1−1/n}: a_2 = 2.3548 (k = 3,4), a_3 = 4.6993 (k = 5…8), a_4 = 8.5946 (k = 9…16), a_5 = 14.917 (k = 17…32), a_6 = 25.008 (33…64), a_7 = 40.903 (65…128). Check: a_2 = 2√(2 ln 2) = 2√(ln 4), Behrend's constant. [PROVEN — arithmetic from O'Bryant's formula]
- Elsholtz–Hunter–Proske–Sauermann, "Improving Behrend's construction" ([arXiv 2406.12290v1](https://arxiv.org/abs/2406.12290), 18 Jun 2024; replaces arXiv 2401.12802 and 2401.16106): Theorem 1.1 gives r_3(N) ≥ N·2^{−(C+o(1))√(log₂ N)} with C = 2√(log₂(24/7)) < 2√2 — [HTML v1](https://arxiv.org/html/2406.12290v1). The abstract calls it the first quasipolynomial improvement on Behrend; it also gives (cp)^n with c > 1/2 for 3-AP-free sets in F_p^n. The page has no discussion of k ≥ 4 (checked by query). [PROVEN, preprint; journal status UNVERIFIED]
- In natural logs: EHPS gives S_3(N) ≤ (2√(ln(24/7)) + o(1))√(ln N) = (2.2200 + o(1))√(ln N), versus 2.3548 for Behrend and O'Bryant (ratio 0.9428). So ln 4 under the square root becomes ln(24/7). [PROVEN — arithmetic]
- Consequence: r_4(N) ≥ r_3(N) ≥ N·exp(−(2.2200 + o(1))√(ln N)), strictly better in the leading constant than O'Bryant's k = 4 bound (2.3548). [PROVEN — monotonicity r_3 ≤ r_4 plus EHPS]
- Green's 2026 survey mentions, for k ≥ 4 lower bounds, only Rankin, describing them as still of Behrend shape — [Green 2026](https://ora.ox.ac.uk/objects/uuid:6a36bf38-fd56-449e-b21a-6fd36bb4e6a4/files/r8p58pg48j) (automated extraction; the exact exponent wording came out garbled). [UNVERIFIED wording]
- 2024–2026: no new lower-bound construction specific to any k ≥ 4 found (searches 2026-11-29 PT; the OpenAI catalogue has none). [UNVERIFIED-negative]
- Exact small values (OEIS b-files fetched 2026-11-29): [A003002](https://oeis.org/A003002) r_3 for N ≤ 211 (r_3(211) = 43); [A003003](https://oeis.org/A003003) r_4 for N ≤ 142 (r_4(142) = 58); [A003004](https://oeis.org/A003004) r_5 for N ≤ 115 (67); [A003005](https://oeis.org/A003005) r_6 for N ≤ 147 (95). [PROVEN as OEIS data; their provenance → 05]

### Inferences
- The lower-bound function is a **step function in k**: within each dyadic block k ∈ (2^{n−1}, 2^n] the leading terms coincide (only C_k differs). At the bottom of each block (k = 2^{n−1} + 1) the exponent drops from 1/(n−1) to 1/n. [PROVEN as a reading of O'Bryant/Łaba–Lacey]
- Best known lower bounds come from sets that avoid a *shorter* progression: r_4's from 3-AP-free sets (EHPS), r_6, r_7, r_8's from the 5-AP-free (n = 3) construction, r_10…r_16's from the 9-AP-free one. No construction is known that exploits being *allowed* to contain (k−1)-APs. [PROVEN for the leading terms; HEURISTIC that "no construction exploits it" (no counterexample found)]
- Leading-term crossovers, ignoring lower-order terms [HEURISTIC, numerical_approximation]: the n = 3 construction beats the EHPS n = 2 one only once ln N > (a_3/2.2200)^6 ≈ 90.0 (N ≳ 10^{39.1}; ≈10^{27.4} against Behrend's constant). n = 4 beats n = 3 only once ln N > (a_4/a_3)^{12} ≈ 1400 (N ≳ 10^{608}). At N = 10^{100} the leading-term savings are 33.7 (n = 2), 28.8 (n = 3) and 33.5 (n = 4), which is non-monotone.

### Gaps
- Rankin's primary paper unread (no open access found); whether Łaba–Lacey knew of Rankin: [UNVERIFIED].
- No search of non-English or older literature for k ≥ 4 constructions (blindspot).
- Higher-degree Behrend analogues for 4-APs (e.g. integer points on cubic level sets, where a line meets the surface in ≤ 3 points so there are no 4 collinear points) were not searched; I do not know whether this has been tried or why it would fail (→ Leads).
- Whether EHPS's method extends to k ≥ 4 within a block (e.g. to get a 4-AP-specific gain): not addressed in the paper.

---

## Q3 — Quantitative inverse theorems for Gowers norms (GTZ, Manners, Leng, LSS) and how they bear on r_k

### Takeaway
The U^{s+1}[N] inverse theorem went from qualitative (Green–Tao–Ziegler 2012) to double-exponential (Manners, preprint) to quasipolynomial (Leng–Sah–Sawhney 2024, preprint, built on Leng's efficient equidistribution). The quasipolynomial inverse theorem is exactly what moved k ≥ 5 from N/(log log N)^{c_k} to N·exp(−(log log N)^{c_k}). The 2026 OpenAI claim argues that the remaining bottleneck is not the inverse theorem but the *localisation/iteration* cost, and uses the LSS theorem as its main external input.

### Cited Findings
- Green–Tao–Ziegler, inverse theorem for U^{s+1}[N], Ann. of Math. (2) 176 (2012), no. 2, 1231–1372, doi:10.4007/annals.2012.176.2.11 — [doi.org](https://doi.org/10.4007/annals.2012.176.2.11). It gives no explicit bounds. Manners notes that his own proof avoids regularity and non-standard analysis, "both of which are new for s ≥ 3 in this setting", implying the GTZ route used them — [Manners abstract](https://arxiv.org/abs/1811.00718). [PROVEN; characterisation CONSENSUS]
- Manners ([arXiv 1811.00718v2](https://arxiv.org/abs/1811.00718), rev. 16 Feb 2024, 128 pp.): new proof over ℤ/Nℤ, N prime, with "reasonable" bounds; the worst parameters are double-exponential. [PROVEN, preprint]
- Leng, "Efficient equidistribution of nilsequences" (arXiv 2312.10772, v5): the key input to LSS, which reduces the nilpotency step rather than repeatedly reducing dimension — described in [LSS inverse abstract](https://arxiv.org/abs/2402.17994) and [OpenAI paper §1.3](https://github.com/openai/math/blob/main/preprints/Quasipolynomial-Bounds-for-Arithmetic-Progressions-September-23-2026/paper.pdf). [PROVEN, preprint]
- Leng–Sah–Sawhney, quasipolynomial bounds for the U^{s+1}[N] inverse theorem ([arXiv 2402.17994v3](https://arxiv.org/abs/2402.17994), 10 Aug 2024, 100 pp.): modelled on GTZ; a companion paper uses it to improve Szemerédi bounds; "Submitted" per [Sawhney's page](https://www.mit.edu/~msawhney/publications.html). [PROVEN, preprint; CONSENSUS]
- Earlier U^3 inputs for k = 4: Green–Tao, inverse theorem for U^3(G), Proc. Edinb. Math. Soc. 51 (2008) 73–153; Green–Tao, quantitative behaviour of polynomial orbits on nilmanifolds, Ann. of Math. 175 (2012) 465–540 — as cited in [OpenAI paper refs [20], [23]](https://github.com/openai/math/blob/main/preprints/Quasipolynomial-Bounds-for-Arithmetic-Progressions-September-23-2026/paper.pdf). [PROVEN, citations]
- The OpenAI paper's diagnosis (paraphrase): the inverse theorem controls the structured correlation, but the cost of localising and iterating it "remains a separate issue", and the LSS saving in log log N does not give dyadic summability — [§1.2](https://github.com/openai/math/blob/main/preprints/Quasipolynomial-Bounds-for-Arithmetic-Progressions-September-23-2026/paper.pdf). [UNVERIFIED as a claim about necessity; plausible]
- Documented error in the k = 4 finite-field line: Green–Tao "New bounds Ia" ([arXiv 1205.1330v1](https://arxiv.org/abs/1205.1330), 7 May 2012) proves that 4-AP-free subsets of F_p^n (p > 4) have size ≪ N(log N)^{−c} with c = 2^{−22} (N = p^n). It states that the earlier Proc. LMS proof ("New bounds I") had a gap, and issues an erratum. [PROVEN] (→ 06)

### Inferences
- The chain "inverse theorem quality → r_k bound" for k ≥ 5 [HEURISTIC]: qualitative GTZ gives no bound; Manners' double-exponential is not obviously better than Gowers for r_k (I found no paper deriving an r_k bound from Manners); a quasipolynomial inverse theorem plus a multiplicative increment gives exp(−(log log N)^{c}). Moving to α_k > 0 needs either increments on "Bohr-like" structured sets that lose only exp(poly log 1/δ) in size (the L1 claim) or an entirely different method (e.g. a Kelley–Meka-style argument for higher order, which nobody has produced for k ≥ 4).
- Inverse theorems give *upper* bounds only; nothing in this theory produces lower-bound constructions. So the ratio question (Q5) at k = 3 vs 4 is not helped by any inverse theorem. [PROVEN as a logical point — see Q5]

### Gaps
- No quantitative statement extracted (exponents, the dimension of the nilsequence, complexity) from LSS 2402.17994 beyond "quasipolynomial".
- Whether Manners' bounds have ever been fed into an r_k bound: not found.
- The U^4 quantitative inverse results in finite fields (Gowers–Milićević, and later quasipolynomial versions) were not checked (→ 06).

---

## Q4 — Growth-scale table: the "exponent of the exponent" for each k, and where log(N/r_k(N)) ≥ (log N)^c is not known

### Takeaway
For k = 3 we know α_3 ∈ [1/6, 1/2] (human preprint; 1/12 refereed). For **every k ≥ 4, no human result shows S_k(N) ≥ (log N)^c for any c > 0**: human α_k is only known to lie in [0, 1/⌈log₂ k⌉]. The only claim of α_k > 0 for k ≥ 4 is the unrefereed, unformalised L1 (ε_k unspecified). The Lean-formalised L2 still has α_k = 0.

### Cited Findings
(All entries are sourced in Q1–Q2; this section assembles them. S_k(N) = log(N/r_k(N)).)

**Table A — best known bounds on the saving S_k(N) (natural logs), 2026-11-29 PT**

| k | S_k ≥ … refereed (human) | S_k ≥ … human preprint | S_k ≥ … Lean L2 (AI; not re-checked) | S_k ≥ … paper L1 (AI; unrefereed) | S_k ≤ … (constructions) |
|---|---|---|---|---|---|
| 3 (context) | c(log N)^{1/12} (Kelley–Meka, FOCS 2023) | c(log N)^{1/9} (Bloom–Sisask, arXiv 2309.02353); c(log N)^{1/6}/log log N (Raghavan, [arXiv 2603.27045v3](https://arxiv.org/abs/2603.27045)) | weaker than known | c_3(log N)^{ε_3} (no k=3 gain claimed) | (2.2200+o(1))√log N (EHPS 2024) |
| 4 | c·log log N (Green–Tao 2017) | — | c(log log N)^{1+η} | c_4(log N)^{ε_4} | (2.2200+o(1))√log N (via r_4 ≥ r_3, EHPS); 2.3548√log N from O'Bryant's k=4 formula |
| 5 | (log log N)^{c} (LSS, MPCPS 2024) | (log log N)^{c_5} (LSS 2402.17995) | c(log log N)^{1+η} | c_5(log N)^{ε_5} | 4.6993(log N)^{1/3} − (ln2/6)log₂log₂N + O(1) |
| 6, 7, 8 | c_k·log log log N (Gowers 2001) | (log log N)^{c_k} (LSS) | c(log log N)^{1+η} | c_k(log N)^{ε_k} | same leading term as k = 5 |
| 9 … 16 | c_k·log log log N | (log log N)^{c_k} | c(log log N)^{1+η} | c_k(log N)^{ε_k} | 8.5946(log N)^{1/4} + … |
| 17 … 32 | c_k·log log log N | (log log N)^{c_k} | ″ | ″ | 14.917(log N)^{1/5} + … |
| general, n = ⌈log₂k⌉ | c_k·log log log N, c_k = 2^{−2^{k+9}} (Gowers 2001) | (log log N)^{c_k}, k ≥ 5 | c(log log N)^{1+η_k} | c_k(log N)^{ε_k} | a_n(log N)^{1/n} − (ln2/(2n))log₂log₂N + O_k(1), a_n = n2^{(n−1)/2}(ln 2)^{1−1/n} |

Notes: Kelley–Meka FOCS 2023 doi:10.1109/FOCS57990.2023.00059. Bloom–Sisask's simplified exposition is Essential Number Theory 2 (2023) 15–44, doi:10.2140/ent.2023.2.15; I did not check which exponent that version states. Their 1/9 improvement (arXiv 2309.02353) is cited only as arXiv in the OpenAI bibliography (publication status UNVERIFIED) → 02.

**Table B — the exponent α_k (task scale log log(N/r_k)/log log N)**

| k | lower, refereed | lower, human preprint | lower, AI claim L1 | upper (constructions) | S_k ≥ (log N)^c known? |
|---|---|---|---|---|---|
| 3 | 1/12 | 1/6 | — | 1/2 | **yes** (since 2023) |
| 4 | 0 | 0 | ε_4 > 0 (unspecified) | 1/2 | **no** (human); claimed only by L1 |
| 5–8 | 0 | 0 | ε_k | 1/3 | **no** |
| 9–16 | 0 | 0 | ε_k | 1/4 | **no** |
| general | 0 | 0 | ε_k | 1/⌈log₂k⌉ | **no** |

L2 (Lean) gives α_k = 0 for all k: (log log N)^{1+η} = (log N)^{o(1)}.

**Table C — finer scale β_k = log S_k / log log log N (needed because α_k = 0 for humans)**

| k | refereed | human preprint | L2 Lean claim | L1 paper claim |
|---|---|---|---|---|
| 4 | ≥ 1 (Green–Tao) | — | ≥ 1+η | ∞ |
| 5 | ≥ c ∈ (0,1) (LSS, MPCPS) | ≥ c_5 | ≥ 1+η | ∞ |
| ≥ 6 | 0 on this scale: Gowers only gives S_k ≥ c_k log log log N | ≥ c_k ∈ (0,1) (LSS) | ≥ 1+η | ∞ |

**Table D — illustrative magnitudes (leading terms only; upper-side shapes with placeholder constants = 1; numerical_approximation, not bounds)**

| log₁₀N | ln N | allowed S: k=3,4 (2.22√lnN) | k=5..8 (4.70 lnN^{1/3}) | k=9..16 (8.59 lnN^{1/4}) | (lnN)^{1/6}/lnlnN | lnlnN | (lnlnN)^{1/2} | (lnlnN)^{1.1} |
|---|---|---|---|---|---|---|---|---|
| 10 | 23.0 | 10.65 | 13.37 | 18.83 | 0.54 | 3.14 | 1.77 | 3.52 |
| 100 | 230 | 33.7 | 28.8 | 33.5 | 0.46 | 5.44 | 2.33 | 6.44 |
| 1000 | 2303 | 106.5 | 62.1 | 59.5 | 0.47 | 7.74 | 2.78 | 9.50 |
| 10^4 | 2.3e4 | 337 | 134 | 106 | 0.53 | 10.0 | 3.17 | 12.7 |
| 10^6 | 2.3e6 | 3369 | 621 | 335 | 0.78 | 14.6 | 3.83 | 19.2 |
| 10^9 | 2.3e9 | 1.07e5 | 6205 | 1883 | 1.69 | 21.6 | 4.64 | 29.3 |

### Inferences
- "Where we do not even know S_k(N) ≥ (log N)^c": **every k ≥ 4, in the human literature, as of 2026-11-29** [CONSENSUS — Bloom's blog and the OpenAI paper both frame k ≥ 4 human bounds as far weaker; the tables follow from the cited bounds]. If L1 holds, this becomes "known for all k, with ε_k unknown".
- Refereed-only bookkeeping matters: for k ≥ 6 the refereed record is still Gowers 2001, because LSS 2402.17995 is unpublished. [PROVEN from the publication record]
- The gap between known upper and lower bounds is a full "exponent of the exponent" for k ≥ 4: S_k is known to lie between ≈ log log N (or (log log N)^{c}) and (log N)^{1/n}. Even the *scale* of the truth (e.g. α_4 = 1/2? 1/3? 0⁺?) is unknown. [PROVEN as a reading of Tables A–C]
- Table D shows that at any physically meaningful N the human upper-bound savings are tiny (single digits) while the constructions allow savings in the tens to thousands. Numerically, current theorems say almost nothing about r_k(N) for k ≥ 4 at computable N. [HEURISTIC]

### Gaps
- ε_k and the constants in L1/L2 are unknown; so are c (Green–Tao) and c_k (LSS) in explicit form.
- No accepted conjecture for α_k. Whether α_k = 1/⌈log₂ k⌉ (Rankin sharp in the exponent) is believed by experts: not found (→ 08b).

---

## Q5 — Erdős's question: does r_k(N)/r_{k+1}(N) → 0 for some k ≥ 3?

### Takeaway
The question is **open for every k**, including r_3 = o(r_4). I found no paper that addresses it beyond Erdős's 1980 remark as recorded on erdosproblems.com/142. It has never been formalised in formal-conjectures. More strongly, it **cannot** be settled for k, k+1 in the same dyadic block (in particular k = 3) by comparing existing bounds: the best lower bound for r_4 *is* a bound for r_3. The first cases accessible in principle are k = 2^n. For example, r_4 = o(r_5) would follow from any bound with S_4 ≥ (log N)^θ, θ > 1/3, which is more than double the k = 3 record exponent. r_64 = o(r_65) would follow from S_64 ≥ (log N)^θ with θ > 1/7, which is *below* the k = 3 record (1/6).

### Cited Findings
- Statement: in [Er80] Erdős remarked that "we do not even know whether r_k(n)/r_{k+1}(n) → 0 for any k ≥ 3"; the site adds that in [Er80] and [Va99] he more reasonably asked for the order of magnitude — [erdosproblems.com/142](https://www.erdosproblems.com/142) (edited 27 Nov 2026; LaTeX at /latex/142). [PROVEN as text]
- Status: the community database lists #142 as "open" (last update 2025-08-31) — [teorth/erdosproblems](https://github.com/teorth/erdosproblems/blob/main/data/problems.yaml). The only forum comment on #142 (user "jleng01", 9 Aug 2026; plausibly a named researcher, identity UNVERIFIED; inferred name redacted 2026-11-30) asks whether one should expect an asymptotic at all rather than only along a subsequence of N; new comments are currently suspended — [forum/discuss/142](https://www.erdosproblems.com/forum/discuss/142). [PROVEN as recorded]
- Formalisation: no version of `FormalConjectures/ErdosProblems/142.lean` contains a ratio statement (all 10 commits, cd70885ba3 of 2025-08-27 through c55b4a316a of 2026-11-23, checked for `k + 1`, `k+1`, `succ`, `Tendsto`, "ratio"). The file holds an asymptotic formula (`~`), the variant r_k = o(N/log N) for k > 1, an order-of-magnitude (Θ) variant, and the k = 3 asymptotic — [142.lean @ main](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/142.lean). A Prove2Me "mission" page restates the ratio question in prose but shows only the o(N/log N) Lean variant — [Prove2Me](https://prove2.me/missions/Erd%C5%91s_Problem_142:_Asymptotics_for_Sets_Free_of_k-Term_Arithmetic_Progressions) (W). [PROVEN as repository state]
- Literature search: no paper found on r_k/r_{k+1}, liminf r_{k+1}/r_k > 1, or "r_3(N) = o(r_4(N))" (WebSearch and Firecrawl, 2026-11-29 PT; MathSciNet/zbMATH not accessible). [UNVERIFIED-negative]
- Adjacent results that are written (hereditary/counting variants, not the ratio itself):
  - Pohoata–Roche-Newton ([arXiv 1905.08457v2](https://arxiv.org/abs/1905.08457), 16 Sep 2020): there are 4-AP-free sets in F_q^n all of whose subsets of size ≥ |A|^{1−c} contain a 3-AP; over ℤ, for every ε > 0 and large N, there is a 4-AP-free set A of N integers in which every subset of size ≫ N/(log N)^{1−ε} contains a 3-AP. [PROVEN, preprint]
  - Fox–Pohoata ([arXiv 1908.09905v2](https://arxiv.org/abs/1908.09905), 7 Aug 2020): for k > s ≥ 3 the maximum number f_{s,k}(n) of s-APs in an n-element k-AP-free set of integers satisfies log f_{s,k}(n)/log n → 2 (answering an old Erdős question), with growth tied to Szemerédi bounds. [PROVEN, preprint]
- Small-N data (OEIS b-files; my computation; numerical, exact as far as OEIS is exact): r_3/r_4 = 0.625, 0.750, 0.667, 0.682, 0.615, 0.633, 0.595, 0.614, 0.588, 0.569 at N = 10, 20, 30, 40, 50, 60, 80, 100, 120, 142. r_4/r_5 ranges 0.69–0.86 for 20 ≤ N ≤ 115 (0.746 at N = 115). r_5/r_6 ranges 0.87–0.95 for 10 ≤ N ≤ 115, with r_5(N) = r_6(N) at N = 43, 44, 69, 92, 93, 94 — [A003002](https://oeis.org/A003002), [A003003](https://oeis.org/A003003), [A003004](https://oeis.org/A003004), [A003005](https://oeis.org/A003005).

### Inferences
1. **Trivial facts.** r_k(N) ≤ r_{k+1}(N), so the ratio is ≤ 1. Lower bounds transfer upward in k and upper bounds downward. [PROVEN]
2. **Bound-comparison obstruction (r_3 vs r_4).** Any known upper bound U_3 satisfies U_3(N) ≥ r_3(N) ≥ L(N), where L is the EHPS bound, and L is also the best known lower bound for r_4. So U_3/L_4 ≥ 1 for every currently available pair: proving r_3 = o(r_4), even along a subsequence, *requires a new construction of 4-AP-free sets larger than every 3-AP-free set* (or a direct structural argument). No inverse-theorem improvement alone can do it. [PROVEN — elementary logic]
3. **Same obstruction inside each block.** For k, k+1 ∈ (2^{n−1}, 2^n] (e.g. 5/6, 6/7, 7/8, 9/10, …) the best lower bounds for r_k and r_{k+1} share leading terms. So bound comparison would need upper bounds sharp to within o(1) in the *constant* of the exponent, as well as constructions for r_{k+1} that beat those for r_k. [PROVEN — reading of O'Bryant]
4. **Sufficient criterion at block boundaries (k = 2^n).** If r_{2^n}(N) ≤ N·exp(−c(log N)^θ) with θ > 1/(n+1) (or θ = 1/(n+1) and c > a_{n+1}), then r_{2^n}/r_{2^n+1} → 0, by O'Bryant's lower bound for r_{2^n+1}. Required θ: k = 4: > 1/3 (a_3 = 4.699); k = 8: > 1/4 (a_4 = 8.595); k = 16: > 1/5; k = 32: > 1/6 (a_6 = 25.01); k = 64: > 1/7 (a_7 = 40.90). [PROVEN — deduction; my arithmetic]
5. **Cost of the k = 4 route.** By monotonicity, a proof of r_4 = o(r_5) by this route would also give r_3 ≤ N·exp(−c(log N)^{θ}) with θ > 1/3, double Raghavan's 1/6. [PROVEN — deduction]
6. **The k = 2^n trade-off.** The target exponent 1/(n+1) shrinks as k grows, while upper bounds get harder for longer progressions. A Kelley–Meka/Raghavan-quality bound (θ ≈ 1/6) for 64-term APs would settle Erdős's question at k = 64. This is a dilemma between choosing short k (big exponent needed) and long k (harder pattern). [PROVEN deduction; feasibility SPECULATION]
7. **Effect of the 2026 AI claims.** L2 gives α = 0 and is useless here. L1 would settle k = 2^n only if ε_{2^n} > 1/(n+1). Since ε_k is unspecified and presumably tiny (deep iterated arguments), I expect it to fall far short [SPECULATION]. Nothing in the OpenAI release addresses the ratio question.
8. **Conditional statement.** If Rankin/O'Bryant were sharp in the exponent (α_k = 1/⌈log₂ k⌉ for all k), then r_{2^n}/r_{2^n+1} → 0 for every n ≥ 2. This would say nothing about pairs inside a block. [PROVEN implication; hypothesis SPECULATION — I found no source stating it as a conjecture]
9. **What elementary transfers give (own derivations, unreviewed; please re-check)** [PROVEN-elementary, own]:
   - (a) *Appending a top element:* if A ⊆ [N−1] is k-AP-free then A ∪ {N} is (k+1)-AP-free, because a (k+1)-AP through N ends at N and its first k terms would be a k-AP in A. Hence r_{k+1}(N) ≥ r_k(N−1) + 1, and r_{k+1}(N) > r_k(N) at every N with r_k(N) = r_k(N−1), i.e. for all N outside a set of counting function r_k(M) = o(M).
   - (b) *Digit products:* if A ⊆ [N] is k-AP-free, then A + 2N·{0,…,k−1} is (k+1)-AP-free (a (k+1)-AP forces constant low digits, then k+1 distinct high digits from a k-set), so r_{k+1}(2kN) ≥ k·r_k(N). More generally r_{k+1}(2NM) ≥ r_k(N)·r_{k+1}(M). Because subadditivity only gives r_k(2kN) ≤ 2k·r_k(N), this yields r_{k+1} ≳ r_k/2, which is weaker than trivial.
   - (c) *Super-geometric padding:* adding m points x_1 < … < x_m beyond N with x_{i+1} > 2x_i keeps a k-AP-free A (k+1)-AP-free, so r_{k+1}(2^m N) ≥ r_k(N) + m.
   - None of (a)–(c) gives liminf r_{k+1}/r_k > 1. So even the weak form "r_k/r_{k+1} ≤ 1 − c" appears unproven [HEURISTIC; no literature found].
10. **Additive gap heuristic (own sketch, NOT checked rigorously).** Adding a random sparse 3-AP-free set T just above N to a maximal 3-AP-free A, and deleting the few T-pairs that complete a 4-AP with two elements of A, appears to give r_4(N') − r_3(N') → ∞ along a dense set of N'. The gain is about (density)^{−2}, which is negligible against r_3 ≈ density·N, so multiplicative ratios are untouched. [HEURISTIC/SPECULATION]
11. **Hereditary variant (where a "ratio → 0" phenomenon is known).** Pohoata–Roche-Newton show there exist 4-AP-free sets whose largest 3-AP-free subset is ≲ |A|/(log|A|)^{1−ε}. So the "subset" analogue of r_3/r_4 → 0 holds for suitable ambient sets, which are not intervals. This does not transfer to [N], because a maximal 4-AP-free subset of [N] could still contain a 3-AP-free subset of size comparable to r_3(N) ≤ r_4(N). [HEURISTIC interpretation of a PROVEN preprint]
12. Small-N data are non-probative, and the asymptotic regime starts beyond 10^{39} even for leading terms (Q2). [HEURISTIC]

### Gaps
- No literature at all on the ratio beyond Erdős's remark (searches limited to the web; no MathSciNet/zbMATH).
- Not known to me: whether liminf r_{k+1}(N)/r_k(N) > 1 for any k; whether r_{k+1}(N) − r_k(N) → ∞ (my sketch suggests yes, unverified); whether the ratio question has been posed or solved in F_p^n analogues (e.g. r_3(F_5^n) vs r_4(F_5^n), where the polynomial method makes r_3 exponentially small; a 4-AP-free construction of growth rate above the slice-rank bound for 3-APs would settle the analogue) → 06.
- ε_k in L1 not extracted.
- The ratio statement is unformalised. It would be easy to state with `Set.IsAPOfLengthFree.maxCard`, e.g. ∃ k ≥ 3, r_k/r_{k+1} → 0, but nobody has done so (→ 10).

---

## Gaps, holes and blindspots

- **gap** — No public build or Comparator run of the OAI Lean library (I did not run it; Bloom had not; the repo has no CI build workflow, only `lock-prs.yml`). The "formal proof" status of Erdős #3, and hence the machine-checked k ≥ 4 bound L2, rests on unreported checks.
- **hole** — ErdosReciprocal.json sets `enable_nanoda: false`, so the second independent kernel check is off for this challenge. The dossier standard asks for nanoda.
- **hole** — The QuantitativeDensityTheorem (L2) is not part of any Comparator challenge. Its definitions (`extremalNumber`, `APFree`) were audited only by my read-only reading, with no independent statement-fidelity check.
- **gap** — ε_k, A_k, c_k in the OpenAI paper are unspecified ("not optimized"); whether they are even effective is unknown.
- **gap** — The 198-page OpenAI paper was read only in §1 (introduction, prior bounds, strategy) plus the contents and reference list. Correctness is entirely unassessed by me.
- **blindspot** — The model's "reasoning trace" for family 159 (`reasoning_traces/quasipolynomial-arithmetic-progressions.pdf`) was not read; it might expose the key step or the exponent.
- **gap** — Publication status of LSS 2402.17995 and 2402.17994 (listed "Submitted"), EHPS 2406.12290, Raghavan 2603.27045, Łaba–Lacey and Bloom–Sisask 2309.02353 not established.
- **gap** — The Gowers 2001 constant 2^{−2^{k+9}} and the Rankin 1960/61 original were not read in primary form.
- **gap** — Explicitness of Green–Tao's c (k = 4) and LSS's c_k not checked.
- **gap** — No literature found on r_k/r_{k+1}, on liminf r_{k+1}/r_k > 1, or on r_{k+1} − r_k → ∞. These are open micro-questions to me.
- **gap** — The ratio question is not formalised anywhere (formal-conjectures checked across all commits).
- **blindspot** — Non-English, older, or offline literature (e.g. Soviet-era constructions, conference proceedings); MathSciNet/zbMATH not searched.
- **blindspot** — Constructions for 4-APs exploiting allowed 3-APs (cubic-surface Behrend analogues, iterated or mixed constructions): not searched.
- **blindspot** — F_p^n analogue of the ratio question (r_3(F_5^n) vs r_4(F_5^n)) may be within reach because of the polynomial method; not investigated (→ 06).
- **concern** — AI-manuscript error base rate is nonzero in this very release (3 withdrawals plus 14 revisions on 7 Oct 2026). Family 159 is unchanged since release, which means either no error has been found or nobody has looked closely.
- **concern** — The forum channels where verification would be discussed (#3, #142, blog:10) show "The ability to post new comments has been suspended" (observed 2026-11-29; reason not stated).
- **gap** — OEIS values for larger N may rest on computer searches not audited here (→ 05).
- **issue** — formal-conjectures' `erdos_142.variants.lower` (r_k = o(N/log N), ∀ k > 1) is tagged "research open". But k = 2 is trivial, k = 3 is known (Bloom–Sisask 2020, N/(log N)^{1+c}), and k ≥ 4 would follow from L2 if valid. The label lags the (claimed) state of knowledge.
- **dilemma** — How to report "state of the art": refereed-only (k ≥ 6 is still Gowers 2001), human-preprint (LSS), or AI-claimed (L1/L2)? These notes keep all three tiers separate.
- **dilemma** — Which k to attack for the ratio question: k = 4 needs exponent > 1/3; k = 64 needs only > 1/7, but for a much harder pattern.
- **problem** — Paywalled primaries (Rankin; Gowers GAFA) limit verification.

## Contradictions / disputed points

- **conflict (strength of the 2026 result):** paper L1 claims (log N)^{ε_k}; the Lean L2 proves at most (log log N)^{1+η}; the Comparator L3 certifies only the reciprocal statement; the family title says "quasipolynomial Szemerédi bounds"; the database says "open (Lean)". Sources agree on the facts but are easy to conflate. Never cite L1 as formalised.
- **conflict (#3 vs #140 pages):** /3 says r_k ≪_C N/(log N)^C is "now known for all k ≥ 3" (inferentially via L2). /140 (edited 20 Dec 2025) still says only k = 3 is proved and the all-k version is "conjectured", and the database's "proved (Lean)" for #140 refers to the k = 3 statement — [erdosproblems.com/140](https://www.erdosproblems.com/140).
- **conflict (Rankin date):** 1960/61 (most citers, e.g. a 2013 arXiv reference) vs 1962 (a Glasgow Math. J. reference), according to a web-search summary of citing works (W). The publisher's [article page](https://www.cambridge.org/core/journals/proceedings-of-the-royal-society-of-edinburgh-section-a-mathematics/article/xxivsets-of-integers-containing-not-more-than-a-given-number-of-terms-in-arithmetical-progression/7CB49707304932619FC2F3FB4A6BDE81) also lists another Rankin paper in the same volume. Unresolved.
- **conflict (Green 2026 survey extraction):** my automated extraction listed "Gowers (1998): N(log log log N)^{−c}", contradicting Green–Tao's own abstract ("In 1998 Gowers proved r_4(N) ≪ N(log log N)^{−c}"). It also rendered Rankin's bounds as "N e^{−(log N)^{1−c_k}}", inconsistent with exponent 1/n. These are probably extraction artefacts; unresolved without reading the PDF by eye.
- **resolved (apparent sign error):** the rendered erdosproblems /3 page showed the LSS bound as "N exp((log log N)^{c_k})" and Gowers' as "N(log log N)^{c_k}". The LaTeX source shows N/exp((log log N)^{c_k}) and N/(log log N)^{c_k} — fraction bars were lost in rendering — [/latex/3](https://www.erdosproblems.com/latex/3).
- **resolved (Prove2Me / search summary):** a search summary implied the ratio statement is "based on the formal-conjectures entry". No version of 142.lean ever contained it.
- **conflict (count of Erdős problems in the OpenAI release):** Bloom lists 25 relevant problems (21 formalised) — [blog:10](https://www.erdosproblems.com/forum/thread/blog:10); a news piece headlines 23 — [officechai](https://officechai.com/ai/openai-has-also-included-proofs-for-23-erdos-problems-in-its-latest-math-proof-drop/) (W). Manuscript counts also drift: 372 claims (Bloom, 8 Oct), 719 (history.md, 7 Oct), 722 (secondary blog), 730 (README, now).
- **issue (terminology):** "quasipolynomial" means δ ↦ exp(−log(1/δ)^{O(1)}) correlation in LSS's inverse theorem, but N(δ) ≤ exp((log 1/δ)^{A}) thresholds in OpenAI/Bloom. Same word, different objects.
- **issue (k-range of LSS):** the LSS abstract covers k ≥ 5; Green's survey table splits "k = 5" (MPCPS paper) and "k ≥ 6" (general preprint). This is consistent, but the split matters for "refereed" bookkeeping.
- **issue (registry metadata):** Crossref's title for Szemerédi 1975 (doi:10.4064/aa-27-1-199-245) reads "On sets of integers containing k elements in arithmetic progression", dropping the "no" of the standard title — [doi.org](https://doi.org/10.4064/aa-27-1-199-245) (observed 2026-11-29). [CONSENSUS that the true title contains "no"]

## Weird, opposite and distorted angles in this scope

- **The best 4-AP-free sets are 3-AP-free.** Since June 2024 (EHPS), the record lower bound for r_4 is a 3-AP-free set. Lower-bound theory never uses the permission to contain shorter APs: the lower-bound function is flat on k ∈ (2^{n−1}, 2^n].
- **Inverted hierarchy at real scales.** Leading-term crossovers sit at N ≈ 10^{39} (n = 2 → 3) and 10^{608} (n = 3 → 4). At N = 10^{100} the leading-term savings are 33.7 (3-AP-free), 28.8 (5-AP-free) and 33.5 (9-AP-free); a smaller saving means a larger set. So for k = 9…16 the best construction there is still the 5-AP-free one, and the asymptotically correct 9-AP-free construction only barely beats the 3-AP-free one. Heuristic only: lower-order terms shift these points.
- **Machine-verified but humanly open.** Erdős #3, the $5000 problem that is essentially "r_k(N) = o(N/log N) with summability", is recorded as "open (Lean)": the kernel (claimed) accepts a proof no human has read. The weaker formalised bound is the *actual* new k ≥ 4 record if valid, and it is not the "quasipolynomial" bound in the headline.
- **Erdős's prophecy realised backwards.** Erdős thought #3 the "only way to approach" primes in AP (per /3). If L3 is valid, Lean now contains a route to Green–Tao's theorem (primes contain k-APs) as a one-line corollary of #3 plus divergence of Σ1/p. Whether Mathlib already has the divergence of prime reciprocals is [UNVERIFIED]. The OpenAI paper itself claims to recover Green–Tao's relative-density theorem.
- **Prize inversion.** The $5000 #3 has a (claimed) formal proof by an AI; the $10000 #142 is untouched; its natural sub-question (the ratio) is not even formalised. Meanwhile [Er97c] priced #142 at only $1000.
- **The ratio question gets easier as k grows.** At k = 2^n the needed exponent 1/(n+1) → 0, and for k = 64 it is below the current k = 3 record. The "easiest" Erdős ratio case may be a very long progression.
- **Opposite transfers.** Upper bounds flow down in k and lower bounds flow up, so a breakthrough for 64-APs would instantly improve every k < 64, while a k = 4 ratio result would require a k = 3 breakthrough as a by-product.
- **Hereditary ratio is easy, interval ratio is open.** "4-AP-free sets whose largest 3-AP-free subset is tiny" exist (Pohoata–Roche-Newton). The same "ratio → 0" in intervals is open. Ambient structure (intervals vs arbitrary sets) is the whole difficulty.
- **Many shorter APs inside k-AP-free sets.** Fox–Pohoata: k-AP-free sets can contain n^{2−o(1)} s-APs for every s < k, so k-AP-freeness says almost nothing about (k−1)-AP content.
- **Small-N "opposite trend".** At N ≤ 142 the ratios r_k/r_{k+1} *increase* with k (≈0.57 for k = 3; ≈0.75 for k = 4; ≈0.87–0.95 for k = 5), with exact equalities r_5 = r_6 at N = 92, 93, 94. Any asymptotic r_k = o(r_{k+1}) is invisible at computable sizes.
- **Machine-reading distortions.** The rendered page made LSS's bound look like a *growth* factor exp(+(log log N)^{c}); pdftotext dropped ε, ≤, ≥ from the OpenAI paper (Theorem 1.1 came out as "rk(N) CkN exp -ck(log N)k"); Crossref drops "no" from Szemerédi's 1975 title. AI readers (including the parallel models) can ingest inverted statements.
- **Formal-statement drift.** The original 2025 formal-conjectures #142 file encoded "asymptotic formula" as Θ (order of magnitude), and its o(N/log N) variant was *false as stated* for k = 0, 1 (r_0 = r_1 = N) until it was fixed on 2025-11-11 (bf0ea56fab). It switched to ~ only on 2026-09-12 (7f64240c3d) — [original version](https://github.com/google-deepmind/formal-conjectures/blob/cd70885ba3/FormalConjectures/ErdosProblems/142.lean). (→ 10)
- **"Limit of our methods" vs AI leapfrog.** Green–Tao (2017) declared N(log N)^{−c} the limit of their methods for k = 4. The 2026 AI claim leapfrogs to (log N)^{ε} for all k at once, without any intermediate human step, which is unusual for this field. That is not evidence of error, but it is a reason to demand independent checking.
- **Is "→ 0" even the right shape?** The question of the forum user jleng01 (asymptotics only along subsequences?) applies equally to the ratio (inferred name redacted 2026-11-30). r_k/r_{k+1} could oscillate, tending to 0 on one subsequence and not on another. The OEIS ratios are visibly non-monotone in N.

## Leads not followed (and why)

- Read and check the 198-page OpenAI paper, or extract ε_k — out of time and scope; it would take expert-weeks. This is the most valuable next step for Q5 (decides whether ε_{2^n} > 1/(n+1) is even conceivable).
- Build the OAI Lean library and run Comparator (with nanoda) on ErdosReciprocal and a new challenge for QuantitativeDensityTheorem — needs a full Mathlib cache plus comparator, landrun and lean4export. It means executing untrusted code from a large repo and is resource-heavy; it should be done sandboxed, by an agent assigned to formal verification (→ 10).
- The OpenAI reasoning trace for family 159 — not read (time).
- formal-conjectures PR #6898 (linking the OAI proof as erdos_3) — not read (→ 10).
- Green's "100 open problems" list (expert framing of r_4 and lower bounds) — not fetched (time).
- Gowers–Milićević and later quantitative U^4 inverse theorems in F_p^n; Green–Tao "New bounds I/Ia" details; finite-field ratio analogue r_3(F_5^n) vs r_4(F_5^n) → 06.
- Quasipolynomial corners theorem (Jaber–Liu–Lovett–Ostuni–Sawhney, arXiv 2504.07006, listed on Sawhney's page) — a 2D analogue → 06.
- Deng–Tidor–Zhao (arXiv 2307.06914, 4-AP density of Fourier-uniform sets, ρ_4(α) < α^{4.4}) — counting/structure → 09.
- Fox–Hunter 2026 and OpenAI family 160 (van der Waerden lower bounds); L1's claimed W_r(k) ≤ exp(A_k(2 + log r)^{A_k}) → 06/07.
- Cubic-surface or other higher-degree Behrend analogues for 4-APs — not searched. It is a natural "exploit the allowed 3-APs" idea and should be checked against the literature before anyone spends effort.
- Rigorous version of the additive-gap sketch (r_{k+1} − r_k → ∞) — not attempted beyond a sketch. It is cheap to try and the kind of statement a parallel model could formalise.
- MathSciNet/zbMATH citation searches for "r_k(N)/r_{k+1}(N)" and for papers citing [Er80] p. 92 — no access.
- Whether Mathlib contains the divergence of Σ_p 1/p (to make the "Green–Tao as Lean corollary" remark precise) — not checked.
- Raghavan's 1/6 (2026) and Bloom–Sisask's 1/9 details, and k = 3 constructions (Elkin, EHPS internals) → 02/03.
