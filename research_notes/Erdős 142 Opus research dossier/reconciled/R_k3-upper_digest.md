AI-assisted working document, not peer-reviewed.
Prepared for the user by claude-opus-5-5 (workflow 2, cluster reconciler k3-upper), 2026-11-30 PT.

# R · k3-upper digest: upper bounds for r_3(N), the 2024–2026 frontier scan, versions and venues

## 0. Scope, inputs, method

**Scope.** Upper bounds for r_3(N); the 2024–2026 frontier scan (which also covers lower-bound constants, k ≥ 4, counting, exact values and cap sets); the versions and venues of the upper-bound papers.

**Read in full:** `02_k3_upper_bounds.md`, `21_frontier_scan_2026.md`, `V_k3-upper.md` (25 claims: 21 confirmed, 3 corrected, 0 refuted, 1 unverified), `V_extra-frontier-scan-2026.md` (54 claims: 46 / 5 / 2 / 1), and `00_user_playbook_standards.md` §0 and §(a). **Read by keyword:** `90_completeness_critique.md` and `91_subproblems_attack_plans.md`. **Leads only (other models' files, read-only):** the GLM `FINDINGS.tsv` and `BOUND_ZOO.csv`, used just to fill `glm_finding_ids`. All paths here are relative to `research_notes/Erdős 142 Opus research dossier/`.

**Outputs** (in `reconciled/`): `UP_claims.csv` 182 rows, `UP_gaps.csv` 104, `UP_conflicts.csv` 50, `UP_nulls.csv` 33, and this digest. Every row of both ledgers appears in `UP_claims.csv` (checked mechanically). Corrected rows carry the corrected statement; refuted rows keep the original text.

**Spot checks, 30 Nov 2026 03:26–03:30 PST (11:26–11:30 UTC):**

| # | Claim | Primary source read today | Outcome |
|---|---|---|---|
| 1 | Raghavan versions, theorem, abstract, venue | arXiv API; abs page; HTML v1 and v3 | Confirmed: v1 Thm 1.4 is on Z/NZ with N odd and has (log log N)^{−1}; v3 Thm 1.4 is on {1,…,N}, no parity, (log log N)^{−1/6}; every abstract has −1; no v4, no journal-ref. Also confirmed: the multiplicative typo is still in v3; the internal c = 1/(2^13·100); the proof embeds into Z/(2N+1)Z. |
| 2 | Bloom–Sisask exposition by version | abs pages v1, v2, v3; msp.org; arXiv API | v1 says 1/11, v2 says **1/11**, v3 says 1/12. The published ENT abstract says 1/12 (received 20 Feb, revised 21 Nov, accepted 26 Nov, published 31 Dec 2023). This corrects 02 and V_k3-upper V11 on v2. |
| 3 | Bloom–Sisask 1/9 venue | arXiv API; Crossref title search | One version (5 Sep 2023), no journal-ref; Crossref returns only the ENT and FOCS records. Preprint. |
| 4 | Kelley–Meka venue | Crossref; arXiv API | FOCS 2023, pp. 933–973, DOI 10.1109/focs57990.2023.00059, issued 6 Nov 2023. The v6 abstract says only "some constant β > 0". |
| 5 | Kıral record and claim | Zenodo API; PDF read via Tavily extract | Header and Theorem 1.2 as described. Created 28 Nov 2026 21:31 PST (29 Nov 05:31 UTC). The AI note says Claude Code wrote the argument and the compiler verified nothing. Counters: 6 downloads, 11 views. |
| 6 | V21's claim that "Wikipedia's −1/6 is wrong" | Wikipedia raw wikitext | **Refuted.** Wikipedia cites the 2026-05-15 (v3) version with −1/6, which matches v3 Thm 1.4. |

Numbers in §1.6 were recomputed with mpmath (30 digits).

**Deviations from 00 §(a).**
- (a) claim_tag `documentary` is an addition (as the task specifies).
- (b) For paper proofs posted outside arXiv (Zenodo, GitHub), the qualifier names the venue, e.g. "preprint (Zenodo 24643030; AI-generated)", since 00's qualifier list has only arXiv versions.
- (c) Mapping to GLM labels: refereed and confirmed → verified; arXiv-only → paper-only; dossier derivations → derived; conjectures and heuristics → conjecture or speculation; third-party kernel checks → proof-checked; solver results → computer-assisted. Documentary claims are verified, reported or unverified by check status; refuted rows keep the label of the original claim.
- (d) Dossier-internal heuristics use TYPE `HYP` in their dedup keys.
- (e) Dates are PT, with UTC in parentheses where the calendar day differs.

---

## 1. Canonical corrected picture

### 1.1 The k = 3 upper record by evidential layer (30 Nov 2026)

| Layer | Bound | Source | Tag |
|---|---|---|---|
| Refereed | N exp(−c(log N)^{1/12}) | Kelley–Meka, FOCS 2023; Bloom–Sisask exposition, ENT 2(1) (2023) 15–44 | paper proof, peer-reviewed |
| arXiv-only, with expert uptake | N exp(−c(log N)^{1/9}) | Bloom–Sisask, arXiv:2309.02353 (v1 only) | paper proof, preprint |
| Unrefereed, cited as the record by three 2026 preprints | N exp(−c(log N)^{1/6}(log log N)^{−1/6}) | Raghavan, arXiv:2603.27045 **v3 Theorem 1.4** (the abstract states the weaker (log log N)^{−1}) | paper proof, preprint (arXiv v3) |
| AI-generated, unverified | C N exp(−c(log N)^{1/6}) | Kıral, Zenodo 10.5281/zenodo.24643030 (28 Nov 2026 PT) | paper proof, Zenodo, unverified |
| Announced, never written | exponent 5/41 | Bloom–Sisask (2309.02353; 2302.07211v3) | documentary; moot below 1/6 |

The window: refereed 1/12 ≤ liminf λ ≤ limsup λ ≤ 1/2, where λ = log log(N/r_3)/log log N; the lower end is 1/9 with the preprint and 1/6 with Raghavan. θ_3 need not exist (UP-C-113). No claim of a Behrend-shape upper bound N exp(−c√log N) exists, and no claim that Behrend is sharp (UP-C-088). **No method-limit theorem is known for 3-APs** (UP-G-004).

### 1.2 The ladder (every rung confirmed by V_k3-upper unless marked)

| Rung | Bound for r_3(N) | Venue / identifier | Notes |
|---|---|---|---|
| Roth 1953 | N/log log N | JLMS 28, 104–109 | Gowers 1998 misprints the pages as 245–252 (likely Moser 1953) |
| Heath-Brown 1987 | N/(log N)^c | JLMS (2) 35, 385–394 | **c is effective but no value is given** (V16; corrects 02) |
| Szemerédi 1990 | N/(log N)^c | Acta Math. Hungar. 56, 155–158 | c > 1/4 attainable, per the paper's own remark |
| Bourgain 1999 / 2008 | N(log log N)^{1/2}/(log N)^{1/2}; N(log log N)^2/(log N)^{2/3} | GAFA 9; J. Anal. Math. 104 | read via tables only |
| Sanders 2012 / 2011 | N/(log N)^{3/4−o(1)}; **N(log log N)^6/log N** | J. Anal. Math. 116; Ann. Math. 174 | the paper printed ^5 (calculation error) |
| Bloom 2016 | N(log log N)^4/log N | JLMS (2) 93 | key lemma covers **a fraction η** of the spectrum (V14) |
| Bloom–Sisask 2019 | N/(log N)^{1−o(1)} | Discrete Analysis 2019:4 | physical-space proof |
| Schoen 2021 | N(log log N)^{3+o(1)}/log N | Adv. Math. 386 | |
| Bloom–Sisask 2020 | N/(log N)^{1+c} | arXiv:2007.03528 (no journal found) | c ≈ 2^{−2^{2^{1000}}} by the authors' estimate; settles #3 for k = 3 |
| Kelley–Meka 2023 | exp(−c(log N)^{1/12}) N | FOCS 2023 | 1/12 comes from the counting Theorem 1.2: at density 2^{−d} there are ≥ 2^{−O(d^{12})}N² solutions |
| Bloom–Sisask exposition | 1/12 (ENT; v3) — **1/11 in v1 and v2 abstracts** | ENT 2(1) 15–44 | answers KM Q6.2; the answer to Q A.4 is retained in v3 |
| Bloom–Sisask 1/9 note | exp(−c(log N)^{1/9}) N | arXiv:2309.02353 | preprint; 1/7 in F_q^n |
| Raghavan 2026 | see §1.3 | arXiv:2603.27045 | unrefereed; 1/5 in F_q^n (Thm 1.5, "not new") |

Missing from 02 and now recorded: the Schoen–Sisask 2016 precursor (exp(−c(log N)^{1/7}) for x+y+z = 3w; not opened, UP-C-023); Heath-Brown's account of Szemerédi's 1985 seminar and Balog's optimisation (UP-C-022); Bloom–Sisask 2020 §13 (UP-C-021).

### 1.3 Raghavan by version

| Version (PT) | Theorem 1.4 domain | log log power in Thm 1.4 | Abstract |
|---|---|---|---|
| v1, 27 Mar 2026 | Z/NZ, N > 1 odd | −1 | {1,…,N}, −1 |
| v2, 1 May 2026 | {1,…,N}, vestigial "N > 1 odd" | −1 | same |
| v3, 14 May 2026 (15 May UTC) | {1,…,N}, no parity hypothesis | **−1/6** | same (−1) |

- **Bookkeeping** (V03). F_q^n: codimension O(L^4) per step, O(L) steps, O(L^5) in total. Z: rank +O(L^4) per step to O(L^5); radius exp(−O(L log L)); density exp(−O(L^6 log L)). Then log N ≪ L^6 log L gives the v3 form.
- **Ingredients.** Iterated sifting, weighted sifting (Lemma 4.6, credited to Bloom–Sisask), localization (Lemma 4.8) and a Schoen narrowing lemma (arXiv:2310.09584).
- **Statement-level slips, all believed harmless.** The multiplicative-codimension typo (v1–v3). The printed Theorem 4.9 is literally false: take A = M = L = {0}, S = {s}, k = 1 (UP-C-071). Kıral also asserts a mismatch in the local Chang lemma (unverified, UP-C-072).
- **How citers quote it.** KMTT and Cao copy the −1 form; Sabatini and Kıral use −1/6. "Raghavan's bound" has no version-free meaning.

### 1.4 Beyond arXiv and beyond k = 3 (formal and AI items)

- **Kıral** (UP-C-076..080). Theorem 1.2 claims C N exp(−c(log N)^{1/6}). The two-case split brings the total rank down to O(L^5/log L), and the density to exp(−O(L^6)). Only Raghavan's Theorem 4.9 counterexample has been checked. Claude Code produced the argument; this reconciler is the same model family.
- **Sabatini** (arXiv:2611.14464). r_3(G) ≤ C|G| exp(−c(log|G|)^{1/6}/(log log|G|)^{1/3}) for every finite group, unrefereed. The transfer costs (log log)^{1/3}.
- **OpenAI family 159.** Three layers, keep them apart (UP-C-092..097):
  - L1, the paper: C_k N exp(−c_k(log N)^{ε_k}) for all k ≥ 3, paper-only, unread by any human.
  - L2, the Lean: exp(−c(log log N)^{1+η}) for all k ≥ 3, kernel-checked only by third-party runs; η ≤ about 0.0856 for the proof's witness.
  - L3, the comparator: #3 only.
  - 02's "the Lean covers only the reciprocal consequence" is corrected. If L2 is valid it already beats Green–Tao (k = 4) and LSS (k ≥ 5): a fourth evidence class, machine-verified but undigested.
- **LeanAPAP.** The finite-field theorem ff bounds the dimension by 2^148·curlog^9, so it is vacuous below 3.57 × 10^44; its transitive soundness is unchecked (prerequisites contain sorry). The integer theorem is a sorry stub at 1/12, while the README claims a 1/9 target.
- **Databases.** erdosproblems #3 (16 Oct 2026) names only Bloom–Sisask 2020 and Kelley–Meka. #142 was last edited 27 Nov 2026. The site has not displayed statuses since 6 Oct 2026, and its robots.txt bars Claude crawlers. teorth lists #3 as "open (Lean)".

### 1.5 Methods and expert ceilings (expectations, not theorems)

| Who | Statement | Status |
|---|---|---|
| Bloom–Sisask 2023 (v3) | an **integer** exponent of 1/7 is "the natural limit of these methods" | surpassed if Raghavan holds (UP-X-009) |
| Bloom–Sisask 2023 | 1/3 (perhaps 1/4) is the limit of any Bohr-set increment; 1/2 is far out of reach | no derivation given (UP-X-010) |
| Bloom–Sisask 2020 §13 | increments are in principle capable; an O(1) dichotomy would give 1/2 | the same authors' earlier view |
| Raghavan | unclear whether near-1/2 is reachable; it would need a one-log transfer | agnostic |
| Kelley–Meka App. A | d = Θ(log n) is the informal limit; spreadness of one set cannot force solutions (proved example) | the only proven limitation found |
| Green–Sawhney §9 (via 90 C-07) | X exp(−c(log X)^{3/4}) caps long-progression increments, in their setting only | not a 3-AP method limit |

02's bookkeeping identity (exponent = 1/(steps × rank per step × log inverse radius)) reproduces the 1/3–1/4 ceiling. It is the dossier's own reasoning and must not be attributed to Bloom–Sisask.

### 1.6 Derived consequences (re-derived 30 Nov 2026)

- **Separation thresholds** (UP-C-114). An upper exponent a gives r_3 = o(r_k) once ⌈log₂k⌉ > 1/a.
  - 1/12 (refereed): k ≥ 4097, so some j ≤ 4096 has liminf r_j/r_{j+1} = 0.
  - 1/9: 513.
  - Raghavan: 65. A loss-free 1/6 (Kıral) still gives 65; any exponent strictly above 1/6 gives 33.
  - 1/11 (2049) belongs only to the superseded v1/v2 abstract. **Note 23 D2's refereed answer j ≤ 2048 is therefore wrong: it should be j ≤ 4096** (UP-C-115, UP-X-041).
- **w(3,k)** (UP-C-085). Raghavan v3 gives w(3,k) ≤ exp(O((log k)^6 log log k)).
- **Scales, all constants set to 1** (UP-C-175, UP-C-176).
  - Kelley–Meka beats 1/log N only once log N ≈ 8.8×10^{19}; Raghavan's abstract form at the same scale; **the v3 form already at log N ≈ 2.1×10^9**.
  - At N = exp(10^{24}) the abstract form allows density e^{−181}, the v3 form e^{−5124}, and Behrend e^{−10^{12}}.
- **Lower-bound constants** (natural logs).
  - Behrend 2.354820; EHPS 2.220039 (author-reported "Duke, to appear"); Strjker 2.219927 (unverified); 555tery 2.219010 (Lean in its own CI; no independent replay).
  - A factor 2 from Strjker over EHPS needs N ≈ 10^{1.65×10^7}; from 555tery, 10^{1.97×10^5}.

### 1.7 Frontier-scan rows outside this cluster's core (cross-cluster; recorded because note 21 holds them)

- **k ≥ 4.** Green–Tao (Mathematika 2017, refereed); LSS k = 5 (MPCPS 2024, refereed); LSS k ≥ 5 (arXiv-only); Rankin/O'Bryant 1/⌈log₂k⌉; Karingula–Lovett (no slice-rank savings for k ≥ 4).
- **Counting.** Morris–Ortega–Rué: log₂ of the count is Θ(r_k).
- **Exact values.** Ergezer r_3(212) ∈ {43, 44}. Its 45 chunks are survivors of a sample of a sample; HiGHS gives no certificates; the 18 DRAT proofs are conditional on OEIS-derived constraints. OEIS A003004 a(116) = 68 is a draft, still "proposed".
- **Cap sets.** Lu 2.2292; LaVerdi 2.2296*, which depends on Lu; Holden; Hametner–Tyrrell.

**No arXiv paper from 1 Jun to 30 Nov 2026 improves any r_k(N) bound or claims an asymptotic** (UP-C-086, keyword-limited).

---

## 2. Corrections (note claim → canonical claim → evidence)

| Note claim | Canonical | Evidence |
|---|---|---|
| 02: Raghavan Thm 1.4 is on Z/NZ, N odd | version-dependent; v3 is on {1,…,N} with no parity hypothesis | V_extra C01; re-check; UP-C-060 |
| V_k3-upper V21: Wikipedia's −1/6 is wrong; use −1 | **refuted**: −1/6 is v3 Thm 1.4 | re-check; 90 C-02; UP-C-061 |
| 02 / V11: exposition v2 states 1/12 | v2 abstract states **1/11** | re-check; 90 C-01; V_extra C05; UP-C-039 |
| 02: "1/11 existed only in arXiv v1" | v1 **and** v2 | re-check; UP-C-180 |
| 90 §0: "two ledgers are wrong to say 1/12" | the published and current value is 1/12 | ENT page; 21 Contr. 1; UP-X-002 |
| 23 D2: refereed answer j ≤ 2048 | j ≤ 4096 (ENT says 1/12) | msp.org re-check; UP-C-115 |
| 02: Heath-Brown's c "not verified" | the paper gives no numerical c | V16; UP-C-004 |
| 02: KM sifting "extends" Pre-BSG | incomparable as stated; Lemma B.8 improves it | V10 |
| 02: KM n^{1/9} for "two sets" | spreadness of one set | V09 |
| 02: Bloom's lemma covers "a large subset" | a fraction η | V14 |
| 02: "Proposition 12" of exposition v3 | Proposition 13 | V_k3-upper Overclaim 8 |
| 02: "corrected to 1/12 in refereeing" (fact) | an inference (heuristic) | Overclaim 2 |
| 02: "best widely accepted 1/9" | the layered wording of §1.1 | Overclaim 5; UP-C-116 |
| 02: e^{−182}; crossover 10^{21} | e^{−181} and about 10^{20} (abstract form); e^{−5124} and 2.1×10^9 (v3 form) | Overclaim 4; recomputed |
| 02: "24-page student paper" | unsourced; do not repeat | V25 |
| 02: OpenAI Lean "covers only the reciprocal-sum consequence" | the Lean also proves (log log N)^{1+η} | V_extra C19, Omission 1 |
| 02 / V05: Raghavan is the only post-2023 improvement | true on arXiv; Kıral claims more off arXiv | 21 Q1; UP-C-087 |
| 21: Hunter's numbering drifted | **refuted** (`<ol reversed>`) | C09 |
| 21: Strjker's provenance undisclosed | **refuted** (Claude and Gemini disclosed) | C12 |
| 21: Cao has Thms 1.1 and 2.1 | only Thm 1.1 | C22 |
| 21: 6,190 and 10^{1.66×10^7} | 6,161 and 10^{1.65×10^7} | C14 |
| 21: OEIS "last modified 30 Nov" | that is the site footer; last revision #53, 30 May 2026 | C25 |
| 21: corners paper has four authors | five, Sawhney included | S15 |
| 21 D10: Bourbaki record is Schoen | the headline record is Bloom–Sisask 2020 | S23 |
| 21: Raghavan [CONSENSUS]; AI cluster [PROVEN]; Bull. AMS "gives 1/9" | "cited by three preprints"; heuristic; arXiv v1 only | Overclaims 8, 3, 5 |
| 21 Q0 trichotomy | add a machine-verified class (OpenAI Lean) | Omission 1 |
| Calendar dates in UTC | Kıral 28 Nov PT; Raghavan v3 14 May PT; KMTT 19 Aug PT; LaVerdi 25 Nov PT | 00 §0; UP-X-042..045 |

---

## 3. Falsifiers for the headline claims

1. **"1/12 is the best refereed k = 3 exponent."** Refuted by a journal publication of 2309.02353 or of Raghavan, or by an erratum to Kelley–Meka. To check: Crossref and zbMATH, journal-ref fields, Duke and FOCS errata.
2. **"Raghavan v3 Thm 1.4 holds: N exp(−c(log N/log log N)^{1/6})."** Refuted by a gap in Proposition 4.2 or in a repaired lemma that breaks the iteration. To check: a line-by-line review, then a specialist (91 SP-14); a diff of v1–v3 (UP-G-019).
3. **"Kıral removes the log log loss."** Refuted by a failure of the case-(a) local Chang lemma or of the K ≍ L²/log L accounting. To check: a non-Claude review of its §§3–5 and of the black-box lemmas.
4. **"The θ_3 window is [1/12, 1/2] refereed, [1/6, 1/2] with Raghavan."** Refuted by a mistake in Behrend or EHPS (implausible), or by Raghavan failing. To check: as in 2.
5. **"No arXiv paper of Jun–Nov 2026 improves an r_k bound."** Refuted by any paper the keyword sweep missed. To check: full category listings (math.CA, DS, cs.CC, cs.DM), MathSciNet and zbMATH, and the citation graph once the HTTP 429 limits clear.
6. **"Separation from k ≥ 4097, refereed."** Refuted by an error in the O'Bryant exponent 1/⌈log₂k⌉ or in KM's 1/12. To check: O'Bryant EJC P59 and KM Theorem 1.2.
7. **"The OpenAI Lean proves exp(−c(log log N)^{1+η}) for all k ≥ 3."** Refuted if a strict replay rejects it or `#print axioms` shows a non-standard axiom. To check: 91 SP-03, in a sandbox and with the user's approval.

---

## 4. Weird, opposite and distorted angles (kept, with tags)

- **[documentary] Ghost exponent.** 1/11 lives on in the v1 and v2 abstracts, fifteen months after the published 1/12; and Raghavan's abstract undersells his own v3 theorem. A literature "bound" is a distribution over versions.
- **[derived] Numerical vacuity.** The 2020 barrier-breaker (c ≈ 2^{−2^{2^{1000}}}) is invisible at every writable N. LeanAPAP's ff says nothing below dimension 3.57×10^{44}. Constant gains in the third decimal place matter only beyond N ≈ 10^{1.65×10^7}.
- **[derived] Version distorts scale.** The v3 form beats 1/log N at log N ≈ 2.1×10^9; the abstract form needs about 8.8×10^{19}.
- **[documentary] Supersaturation in disguise.** Every modern upper bound is a lower bound on the number of solutions of x + y = 2z.
- **[documentary] Inverted model problem.** Kelley–Meka's finite-field theorem is weaker than the polynomial method's, yet it is the blueprint. Behrend forbids power saving exactly in Z.
- **[documentary] Same object, opposite roles.** Behrend's set is an upper-bound killer and also a communication protocol (Chandra–Furst–Lipton); Kelley–Meka-type bounds become number-on-forehead lower bounds.
- **[speculation] Prediction as challenge.** The withheld 5/41 and the published 1/7 ceiling were both passed within three years.
- **[speculation] Behrend's set as its own container.** Rank about L, width about e^{−L}.
- **[speculation] A Fekete supremum.** EHPS-type constants may never be attained; Strjker's 4-D block beats EHPS's 2-D block squared.
- **[speculation] The recurring 73** (in 73/288 and in 250/73). Not followed.
- **[documentary] A literally false theorem** (Raghavan v3 Thm 4.9) survived three versions; an AI pipeline caught it.
- **[documentary] Uncanny-valley verification.** Kıral (Claude Code), LaVerdi (Claude) and Strijker (Claude and Gemini) are all graded by Claude-family checkers, this file included.
- **[opinion] One node.** Bloom wrote five rungs and maintains the database that omits 1/9 and 1/6.
- **[documentary] Notation collisions.** r_3(n) also counts representations as sums of three squares; "Roth's theorem" also names a Diophantine result; arXiv:2611.03316 is a graphene paper; Ergezer is filed in cs.LO.

---

## 5. Conflicts summary (50 rows: 38 resolved, 6 source-dependent, 5 open, 1 equivocation)

Open:
- UP-X-009: Bloom–Sisask's 1/7 ceiling against Raghavan's 1/6.
- UP-X-010: the Bohr-increment ceiling (1/3–1/4 against "unclear" against the 2020 path to 1/2).
- UP-X-017: LeanAPAP's README says 1/9, its code 1/12.
- UP-X-026: EHPS at Duke (author page only).
- UP-X-030: does the published Bull. AMS survey still give 1/9?

Source-dependent:
- UP-X-006: what counts as the current best (§1.1).
- UP-X-019: OpenAI counts (372 / 722 / 761).
- UP-X-020: finite-field normalisations.
- UP-X-035: the spelling Strjker / Strijker.
- UP-X-047: whether machine-verified results count as refereed for k ≥ 4.
- UP-X-048: 555tery's replay status.

Equivocation: UP-X-032, "cap set constant" (2.2292–2.756 against 2.7551).

Resolved by today's checks: UP-X-001..004, UP-X-041 (the threshold for note 23) and UP-X-042..045 (time zones).

## 6. Gaps (104 rows)

By class: gap 46, issue 19, error 17, blindspot 8, concern 7, hole 5, problem 1, dilemma 1. Status: open 62, fixed 37 (in this reconciled layer; the notes are unchanged), accepted 5.

The ten most important:
1. **UP-G-001** Raghavan unrefereed, no line-by-line check (SP-14).
2. **UP-G-002** Kıral's claim unverified and Claude-generated (SP-14, SP-47).
3. **UP-G-004** No method-limit theorem for 3-APs (SP-38, SP-39).
4. **UP-G-072** No human expert has checked this cluster (00 pass P10).
5. **UP-G-071** Correlated, Claude-lineage verification.
6. **UP-G-011 / UP-G-012** OpenAI Theorem 1.1 unread; the Lean bound not replayed by us (SP-49, SP-03).
7. **UP-G-007** No explicit constants for any integer quasi-polynomial bound (SP-29).
8. **UP-G-042** Note 23's refereed threshold is wrong (j ≤ 2048 should be 4096). The ratio cluster must fix it.
9. **UP-G-009** LeanAPAP's transitive soundness is unknown (SP-45).
10. **UP-G-073 / UP-G-074** Tool failures and an incomplete citation graph (HTTP 429 from OpenAlex and Semantic Scholar; Firecrawl credits).

## 7. Cross-links to other clusters

- **k3-lower:** EHPS, 555tery, Strjker and Behrend constants; the EHPS venue (UP-X-026).
- **k4plus-ratio-sources:** the separation thresholds and note 23 D2 (UP-C-114, UP-C-115, UP-X-041); Rankin's base 2.
- **formal-ai:** OpenAI's L1/L2/L3 layers, LeanAPAP, teorth's "open (Lean)" status, robots.txt.
- **exact values / computation:** Ergezer, A003004, and the Cariboni dependence.
- **analogues-connections:** cap sets (Lu, LaVerdi, Holden), corners, w(3,k).
- **asymptotic existence:** the θ window and the null result on regular variation.
- **cross-model inventories:** GLM IDs B02, B03, B12, B26, B27, GR01, GR04, GR11–GR13, GR15, GR16, GR52, GR57, GR59, GR63, X31, X34 (leads only).

## 8. What nobody checked

- Raghavan's proof (any version) beyond Theorem 4.9 and the typo.
- Kıral's argument beyond Remark 4.6.
- OpenAI §§3–10, and a strict Lean replay.
- LeanAPAP builds and `#print axioms`.
- Schoen–Sisask 2016 and Schoen 2310.09584.
- Lewko 2605.19310, Okawa and Conlon–Fox–Pham.
- The published Bull. AMS text and Green's JLMS 2026 survey.
- Duke's advance list; MathSciNet and zbMATH; non-arXiv and non-English venues.
- Change logs for Kelley–Meka v2–v6 and a full diff of Raghavan's versions.
- Every certificate replay: 555tery, Strjker, Lu, LaVerdi, Ergezer, Tantisukarom.
- Bloom–Sisask 2020 Conjectures 13.2 and 13.3.
- The F_q[t] analogues.
- Any specialist review.
