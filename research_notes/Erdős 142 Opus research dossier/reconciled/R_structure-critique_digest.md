AI-assisted working document, not peer-reviewed.
Prepared for the user by claude-opus-5-5 (workflow 2, cluster reconciler "structure-critique", prefix SC), 2026-11-30 PT.

# R · Structure, counting, variants and adversarial critique: reconciled digest

## 1. Scope, inputs and method

**Scope.** This digest covers the structure of extremal 3-AP-free sets, counting, supersaturation, inverse and opposite problems, sparse and distorted variants, recursions, and the adversarial critique of the standard narrative. That critique covers versions, constants, the #142 page, the prize, secondary sources and conventions.

**Inputs read in full.**
- Notes 09 and 13.
- Ledgers V_structure-variants (25 rows) and V_critique (31 rows).
- 00 §0 and §(a).
- The parts of 90 and 91 that touch this cluster: 90 §§2, 4, 5 and 6 in full; 91's index, SP-07, SP-10 to SP-13, SP-24 to SP-26, SP-32 to SP-34, SP-41 to SP-46, SP-48, SP-51 and SP-56, and its traps and dead ends.
- For conflict checks only:
  - V_extra-construction-frontier-compute V20;
  - V_cross-model-audit V40 and V44;
  - X_neon_4_dossier rows N048, N049 and N407;
  - XM_post-snapshot-delta;
  - the other team's FINDINGS.tsv, as read-only leads.

**Outputs.**

| File | Rows | Content |
|---|---|---|
| `reconciled/SC_claims.csv` | 218 | 127 confirmed, 28 corrected, 2 refuted, 3 unverified, 58 not-checked |
| `reconciled/SC_gaps.csv` | 118 | 95 open, 23 fixed (kept with fix and date) |
| `reconciled/SC_conflicts.csv` | 61 | 32 resolved, 9 source-dependent, 14 open, 5 equivocation, 1 moving-target |
| `reconciled/SC_nulls.csv` | 35 | dated "found nothing" results |

**Method.**
- Every ledger verdict is applied. A corrected statement is canonical. Refuted claims keep their original text.
- Duplicates within the cluster are merged under one dedup_key, and every origin is listed in `where_in_dossier`.
- Six spot checks were run against primary sources on 2026-11-30 (§3).
- Exact cross-checks were made against our own pinned data:
  - the C1 file `results/k3_maxsets.csv`;
  - the live OEIS b-files.

**Tool record.**
- Firecrawl was out of credits.
- Primary sources were reached through:
  - the arXiv export API (curl);
  - the alphaXiv PDF reader;
  - direct OEIS downloads.
- erdosproblems.com was not fetched (its robots.txt disallows AI crawlers).
- No PDF library is installed, and none was installed.

**Deviations from 00.**
- `documentary` is used as a sixth claim tag (as instructed).
- In dedup keys:
  - `k=5+` means "all k ≥ 5";
  - `#A` stands for |A|, so that `|` stays a pure separator.

## 2. Canonical corrected picture

Tags: KC kernel-checked · NUM numerical · PP paper proof (ref = refereed, pre = preprint, here = this dossier, unreviewed) · DOC documentary · CONJ conjecture or speculation.

### 2.1 Exact values and the structure of maximum sets (k = 3)

| Fact | Tag | Source | Claim |
|---|---|---|---|
| r₃ is tabulated for N ≤ 211 (r₃(209..211) = 43). Values for 187–211 rest on the Cariboni b-file alone. | NUM | OEIS A003002 b-file (live 2026-11-30) | SC-C-001 |
| r₃(212) ∈ {43, 44}. 2 of 45 sampled chunks (T1c) are open; 25 were closed by MIP without certificates; 18 have DRAT proofs. | NUM | arXiv:2606.04016v1; C15 | SC-C-004 |
| Szekeres equality r₃((3ᵗ+1)/2) = 2ᵗ holds for t ≤ 5. The first failure (t = 6, N = 365) is unlocated. | NUM | A003002; Dybizbański 2012 | SC-C-013, SC-C-014 |
| The maximum set is unique exactly at N ∈ {0,1,2,5,14,30,41,74,84,104,114,122} for N ≤ 140, and all of these are jump points. T₅ is the unique maximiser at 122. | NUM | A262347 b-file (live) | SC-C-005, SC-C-006 |
| Plateau counts reach 177,355 at N = 136, then a(137) = 8. | NUM | A262347 | SC-C-007 |
| The table of maximisers, symmetric maximisers and orbits for N ≤ 60 is exact. No maximiser is symmetric for N ∈ {4,9,10,13,20–24,26–29,32–37,40,51–60}. | NUM | 09 own; V09; C1 cross-check | SC-C-008, SC-C-010 |
| Uniqueness can occur only at jump points. At a jump point every maximiser contains both 1 and N. A unique maximiser is symmetric. | PP here | elementary | SC-C-021, SC-C-022 |
| No stability or inverse theorem is known for near-maximum sets. This is a null search with no log. | DOC weak | 09 | SC-C-015 |

### 2.2 Counting (Cameron–Erdős)

| Fact | Tag | Source | Claim |
|---|---|---|---|
| 2^{r_k} ≤ R_k(n) ≤ (en/r_k)^{r_k}. The sharp form is in BLS p. 3, not in MOR eq. (1). | PP ref | arXiv:1605.03172 | SC-C-028 |
| BLS: R_k = 2^{O(r_k)} for infinitely many n, and on a set of upper density ≥ 1 − ε. | PP ref | IMRN 2017 | SC-C-026 |
| MOR Thm 1.3: for k ≥ 5, R_k = 2^{r_k(1+o(1))} for infinitely many n. | PP pre (v1 only, re-checked) | arXiv:2607.17746v1 | SC-C-032 |
| MOR Thm 1.4: for k ≥ 3 and all n, R_k = 2^{O(r_k)}, so log₂ R_k = Θ(r_k) (C20). | PP pre | same | SC-C-033 |
| The MOR method needs a lower-bound exponent α < 1/2. Behrend's exponent is exactly 1/2, so k = 3, 4 and "all n" are open (Q7.1). | DOC | MOR Lemma 4.2, Q7.1 | SC-C-035, SC-C-036 |
| Small-n data: log₂R₃/r₃ rises from 1.502 (n = 16) to 1.902 (n = 80). This is pre-asymptotic, not evidence against Cameron–Erdős. | NUM; CONJ | A051013 (live) | SC-C-041, SC-C-046 |

### 2.3 Supersaturation, popular differences and opposite problems

| Fact | Tag | Source | Claim |
|---|---|---|---|
| Kelley–Meka count: ≥ 2^{−O(d¹²)}N² in v6 and FOCS. arXiv v1 stated d¹¹. | PP ref / DOC | arXiv:2302.05537 v1, v6 | SC-C-050, SC-C-132 |
| Exposition count exponent: L(α)¹¹ in v1/v2, L(α)¹² in v3/ENT. | PP ref | arXiv:2302.07211 | SC-C-051 |
| Popular differences: α³ (k = 3) and α⁴ (k = 4) are sharp; the statement is false for k ≥ 5 (Ruzsa); N₀(ε) is tower-type. | PP ref | Green; Green–Tao; Fox–Pham–Zhao | SC-C-056, SC-C-057 |
| F_k(N,ℓ) = N^{2−o(1)} and is tied to r_ℓ/N (#179). | DOC | site summary | SC-C-058 |
| s₃(α) is polynomially equivalent to r₃. | PP here | 09 derivation | SC-C-061 |

### 2.4 Variants

| Fact | Tag | Source | Claim |
|---|---|---|---|
| Finite-range density: max_L r₃(L)/(L+D) ≤ f(D) ≤ r₃(2D+1)/(2D+1). Here **f(D) = δ₃(D) = β₃(D)**, one quantity under three names. The sandwich holds for every C16 value (D = 1..26). | PP here (= C2 Thm A, proof-checked V_cross-model-audit V40); NUM | reconciler check | SC-C-097, SC-C-217, SC-C-218 |
| f(D) ~ r₃(2D+1)/(2D+1) **iff** r₃(N)/N is slowly varying. | PP here (V_cross-model-audit V44) | C2 Prop C | SC-C-098 |
| r₃(Z_N) for odd N ≤ 61 is non-monotone (Z₄₁: 9 < Z₃₉: 10). r₃([N]) ≤ r₃(Z_{2N}) ≤ r₃([2N]) ≤ 2r₃([N]). | NUM; PP here | 09; 13; V30 | SC-C-096, SC-C-211 |
| Square differences: upper bound N·e^{−c√log N} (Green–Sawhney v2); lower bound N^{0.733412} (Lewko). Density increment cannot beat X·e^{−c(log X)^{3/4}} (Prop 9.1), a barrier for that framework only. | PP pre / ref | arXiv:2411.17448v2; C6 | SC-C-072, SC-C-073, SC-C-074 |
| Smallest maximal set: Z_m < 2√m (Csajbók–Nagy). In [n], Θ(√n) is known along 4ᵗ; for all n there is only another model's unreviewed Lean claim. | PP pre; other model | arXiv:2606.30186; X_neon N048 | SC-C-094, SC-C-095 |
| arXiv:2605.13628 is Conlon–Fox–Pham (|S| > (q+1)/2). It does not cover {0,1,2}ⁿ. | PP pre | V17 | SC-C-080 |
| Sparse random: threshold n^{−1/(k−1)}. r_k([n]_p) ~ p·r_k(n) is open, and the transfer via MOR is speculation (no m-subset version). | PP ref; CONJ | KŁR; Conlon–Gowers; Schacht | SC-C-064, SC-C-070 |

### 2.5 Recursions

| Fact | Status | Claim |
|---|---|---|
| r₃(2M) ≥ r₃(M) + 1 for every M (take S ∪ {2M}). | confirmed | SC-C-117 |
| r_k((2m−1)n) ≥ r_k(m)·r_k(n) and r₃(3m−1) ≥ 2r₃(m). | not-checked; reconciler re-derived | SC-C-111, SC-C-112 |
| "Submultiplicativity holds on all data to 211." | **refuted**: fails at N = 9 and at 56 distinct N ≤ 211 (re-checked) | SC-C-114 |
| "Exact doubling plateaus at 3-smooth M propagate downward." | corrected: vacuous (its hypothesis never holds) | SC-C-116 |
| Every *listed* recursion is satisfied by N·exp(−c(log N)^β) for all β ∈ (0,1]. "Every provable recursion" overgeneralises. | not-checked | SC-C-115 |

### 2.6 Critique cluster: versions, layers, site, sources

**The k = 3 upper-bound ladder, with versions.**

| Result | Statement | Venue | Claim |
|---|---|---|---|
| Kelley–Meka | Thm 1.1: β > 0. Thm 1.2 ("More specifically"): d¹¹ in **v1 (10 Feb 2023)**, d¹² in v6 | FOCS 2023 (ref) | SC-C-131, SC-C-132 |
| Bloom–Sisask exposition | 1/11 in v1 (14 Feb 2023) and v2 (1 Apr 2025); 1/12 in v3 (13 May 2025) and ENT 2 (2023), published 31 Dec 2023 | ref (ENT) | SC-C-133 |
| Bloom–Sisask | 1/9 | arXiv:2309.02353, one version, no journal | SC-C-052 |
| 5/41 | announced, never written up | — | SC-C-134 |
| Raghavan | abstract (all versions): (log N)^{1/6}(log log N)^{−1}. v3 Thm 1.4: (log N)^{1/6}(log log N)^{−1/6} on {1..N}. v1 was stated on Z/NZ with N odd | pre (re-checked) | SC-C-053, SC-C-135, SC-C-136 |
| Refereed record | 1/12 | C2 | SC-C-156 |

**Lower bounds.**
- Behrend (base-2 constant 2√2, natural-log constant 2.3548). [PP ref]
- Elkin gains a factor √(log n). [PP ref]
- **Hunter, 29 Jan 2024 (≈ 2.706): the first public break.** [PP pre]
- EHPS: 2√log₂(24/7) ≈ 2.667, natural-log constant 2.2200. "Duke, to appear" appears only on an author page. [PP pre]
- Claims SC-C-122, SC-C-123, SC-C-105, SC-C-129, SC-C-018.

**k ≥ 4 layers.**
- Green–Tao for k = 4 is refereed.
- LSS for k = 5 is refereed (MPCPS 177); the general k ≥ 5 paper is a preprint.
- The Lean bound exp(−c(log log N)^{1+η}) is kernel-checked for all k ≥ 3, by third parties only.
- OpenAI's Thm 1.1 (exp(−c_k(log N)^{ε_k})) exists only in the paper, and no human has checked it.
- Claims SC-C-142, SC-C-143, SC-C-145, SC-C-146, SC-C-157.

**#3 and the site.**
- #3 for a given k ⇔ Σ_m r_k(2^m)/2^m < ∞ (SC-C-169).
- /142 was last edited 27 Nov 2026 and now says "see [3]" (C8).
- $10000 is displayed under the site's highest-amount policy. The payer is the Combinatorics Foundation; the other $10000 problem is #4 (C10).
- Er97c's $1000 is unverified at the primary.
- #3 and #140 contradict each other on "all k".
- In formal-conjectures, `variants.lower` is still open although #3 is "research solved" (C12).

**Secondary-source errors**, all confirmed by V_critique:
- Wikipedia:
  - drops O'Bryant's exp(x) = 2^x convention;
  - shows stale "current best" bounds;
  - calls 5/41 a "conjecture" and misspells "Kelly";
  - miscites Sanders in the Annals instead of J. Anal. Math. 116;
  - gives Bloom 2016 as (log log N)/log N, where the correct bound is (log log N)⁴/log N;
  - never mentions EHPS.
- erdosproblemaday:
  - says $5000 is the largest prize;
  - names the wrong k = 4 record;
  - uses "refereed" to mean model seats.
- erdosproblems.ai:
  - shows a stale "OPEN (4 Apr 2026)" label;
  - dates the release by its manuscript date.
- OEIS A003002's FORMULA section is stale.

## 3. Spot checks run today (2026-11-30, against primary sources)

| # | Claim checked | Source | Outcome |
|---|---|---|---|
| 1 | MOR versions and statements | arXiv API 2607.17746 | v1 only (20 Jul 2026), 30 pp., no journal reference. The abstract states Thm 1.3 and Thm 1.4 as recorded. |
| 2 | Kelley–Meka v1 counting exponent | arXiv:2302.05537v1 PDF | **Thm 1.2 says 2^{−O(d¹¹)}N², and the F_qⁿ theorem says q^{−O(d⁹)}.** This settles note 13's open question: the exposition's 1/11 mirrored KM v1. |
| 3 | Exposition v1 exponent | arXiv:2302.07211v1 PDF + API | v1: 1/11 and L(α)¹¹. v3: 1/12, with the ENT journal reference. V19's "no discrepancy" holds only for v3. |
| 4 | OEIS data | live b-files A003002, A262347, A051013 | Ranges are unchanged (211, 140, 80). The uniqueness set is exact. 59 submultiplicativity violations at 56 N, the first at 9. The minimum of r₃(2M) − r₃(M) is 1. The finite-range sandwich holds for all C16 values. |
| 5 | Csajbók–Nagy coverage | arXiv API 2606.30186, 2401.06283 | Both papers cover Z_m and F_pⁿ only. Intervals [n] are not settled by them. |
| 6 | Raghavan versions and Thm 1.4 | arXiv API + HTML v3 | v3 is the latest (15 May 2026, "Revised to fix a couple of typos"). The abstract keeps loglog^{−1}. Thm 1.4 has loglog^{−1/6}. **Thm 1.5 gives exp(−Ω(log(N)^{1/5}))N in F_qⁿ**, which the paper itself calls not new. |

Two further API look-ups were made to settle conflicts:
- Ergezer: a single version, dated 31 May 2026. Another model's "2026-08-24" is not an arXiv date.
- Sanders: the abstract gives only O(N/log^{1−o(1)} N). The conflict over a log log exponent of 5 or 6 stays open.

## 4. Corrections table (note claim → corrected claim → ledger)

| Note claim | Corrected claim | Ledger / evidence |
|---|---|---|
| 09: r₃(mn) ≤ r₃(m)r₃(n) "true on all data to 211" | False at N = 9 (5 > 4) and at 56 distinct N | V10 (refuted); re-checked; SC-C-114 |
| 09: exact doubling plateaus propagate at 3-smooth M | Vacuous, since r₃(2M) ≥ r₃(M) + 1 always | V11; SC-C-116, SC-C-117 |
| 09: Elkin's "log^{1/4} improvement" | A gain of a factor √(log n) | V06; SC-C-105 |
| 09: trivial counting sandwich from MOR eq. (1) | The (en/r)^r form is BLS p. 3. MOR eq. (1) ends in 2^{r log n(1+o(1))}. | V02; SC-C-028 |
| 09: exposition count L(α)¹¹, versus KM's d¹² | Both are version-dependent: v1 says 11 for both papers, the current versions say 12 | V19 + V_critique V01 + spot checks; SC-C-051 |
| 09: Ruzsa κ ≈ 0.2331 is the best square-difference lower bound | Lewko's log 12/(2 log 265) ≈ 0.233412 is | V15; SC-C-073 |
| 09: 2605.13628 is a slice-rank note in the {0,1,2}ⁿ setting | Conlon–Fox–Pham, |S| > (q+1)/2; it does not reach {0,1,2}ⁿ | V17; SC-C-080 |
| 09: cap-set capacity lower bound 2.2180 | 2.2202 → 2.2203 → 2.2292 (Lu) → 2.2296 (LaVerdi); a moving target | V20; C21; SC-C-109 |
| 09: #645 proved by Alweiss | First proved by Brown–Landman 1999 | V24; SC-C-089 |
| 09: the "echo" converges term by term | One five-term coincidence (41 vs 122) | V_structure-variants overclaims; SC-C-023 |
| 09: Larsson's √(420n/401) is "garbled" | It is printed that way; Larsson also conjectures μ(n) ≥ √n | V16; SC-C-093 |
| 09: MOR Thm 1.4 transfers bounds to [n]_p | Speculation; MOR has no m-subset version | omission 13; SC-C-070 |
| 13: EHPS (June 2024) is the first break of Behrend | Hunter, arXiv:2401.16106v1 (29 Jan 2024), ≈ 2.706 | V_critique omission 1; C5; SC-C-129 |
| 13: LSS is in the refereed layer | LSS is refereed only for k = 5; k ≥ 6 is a preprint | V07; SC-C-143, SC-C-157 |
| 13: the OpenAI intro "invents" 0 < c_k < 1 | The LSS five-term paper states c ∈ (0,1) | V07; SC-C-206 |
| 13: Wikipedia changed O'Bryant's base | The EJC paper writes exp with the convention exp(x) = 2^x; Wikipedia dropped the convention | V23; SC-C-189 |
| 13: BS 2020 Conj. 13.1 is r ≪ exp(−O((log N)^c)) | r ≪ exp(−c′(log N)^c); Kelley–Meka proved it | V28; SC-C-141 |
| 13: dyadic partial sum "2.42" | 2.41 (2.399 / 2.415) | V30; SC-C-171 |
| 13: Classical.choice means no extractable constants | Constants are not stated or extracted; a kernel check simply does not print them | overclaim 5; SC-C-214 |
| 13: "the asymptotic champion loses at every computable N" | A Behrend-type set first beats base-3 at N = 51,219 (C19 still says 52,406) | V_extra-construction V20; SC-C-201 (refuted) |
| 13: "posthumous prize offers" | Only Va99 is clearly posthumous; the Er97c framing needs a tag | overclaim 6; SC-C-179 |
| Reconciler: 09's "any asymptotic formula gives MOR's all-n smoothness" | Fails if θ ≥ 1/2. Regular variation does not control the scale ratio e^{√log n}. | derived, unreviewed; SC-C-045, SC-G-048 |

## 5. Falsifiers for the headline claims

1. **r₃(212) ∈ {43, 44}** (SC-C-004).
   - Refuted by: a 44-element 3-AP-free subset of [212] (it would give 44).
   - Upgraded by: a certified closure of T1c plus replays of the 25 chunks closed by MIP (it would give 43).
   - How to look: SAT with DRAT → LRAT checked by cake_lpr (91 SP-17).
2. **Uniqueness set of A262347 for N ≤ 140** (SC-C-005).
   - Refuted by: a second maximum set at a listed N, or a unique one elsewhere.
   - How to look: an independent certified recount (91 SP-09, SP-24).
3. **MOR Thm 1.3 / 1.4** (SC-C-032, SC-C-033).
   - Refuted by: a gap in Lemma 4.2, Thm 2.6 or the supermultiplicativity route.
   - How to look: a line-by-line referee pass by a human or a non-Claude lane. Watch arXiv for a v2 or erratum.
4. **f(D) = β₃(D) sandwich** (SC-C-097).
   - Refuted by: a binary word with no 3-AP of step ≤ D whose density exceeds r₃(2D+1)/(2D+1).
   - Status: impossible by the window argument. It also fails if any certified β₃ value falls outside the sandwich; none does.
5. **Kelley–Meka v1 states d¹¹** (SC-C-132).
   - Refuted by: an archived v1 copy whose Thm 1.2 reads d¹².
   - How to look: arxiv.org/pdf/2302.05537v1, p. 2.
6. **Raghavan v3 Thm 1.4 ≠ abstract** (SC-C-135).
   - Refuted by: a v4 or published version that aligns them.
   - How to look: monitor the arXiv listing.
7. **#3 ⇔ dyadic summability** (SC-C-169).
   - Refuted by: a flaw in the block-gluing necessity argument, for example a 3-AP across blocks with δ ≤ 1/2 and gap s ≥ 2.
   - How to look: a Lean formalization (91 SP-01).
8. **The refereed k = 3 record is 1/12** (SC-C-156).
   - Refuted by: a journal publication of the 1/9 paper or of Raghavan's.
   - How to look: Crossref and zbMATH sweep.

## 6. Weird, opposite and distorted angles (kept, tagged)

- **Uniqueness islands.** Twelve rigid points separated by oceans of up to 177,355 maximisers. Uniqueness is forced to occur only at jump points. [NUM + PP here]
- **The self-similar "echo".** [CONJ, overstated; one five-term coincidence]
- **"Small numbers lie".** Seen in log₂R/r ≈ 1.9, doubling ratios of 1.4–1.8, and Cantor-like densities. The submultiplicativity example was itself wrong (it fails at 9). [NUM; T-12, T-30]
- **"Longer is easier".** Counting is proved for k ≥ 5 but not for k = 3, 4. [PP pre + interpretation]
- **Progress causing regress.** After Kelley–Meka, BLS's all-n count became weaker than trivial (MOR). [DOC, not ledger-checked]
- **The "1/2" constant on opposite sides.**
  - It is the exponent of Behrend's lower bound for 3-APs.
  - It is the exponent of Green–Sawhney's upper bound for square differences (their barrier is the (log X)^{3/4} for density increment).
  - It is the boundary of the MOR method.
  - "Behrend shape" must say which sense is meant. [CONJ; equivocation SC-X-059]
- **Recursions are blind to shape.** True for the listed recursions; "every provable recursion" overreaches. [PP here]
- **Plateau rigidity, "the function remembers base 3".** Retired as vacuous. [corrected]
- **Z_N is non-monotone** at the very N where [N] has its unique Szekeres set. [NUM]
- **The "local" finite-range problem is not easier.** It equals #142 plus slow variation. It is also the same object under three names across the lanes. [PP here, proof-checked]
- **The opposite extremal problem.** The minimum size of a maximal set is Θ(√m) in Z_m, and Θ(√n) for intervals along 4ᵗ. Another lane claims all n in Lean. [PP pre; other model]
- **A greedy rule with conjecturally random growth** (Stanley sequences). [DOC]
- **A statistical-mechanics portal.** log R_k is a hard-core free energy. [CONJ]
- **Recursive self-reference.** Every neighbour function is bounded through r_k, and none has improved r_k. "Equivalent up to constants" overstates the case for popular differences and Z_N. [CONJ]
- **13's "the asymptotic champion loses at every computable size".** **Refuted**: N = 51,219.
- **13's "best 4-AP-free sets are 3-AP-free sets".** [PP here, rests on a null search]
- **13's "a formula could refute #3".** [PP here]
- **13's "statement solvable by tautology".** True, but generic to formal-conjectures. [DOC]
- **13's "link to sorry".** Comparator challenges are built this way. [corrected framing]
- **13's "record ahead of its abstract".** [DOC, re-checked]
- **13's "numerics cannot see the #3 threshold".** [NUM]
- **13's "non-independent models".** [DOC]
- **13's "opposite view: an asymptotic only on a subsequence".** [CONJ; 91 SP-56]
- **13's "contradictory reactions".** Kept without user names (90 G4).

## 7. Conflicts summary (61 rows)

- **Resolved (32).** Two examples: the /142 edit date (stale cache), and Szekeres verified only to t = 4 or to t = 5.
- **Source-dependent (9).** The main cases:
  - 1/11 versus 1/12;
  - Raghavan's abstract versus his theorem;
  - the prize amount;
  - the dating of Elkin, Roth and the ENT paper;
  - status across databases.
- **Equivocation (5).**
  - "maximal" versus "maximum";
  - "Behrend shape";
  - the name of #3;
  - whether "Lean-formalized" means proven;
  - the OpenAI catalogue link.
- **Moving target (1).** The cap-set record.
- **Open (14).**
  - the Cameron–Erdős answer (SC-X-007);
  - the constant in Moser's form (011);
  - provenance of the exact values, Dybizbański versus GGK (017);
  - β₃(19..26) across clusters (022);
  - the minimum maximal set for all n (023);
  - note 09's internal inconsistency on MOR smoothness (024);
  - "now known for all k ≥ 3" on #3 versus #140 (027);
  - formal-conjectures' #3 versus `variants.lower` (028);
  - Rankin's year (035);
  - the Heath-Brown and Szemerédi order (037);
  - the owner of the 1936 conjecture (038);
  - "posthumous" offers (052);
  - the identity behind jleng01 (053);
  - **Sanders' exponent, 5 (arXiv v3 Thm 1.1 per V27; OEIS) versus 6 (KM v1 intro; another model)** (058).

## 8. Gaps by class, and the ten most important

**Counts (118 rows).**
- By class: gap 56, problem 13, error 11, hole 10, issue 10, blindspot 8, concern 6, conflict 2, dilemma 2, bug 0.
- By status: 95 open, 23 fixed (rows kept, with the fix and its date).

**The ten most important.**
1. **SC-G-003 / SC-G-086** [problem]: regular variation, and the existence of θ.
   - Nothing is proved, conjectured or remarked anywhere.
   - This is the gate to any positive answer (91 SP-48, SP-52).
2. **SC-G-048** [error, new]: note 09's claim that regular variation or any formula yields MOR's all-n smoothness is unsupported. It fails at θ = 1/2. Needs a check by a non-Claude lane.
3. **SC-G-001 / SC-G-002** [problem]: Cameron–Erdős for k = 3, 4 and for all n (91 SP-43).
4. **SC-G-004** [problem]: no stability or inverse theorem for near-extremal sets (91 SP-51, SP-24).
5. **SC-G-032** [hole]: r₃(212), uncertified closures, and Zenodo artifacts never replayed (91 SP-17, SP-09).
6. **SC-G-073 / SC-G-074** [hole]: OpenAI's Thm 1.1 is unread by any human, and our team has not replayed the Lean (91 SP-49, SP-03).
7. **SC-G-072** [concern]: Raghavan is unrefereed and his abstract and theorem disagree; Kıral reports a Theorem 4.9 counterexample (91 SP-14).
8. **SC-G-020** [gap]: the minimum maximal set in [n] for all n. Needs a replay of another lane's Lean and a novelty search.
9. **SC-G-077** [gap]: Er80, Er81 and Er97c have not been seen at the primary (needs a human with licensed copies).
10. **SC-G-102 / SC-G-103** [concern / problem]: correlated Claude-family verification, and tool failures that shaped coverage.

## 9. Cross-links to the other clusters

- **k3-upper (UP), k3-lower (LO).** Share these facts with this digest:
  - the version table (C1–C3);
  - Hunter as the first break (C5);
  - the refereed record 1/12 (C2);
  - the crossover N = 51,219, which C19 should take from V_extra V20.
- **k4plus, ratio, sources (KR).**
  - Note 13's k = 4 versus 5 transition matches C17 and 91 SP-50.
  - The prize and Er97c (C10).
  - The Sanders exponent conflict.
- **meaning, asymptotic (ML).** Regular variation (C18), θ, and the forks in what "formula" means.
- **formal and AI (FA).** C12 and C13; formal-conjectures' internal inconsistency; non-vacuous variants (91 SP-01 to SP-04, SP-07).
- **computation (CO), bounded differences, post-snapshot (DL).** These should note:
  - f(D) = δ₃ = β₃ (91 T-29);
  - the plateau 8/27 (C16; DL-C-003) lies inside 09's sandwich;
  - the GLM finding GR40 holds supersaturation "locking" data (m(N,t)), which bears on SC-G-011.
- **analogues and connections (AC).**
  - The cap-set record (C21).
  - Square differences.
  - Sister problems #201, #1186 and #1178 (91 SP-44).
- **cross-model (X*).**
  - The Neon 4 saturation Lean claim (X_neon N048).
  - The 4-AP saturation census (DL-C-004).

## 10. What nobody checked

- In note 09:
  - Erdős #187, #190, #192, #194–#196, #219, #1185 and #1187;
  - the EFLS and Potechin cap statements;
  - Moser 1953;
  - the random-difference statements (FLW, Christ, Briët–Gopi, Briët–Castro-Silva) and arXiv:1905.05045;
  - Bhangale–Khot–Minzer;
  - Rolnick–Venkataramana;
  - arXiv:2309.08359;
  - the Komlós–Sulyok–Szemerédi constants;
  - the containers statement (BMS/ST);
  - MOR's Lemma 5.1 and its "progress causing regress" remark;
  - Varnavides;
  - W(3;2) = 9;
  - the digit-product and union constructions (re-derived only, by the reconciler).
- In note 13:
  - Gowers 2001;
  - the Heath-Brown and Szemerédi exponents;
  - Bourgain;
  - Wikipedia's #3 prize history;
  - the FAQ's "unsolved" warning;
  - Elkin's convex hull;
  - the Erdős–Turán 1936 paper;
  - Rankin's year;
  - the Quanta quote and Quanta's parameter choice;
  - the reactions data.
- Mathematics never rechecked by a non-Claude lane:
  - the s₃ equivalence derivation;
  - the β-blindness claim;
  - the reconciler's MOR-smoothness finding;
  - the f(D) = δ₃ = β₃ identification;
  - every "derived here" item in 91.
- Never run:
  - the OpenAI Lean;
  - Neon's Base4Saturation.lean;
  - Ergezer's Zenodo artifacts;
  - Cariboni's listing file for N = 74, 84, 104, 114.
- Not reached: Peluse's surveys, MathOverflow, Kalai's posts, and non-English literature.
- No specialist (pass P10) has looked at anything here.

*End of digest. Files written: this digest and SC_claims.csv, SC_gaps.csv, SC_conflicts.csv and SC_nulls.csv in `reconciled/`. No other file was created, edited, moved or deleted.*
