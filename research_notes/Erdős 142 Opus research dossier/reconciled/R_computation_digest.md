AI-assisted working document, not peer-reviewed.
Prepared for the user by claude-opus-5-5 (workflow 2, computation cluster reconciler), 2026-11-30 PT.

# R · Computation cluster digest (prefix CO)

**Scope.** Exact values of r_k(N) and the computation literature (note 05), our own computations (C1, package `erdos142-opus-computation/`), and the cross-model audit of the Codex/"Astra 6.2" computations (C2). Inputs read in full: 05, C1, C2, V_computation-lit, V_computation, V_cross-model-audit, 00 §0 and §(a); 90 and 91 searched for this cluster's topics; 21, 22 and 24 (with V_extra-construction-frontier-compute) read where the cross-cutting list sends them. Other models' files were used as leads only.

**Outputs** (all in `research_notes/Erdős 142 Opus research dossier/reconciled/`): `CO_claims.csv` (214 rows), `CO_gaps.csv` (98), `CO_conflicts.csv` (50), `CO_nulls.csv` (33). Every row of the three ledgers (25 + 64 + 65) is represented in at least one claim row; this was checked by script.

**Claim status tally.** 147 confirmed, 38 corrected, 1 refuted, 6 unverified, 22 not-checked. Tags: 111 numerical, 62 documentary, 20 paper proof, 14 certificate-checked, 7 conjecture, 0 kernel-checked. **Nothing in this cluster is kernel-checked**, and almost nothing above N = 186 carries a checkable certificate.

**Deviations from 00 §(a).** (1) The tag `documentary` (a claim about what a source says or its state) is an addition. (2) `certificate-checked` is used for witness sets and potentials re-checked by independent code; no formal checker was involved. (3) The bounded-difference density is written beta_k(D) in keys (Codex/GLM name) and delta_k(D) in prose (C2 name); they are the same object (CO-X-048).

## 1. Spot checks against primary sources (2026-11-30 PT)

| # | Claim re-checked | Source fetched | Outcome |
|---|---|---|---|
| S1 | Frontier values and the A003004 draft | OEIS b-files A003002–A003005, A262347, A051013; A003004 entry, draft and history | b-files end 211→43, 142→58, 115→67, 147→95; A262347 ends 140→550. A003004 draft a(116)=68 still **proposed** (rev. #59, 29 Nov 03:02 EST); published entry rev. #53 (30 May 2026). Witness re-verified: 68 elements in [1,116], no 5-AP. (CO-C-001, -007, -008) |
| S2 | What Ergezer's DRAT proofs depend on; his date | arXiv:2606.04016v1 HTML and abstract | The 18 DRAT chunks used "3-AP triples + cardinality + chunk pins; **no window-cardinality clauses**"; the decision problem fixes x_1 = x_212 = 1. HTML header reads "Date: August 24, 2026"; still v1 only. Note 21 Q5 was wrong on both points. (CO-C-033, -035; CO-X-010, -020) |
| S3 | Form of Raghavan's bound used in C1 | arXiv:2603.27045v3 abstract and HTML | Abstract: exp(−c log(N)^{1/6} loglog(N)^{−1})N. **Theorem 1.4: exp(−Ω(log(N)^{1/6} loglog(N)^{−1/6}))N** on {1,…,N}. C1 used the abstract form. Recomputed: the Raghavan-vs-Bloom–Sisask-1/9 crossover moves from log10 log10 N = 33.75 to **1.61** (N ≈ 10^40.5). (CO-C-112, -113; CO-X-027) |
| S4 | "Wroblewski's lower bounds are unwitnessed; r_3(247) ≥ 48" (91 SP-10/11, T-26; 03) | Wroblewski DATABASE.TXT and BEST.TXT | 306 entries parsed (235 integer, 71 modular), 0 invalid. A **48-element witness of span 245** (G. Theobald, 2007-12-01 UTC) gives a(48) ≤ 245, r_3(245) ≥ 48 and r_3(243) ≥ 47. (CO-C-014, -016; CO-X-030) |
| S5 | Raff–Zeilberger venue (V_cross V58 not checked) | Crossref API | Contemp. Math. 517 (2010) 313–319, doi:10.1090/conm/517/10149. (CO-C-202) |
| S6 | A341584 example (V_computation-lit V11) | OEIS A341584 | 81 terms, offset 0; a(78)=20, a(79)=15, a(80)=18; no a(81). (CO-C-129) |

Also re-read from the live b-files: r_3(3)=2 and r_3(9)=5 (submultiplicativity fails, CO-C-060); r_3(10)=5, r_3(28)=11, r_3(82)=23 (CO-C-015); A051013(34,36,38,40) = 3,623,774; 7,207,773; 14,273,328; 27,893,419 (CO-C-017).

## 2. Canonical corrected picture

### 2.1 Exact values and their provenance

| Quantity | Value (as of 2026-11-30) | Tag | Primary source | Rows |
|---|---|---|---|---|
| r_3(N), 0 ≤ N ≤ 211 | r_3(211) = 43; jumps at 194, 204, 209 | numerical (b-file; uncertified above 186) | OEIS A003002 b-file (Cariboni 2018) | CO-C-001 |
| Provenance 187–211 | lower bounds = GGK 2008 Table 3; upper bounds 187–193 also Theobald (2007) / Niborski (2008); **only 194–211 upper bounds single-source** | documentary | arXiv:2501.01634v1; Wroblewski news page | CO-C-002 |
| Peer-reviewed / doubly computed range | n ≤ 186 (GGK, JCSS 74(4) 2008) and n ≤ 123 (Dybizbański, EJC 19(2) 2012) | documentary | doi:10.1016/j.jcss.2007.06.002; doi:10.37236/2061 | CO-C-018, -021 |
| r_4, r_5, r_6 | r_4(142) = 58; r_5(115) = 67; r_6(147) = 95 | numerical (uncertified) | A003003–A003005 b-files | CO-C-006, -007, -009 |
| r_5(116) | 68, in a **proposed** OEIS draft; exact only given r_5(115) = 67 | numerical | oeis.org/draft/A003004 | CO-C-008 |
| Next unknowns | r_3(212) ∈ {43,44}; r_3(213), r_3(214) ∈ {43,44,45}; r_3(215) ∈ {44,45,46}; a(44) ∈ {212,…,215} | certificate-checked witness + subadditivity | witness U ∪ (U+141) | CO-C-013 |
| Witnessed records beyond the frontier | a(48) ≤ 245 (r_3(245) ≥ 48), r_3(243) ≥ 47 | certificate-checked (CO S4) | DATABASE.TXT | CO-C-014 |
| C1 recomputation | r_3 to 152, r_4 to 109, r_5 to 107 all equal OEIS (368 values); independent brute force only to 75 / 70 / 70; UNSAT steps uncertified | numerical | `erdos142-opus-computation/results/exact_values.csv` | CO-C-003–005 |
| Maximum-set counts | A262347 to n = 140 (550); C1 count mode equals it for N ≤ 108 | numerical | A262347 b-file | CO-C-010, -011 |

### 2.2 Ergezer's r_3(212) campaign (arXiv:2606.04016v1, cs.LO, single version, unrefereed)

- Funnel (CO-C-032): 12,582,912 depth-24 chunks; about 111,000 run; the 100k batch gave 93,929 INFEASIBLE / 6,071 UNKNOWN; a random **sample of 100** of those left 45; HiGHS closed 25 (no certificate); CaDiCaL closed 18 with drat-trim-verified DRAT; 2 open (T1c = {40959, 48895}). About 7,850 worker-hours. Resolves 90 C-10 (CO-X-019).
- Certification (CO-C-033): only the 18 DRAT chunks are checkable, and they depend on OEIS only through endpoint forcing r_3(211) = 43, not through window clauses (CO S2).
- Artifacts (CO-C-034): Zenodo 10.5281/zenodo.20463334, about 107.8 GB, never replayed by anyone here.
- Ergezer's own text misstates three things (CO-C-037; CO-X-007–009, -011): the b-file author and year, an "OEIS-conjectured" value, and a "settled" lower bound.

### 2.3 Structure of the exact data (all numerical, exact, b-file based)

- Szekeres points: r_3((3^n+1)/2) = 2^n for n ≤ 5, each with a unique ternary optimum (CO-C-049). Base-5 analogue for k = 5: r_5((3·5^m+1)/4) = 4^m for m ≤ 3 (CO-C-055). The first failure (r_3(365)?) is unknown.
- The base-3 set is exactly optimal on {1–8, 10–19, 38–50, 119–136}, with a lone puncture at n = 9 (CO-C-050). Longest plateau: 40 on 174–193 (CO-C-051).
- Counts: unique optima at n = 0, 1, 2, 5, 14, 30, 41, 74, 84, 104, 114, 122; uniqueness is possible only at jump points (CO-C-052, -064, -065). The prefix 1, 4, 14, 41, 99 recurs after T_4 and T_5 (CO-C-053).
- Integrity: all four b-files are nondecreasing, 1-Lipschitz and subadditive (CO-C-056). Submultiplicativity fails at N = 9 (CO-C-060). The subadditivity slack mode is 8, not 6 (CO-C-057).
- Ratios r_3/r_4 ≈ 0.75 → 0.57 over N = 20..142, non-monotone; they say nothing about r_k/r_{k+1} → 0 (CO-C-061).

### 2.4 What finite data can and cannot say (C1 §2, 05 Q5)

- The regressors √ln N, ln ln N and (ln N)^{1/9} are 0.998–0.99992 correlated on [10, 211] (condition number 424). Seven incompatible models fit with RMS 0.028–0.043, and they extrapolate at 10^10000 to log10 r anywhere from −1964 to 9995 (CO-C-082, -083).
- **Refuted:** "models K and R contradict nothing proven" (CO-C-085). R contradicts Kelley–Meka; K contradicts Raghavan if that preprint holds. Only A0 (a = 1.316 < 2.220) survives every cited bound, which is still no evidence that A0 is right (CO-C-086).
- The local exponent is 0.62–0.68, not 0.67 ± 0.03 (CO-C-088). L first exceeds 1 at N = 39, not about 44 (CO-C-081).

### 2.5 Constructions versus base-3 (C1 §3 with note 24 and V_extra)

| Family | First win over base-3 | Status | Rows |
|---|---|---|---|
| Corner sphere, base 2m−1 (C1) | N* = 174,104,654,246,676 (1,073,741,825 vs 2^30), inside C1's rigorous bracket; last loss up to 10^18 at 1,066,175,596,628,825 | numerical; bottom window and searched m only | CO-C-099, -101 |
| GGK sphere | between 10^8 and 10^9 (valid version: 573,888 > 524,288 at 10^9); GGK's SPHERE-NZ/SP tables contain 3-APs | documentary + recomputed | CO-C-024, -025 |
| Centred sphere, even m (note 24) | 52,406 (bottom/symmetric window); **51,219** with any translate (V_extra V20); wins at every N in (2.5·10^8, 10^18] | computer-assisted | CO-C-106 |
| Leading-term heuristics (05) | ~5·10^15–5·10^17 | superseded | CO-C-107 |

C1's "opposite crossover" (Behrend inferior below 1.7·10^14) and "best m = 2 up to 10^7" hold for the corner family only (CO-C-097, -108; CO-X-021–025).

### 2.6 The "uncanny valley" (C1 §4; constants are placeholders)

- Lower-bound deficits at 10^10 / 10^100 / 10^1000 / 10^10000 (CO-C-110): base-3 8.47 / 84.70 / 849.75 / 8498.06; EHPS form 10.65 / 33.69 / 106.53 / 336.87.
- With c = 1, the strongest non-claimed upper bound is N/(ln N)^{1+c'}. The gap is 5.33 / 28.25 / 98.79 / 326.83 nats (≈ 10^{142} at 10^10000). This is an evaluation of formulas, not a proven gap (CO-C-114).
- The Raghavan column is corrected (CO S3). With Theorem 1.4 the deficits are 1.394 / 1.867 / 2.584 / 3.631, which beat the Kelley–Meka shape at every N. The 1/9 row is an arXiv-only preprint (CO-C-111–113; CO-X-029).
- k = 4: at 10^10 the best explicit bound is a base-213 tensor power of the solver's 48-element set (exponent 0.7221). "From 10^100 the 3-AP construction is best" needs O'Bryant's C_4 < 1.8 (CO-C-109, -116).
- k = 5: the base-5 {0,1,2,3} set already refutes the placeholder LSS pair at 10^10 (CO-C-117).

### 2.7 Bounded-difference densities and the half-extension (C2)

| Item | Value | Evidence | Rows |
|---|---|---|---|
| delta_3(D), D = 1..13 | 2/3, 2/3, 1/2, 4/9×5, 2/5, 4/11, 1/3, 56/177, 6/19 | certificate-checked by 3 routes; matches Raff–Zeilberger | CO-C-161 |
| delta_4(1..6); delta_5(1..5) | 3/4, 2/3, 2/3, 3/5, 4/7, 4/7; 4/5×4, 2/3 | same | CO-C-162, -163 |
| delta_3(D), 13 ≤ D ≤ 18 | 6/19 | period-19 words avoid every step d ≢ 0 (mod 19) | CO-C-164 |
| delta_3(D), 19 ≤ D ≤ 26 | **[8/27, 875/2774]** verified here; exactly 8/27 claimed by other teams (note 27 pending) | upper end single implementation | CO-C-165, -166, -198 |
| delta_3(27) | [2/7, 517/1746] (C16) → [2/7, 25/86] claimed by other teams | not checked | CO-C-167 |
| D = 19 periodic | no period ≤ 68 beats 8/27 (MILP); exact maxima for p = 20..40 | solver proofs | CO-C-168 |
| Linear certificates | r_3(n) ≤ (6n+68)/19 and ≤ (56n+632)/177, equality at n = 14 | exact | CO-C-170 |
| Window graph | V = I_k((k−1)D), E = I_k((k−1)D+1); exact methods need ≥ 2^{r_k((k−1)D)} states | proof-checked | CO-C-159, -196 |
| Half-extension | 50 rows reproduced 3 ways; no optimal left half extends in 9/50 cases | numerical | CO-C-179, -180 |
| PoC ≤ Δ | holds 50/50, but only 9 rows are informative; equality with PoC > 0 only at (3,20), (4,15) | conjecture | CO-C-187 |
| Theory | Theorem A sandwich; Corollary B (Θ-equivalence); Prop C (ratio-one ⇔ slow variation, open); Prop G = the BLS/MOR telescoping, not new | proof-checked | CO-C-189, -192–194 |

## 3. Corrections table (note claim → canonical claim → evidence)

| Note claim | Canonical claim | Evidence |
|---|---|---|
| 05: 187–211 "only one source" | Lower bounds multi-source; 187–193 upper bounds also Theobald/Niborski; 194–211 single-source | V_computation-lit V13 |
| 05: no new exact terms 2023–2026 | A003004 a(116)=68 pending (proposed) | V_computation-lit V08; CO S1 |
| 05: A341584 a(80)=20 > a(81)=15 | a(78)=20 > a(79)=15; 81 terms | V_computation-lit V11; CO S6 |
| 05: "AlphaProof Nexus" sourcing mismatch | No mismatch; it is the paper's framework | V_computation-lit V05 |
| 05: AI records only in F_3^n | Also r_3-adjacent grid records (AlphaEvolve 6.59) | V_computation-lit V21 |
| 05: Karapetyan & Karapetyan = small complete caps | Large complete cap (124,928 in AG(15,3)) | V_computation-lit V24 |
| 05: W(2,6) authors from memory; w(2;3,19) by Ahmed | Kouril–Paul 2008; Ahmed–Kullmann–Snevily | V_computation-lit V17 |
| 05: a(78) ≤ 498 remark as current | 2003 remark; n = 61 on current records | V_computation-lit V16 |
| 05: GGK crossover [PROVEN] | GGK tables built on a false Thm 4.18; qualitative 10^9 survives | 24 Q3; V_extra V15–V19 |
| C1: L > 1 first at N ≈ 44 | N = 39 | V_computation V19 |
| C1: slack mode 6 | mode 8 | V_computation V56 |
| C1: m = 2 best for N ≤ 10^7 | false at 10^5.25 (m = 3); corner family only | V_computation V33; 24 |
| C1: lead changes 6; Behrend leads from ~2.8e15 | resolution-dependent (6/7/8); last loss ≈ 1.066e15 | V_computation V37; 24 |
| C1: K, R contradict nothing proven | refuted (Kelley–Meka; Raghavan) | V_computation V25 |
| C1: N^{0.67±0.03} | 0.62–0.68 | V_computation V27 |
| C1: ≥ 4800 tasks | 200 × threads | V_computation V11 |
| C1: k = 5 comparator N = 50 | N = 49 | V_computation V61 |
| C1: Szekeres-forever inference | does not follow; vacuous | V_computation V40 |
| C1: Raghavan crossover 33.75 | 1.61 with v3 Theorem 1.4 | CO S3 |
| C2: PoC = Δ only at (3,20), (4,15) | equality with PoC > 0 only there; 13 trivial rows | V_cross V38 |
| C2: Lcyc with N ≤ D+1 | code used N ≤ D; 5 cells; bound unchanged | V_cross V42 |
| C2: period check gives exact maxima | decides threshold only; maxima by MILP | V_cross V49 |
| C2: brute force to min(34, L+24) | min(t, 34), 381 values | V_cross V54, V55 |
| C2: addendum "misses" orbits | complete for searched lengths | V_cross over-claim 4 |
| 21 Q5: DRAT CNF includes window clauses | no window clauses; endpoint forcing only | CO S2 |
| 91 SP-10/11, T-26: Wroblewski unwitnessed; r_3(247) ≥ 48 | a(48) ≤ 245 witnessed (2007) | CO S4 |

## 4. Falsifiers for the headline claims

1. **r_3(211) = 43 and the frontier** (CO-C-001): a 44-element 3-AP-free subset of [1,211], or a certified search that finds a listed value too high. Look via an incremental SAT encoding with DRAT output (SP-09).
2. **r_3(212) ∈ {43,44} is open** (CO-C-013): either a 44-element subset of [1,212] (settles 44) or a certified UNSAT proof covering all 12,582,912 chunks (settles 43). Look by replaying T1c with AP-indexed windows (SP-17).
3. **C1's 368 values equal OEIS** (CO-C-003–005): any certified recomputation that disagrees. Look by running a different solver family on N ≤ 152 (SP-09).
4. **delta_3(1..13) and 6/19 through D = 18** (CO-C-161, -164): a word avoiding steps 1..D with higher density, or an edge that violates a posted potential. Look by checking every edge independently.
5. **The best Behrend-type family beats base-3 below 10^5** (CO-C-106): any window of length < 51,219 holding 1,025 points of the shell would move the record earlier; a 3-AP in the witness would refute it. Look by brute force on the explicit set.
6. **Fits cannot discriminate the asymptotic shapes** (CO-C-082, -083): an accessible N-range where the regressor correlations fall well below 0.99 and the fitted parameters stay stable across windows. Look by plateau-aware fits on jump points.
7. **Raghavan v3 crossover 1.61** (CO-C-112, -113): the v3 Theorem 1.4 text reading (log log N)^{−1}. Look by re-reading arXiv:2603.27045v3 §1.
8. **a(48) ≤ 245** (CO-C-014): a 3-AP inside the DATABASE.TXT witness. Look with any AP checker.

## 5. Weird, opposite and distorted angles (kept and tagged)

- **The most expensive bit** [documentary]: r_3(212) ∈ {43,44} has absorbed about 7,850 worker-hours and DRAT certification without being settled.
- **Sample of a sample** [documentary]: "only 2 chunks remain" describes a 100-chunk sample of 6,071 unknowns in a 12.58M space, and can be misread as "nearly proved".
- **Rigidity, then entropy** [numerical]: a unique ternary optimum at each T_k, then counts grow from 1 to 177,355 over n = 122..136 and collapse to 8. The self-similar prefix 1, 4, 14, 41, 99 is numerical; reading it as a mechanism is [speculation].
- **Uncanny power law** [numerical]: r_3 ≈ n^{0.70–0.72} on 25..211, an exponent that must tend to 1.
- **Punctured window** [numerical]: base-3 is exactly optimal on whole windows except the lone n = 9.
- **Best small set ≠ best gadget** [certificate-checked]: a 40-element set mod 275 (exponent 0.6568) beats every exactly optimal set as a digit gadget.
- **A doubling that should not work** [certificate-checked]: U ∪ (U+141) packs two copies of the unique 22-set closer than the generic no-cross-AP threshold.
- **An asymptotic champion that wins at 5·10^4** [computer-assisted]: Behrend is "useless below 10^14" only for the corner family; the centred even-m sphere wins at 51,219.
- **Published tables built on sets containing 3-APs** [documentary]: GGK's SPHERE-NZ data, the result of a one-word level swap between theorem and proof.
- **Opposite crossover, both directions** [numerical, form-dependent]: the best theorems give the worst numbers at physical scales, and the effect depends on which statement of a theorem you evaluate (Raghavan abstract vs Theorem 1.4).
- **Placeholder constants are falsifiable** [numerical]: "LSS with c = 1" is refuted by the base-5 set at 10^10.
- **Borrowed bounds win** [numerical]: k = 4 lower bounds come from 3-AP constructions (beyond 10^100, under C_4 = 1), and k = 4 at 10^10 from a computer-found 48-set.
- **Greedy = optimal = lexicographic, then not** [numerical]: the Szekeres set is optimal on four windows up to 136, then falls behind (32 vs 43 at 211).
- **Hard SATs** [numerical]: N = 145 needed 9.5·10^9 nodes to find a set.
- **Uniqueness islands that are not Szekeres** [numerical]: at N = 30, 74, 84 and 104.
- **Density can go up** [numerical]: plateau-start densities are non-monotone (k = 5: 0.6809 at 94 > 0.6735 at 49).
- **Negative exponents** [numerical]: ln L/ln ln N is sign-unstable below N = 44.
- **One ternary object, three roles** [numerical]: 1 + C_3 binds the certificates at n = 14, blocks the half-extension at m = 14, and is the 8/27 witness mod 27. Non-ternary optima also exist.
- **Transients of 361** [numerical]: R–Z's quasi-linearity holds only eventually.
- **A hole at 10** [numerical]: at (5,14) no optimum has 10 left points.
- **A source that disowns itself** [documentary]: Wroblewski's site calls itself unreliable, yet all 306 database witnesses check out.
- **Fitting nonsense** [numerical]: Plouffe's rational g.f. matched 27 values of r_4 and implied density 1/2 forever.
- **Rediscovery loop** [documentary]: a reverted 2026 OEIS submission underperformed 2003–2008 records.
- **Colouring vs density** [numerical]: density thresholds 17/49/129/57 against W = 9/27/76/35.
- **A tally-set paradox** [derived]: exact values are hard in practice, yet cannot be NP-complete in unary unless P = NP (Mahaney 1982).
- **Date ghost** [documentary]: a May-2026 preprint whose HTML says "August 24, 2026".
- **Uncertified certificates** [derived]: the 18 DRAT proofs rest on an uncertified b-file value, r_3(211) = 43.
- **Toolchain ghost** [bug]: an AVX alignment crash that could have masqueraded as a mathematical anomaly.
- **One term, a whole protocol** [documentary]: "All this for 1 term?" (an OEIS editor on the a(116) draft).
- **Opposite problems** [documentary]: complete caps (largest complete caps, corrected), the forest-fire sequence A229037, and the cyclic mirror A341584 (non-monotone; doubles as a polygon problem).
- **Streetlight** [speculation, weakened]: AI sweeps avoid integer r_3 but touch its neighbours (no-isosceles, Furstenberg–Sárközy).

## 6. Conflicts summary (CO_conflicts.csv)

50 conflicts: 35 resolved, 5 source-dependent, 3 moving-target, 2 equivocation, 5 open.

**Open:**
- CO-X-004: the range of the Erdős–Turán table (21 vs 23).
- CO-X-012: Wroblewski's BEST-only records.
- CO-X-031: AP-indexed windows for N = 212.
- CO-X-035: exact delta_3(19..26). Other teams claim 8/27; note 27 was not present when CO read the folder.
- CO-X-037: the structure of the D = 19 optimum (Neon N03 "non-Cantor" vs Astra AS18 "ternary").

**Source-dependent:**
- CO-X-006: priority for a(37)–a(40).
- CO-X-021–023: crossover families, window conventions and resolution.
- CO-X-028: the Kelley–Meka exponent is 1/11 in arXiv v1/v2 and 1/12 in the published version and v3.

**Moving targets:**
- CO-X-018: A003004 draft.
- CO-X-034: cap-set capacity (2.2202 → 2.2292/2.2296*).
- CO-X-036: delta_3(27).

**Conflicts with the cross-cutting list:**
- CO-X-017: C14's "187–211 Cariboni alone" vs V13.
- CO-X-022: C19's 52,406 vs V_extra's 51,219.
- CO-X-020: C15 is right only through endpoint forcing.
- The C16 interval for delta_3(27) is superseded in other teams' files (CO-X-036).

## 7. Gaps (CO_gaps.csv)

**By class:**
- gap 41
- issue 19
- error 14
- hole 9
- concern 6
- bug 4
- blindspot 3
- problem 2
- dilemma 0
- conflict 0

**By status:** open 68, fixed 22, accepted 8. "Fixed" means the correction now lives in CO_claims; source notes are unchanged by rule.

**Ten most important:**
1. CO-G-001 [hole]: no certificate for any exact value above N = 186 (SP-09).
2. CO-G-002 [hole]: C1's UNSAT steps are uncertified (SP-09).
3. CO-G-008 [hole]: Ergezer's verdicts are mostly uncertified; about 99% of chunks never run; the split rests on a single witness (SP-17).
4. CO-G-007 [gap]: r_3(212..214) unknown (SP-17).
5. CO-G-051 [gap]: exact delta_3(19) unresolved in this folder; merge note 27 when it exists (SP-13).
6. CO-G-050 [hole]: the 875/2774 slack argument rests on one implementation.
7. CO-G-098 [hole]: no independent oracle from a different model family. Every check in this cluster was a Claude Opus 5.5 session.
8. CO-G-009 [gap]: the 108 GB Zenodo artifacts were never replayed (needs user approval and a sandbox).
9. CO-G-016 [gap]: Szekeres at n = 6 (r_3(365) > 64?) (SP-10).
10. CO-G-052 [gap]: PoC ≤ Δ rests on 9 informative rows (SP-13).

**Also notable:**
- CO-G-037 [error, fixed]: the Raghavan form in C1.
- CO-G-090 and -091 [error, fixed]: note 21's DRAT and date statements.
- CO-G-015 [error, fixed]: 91's "unwitnessed" Wroblewski bounds.
- CO-G-078 [error, open]: GLM's "1.44× per D" state growth; A051013 gives about 1.95–1.99×.
- CO-G-095 [concern]: our computation folder and notes 00–14 are already on the public remote, with absolute paths in some ledger headers. This is a user decision.

## 8. Cross-links to other clusters

- **k = 3 upper bounds** (`R_k3-upper_digest.md`): Raghavan versions (C3), Kıral (C4), and the Kelley–Meka/Bloom–Sisask versions (C1, C2). These feed C1's valley numbers (CO-C-111–113).
- **k = 3 lower bounds and constructions** (`R_k3-lower_digest.md`): EHPS, 555tery and Strjker constants (C5), note 24's families and the GGK Theorem 4.18 error (CO-C-024, -025, -099, -106).
- **k ≥ 4 and the ratio question** (`R_k4plus-ratio-sources_digest.md`): r_k/r_{k+1} data (CO-C-061) and the k = 4 product exponent 0.7221 (CO-C-109).
- **Meaning and asymptotic existence** (`R_meaning-asymptotic_digest.md`): Prop C (slow variation) and Prop G = the BLS/MOR telescoping (C18; CO-C-193, -194). Also "no finite table decides the asymptotic" (CO-C-092).
- **Formalization and AI** (`R_formal-ai_digest.md`): Ergezer's Lean targets (CO-C-036), 142.lean (CO-C-142), OpenAI family 159 (CO-C-141), AI sweeps (CO-C-135–140).
- **Analogues and connections** (`R_analogues-connections_digest.md`): cap sets (CO-C-122–127), van der Waerden numbers (CO-C-128), the cyclic analogue (CO-C-129).
- **Cross-model maps** (`XM_neon.md`, `XM_codex-astra.md`, `XM_glm-a.md`, `XM_glm-b.md`, `XM_post-snapshot-delta.md`): the 8/27 plateau, delta_3(27), N03 vs AS18, GLM D15, and the Grok seat lab (CO-G-012).

## 9. What nobody checked

- Cariboni's values above N = 186, and anything above N = 152 (k = 3), 109 (k = 4) and 107 (k = 5) by any independent recomputation. k = 6 was not recomputed at all.
- Ergezer's DRAT/LRAT proofs and logs; whether HiGHS's 25 closures are exact.
- The 875/2774 argument; the other teams' 8/27 certificate (note 27 pending); SCALE_COMPARISON's log-density theorem; 14 of the 24 orbit classifications.
- The rendered page of Raff's thesis; the R–Z Maple package; b066369 entries 23–35; OEIS for the I_5 list and for the new 4-AP/5-AP maximum-set counts.
- Wroblewski's "Theorem n" records (e.g. a(47) ≤ 239, a(1024) ≤ 25958); Lu's and LaVerdi's cap-set certificates; X-evolve's admissible set.
- The Kelley–Meka, Bloom–Sisask, LSS, Gowers and Green–Tao constants and the O'Bryant prefactor used in C1 (taken from memory).
- The AlphaEvolve white paper and repository; PatternBoost itself; whether Tsoukalas et al.'s 44 OEIS conjectures touch A003002, A065825 or A262347.
- GGK's JCSS text; Sharma, Wagstaff, Rubin and Shao et al.; the 1936 Erdős–Turán table; Knuth's TAOCP problem; the Grok seat's DRUP runs.
- An end-to-end replay of any C1 or C2 result by a different model family or a human (00 §(b), §(d)).
