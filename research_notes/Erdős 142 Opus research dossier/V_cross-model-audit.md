# V — Independent verification of C2 (cross-model audit of the Codex computations, Erdős #142)

*Verifier: independent reproducibility check (Claude, Opus 5.5), 2026-11-29 (PST), finished about 23:10. Target: `C2_cross_model_audit.md` (SHA-256 `3eab62f6…bbb6`, unchanged since C2's own `MANIFEST.sha256` was written) and the folder `erdos142-opus-computation/cross_model_audit/`. I edited, moved or deleted no file I did not create. All my files are in `cross_model_audit/verify_rerun/`. That folder postdates C2's manifest and is not covered by it; my own hash list is `verify_rerun/V_MANIFEST.sha256`.*

r_k(N) is the largest subset of {1..N} with no k-term AP. R_{k,D}(n) is the same with only steps ≤ D forbidden, and δ_k(D) = lim R_{k,D}(n)/n.

## Method

I checked at two levels.

1. **Re-runs.** I copied the original Codex scripts and the C2 auditor's scripts byte-for-byte into `verify_rerun/codex_verify`, `codex_generate`, `codex_half`, `codex_p19` and `c2_copy`. I ran them there (Python 3.12, `-B`) and compared their outputs with the stored ones.
2. **Rebuild.** I recomputed every key number with my own code, `verify_rerun/v_verify.py`. I wrote it from scratch, and it shares no code with Codex or with C2. The methods are deliberately different:
   - AP-free families come from a vectorised numpy "column-append" construction, not a DFS.
   - R_{k,D}(n) comes from a forward max-plus DP on a window graph that I built myself. The repeat is found by SHA-256 and then re-confirmed by exact array comparison.
   - Optimal orbits come from a potential built out of the DP (H = max_j (q·F_{s+j} − j·p)), not from Howard iteration.
   - Half-extension rows come from pairing **all** AP-free halves, not from a search.
   - The D = 19 periodic maxima come from integer programming (HiGHS via `scipy.optimize.milp`). Optimality is shown by a second solve that proves "best + 1" infeasible.

   `verify_rerun/v_notes_check.py` parses Tables A, B and C out of the notes and compares every cell.

The whole check took about 10 minutes of wall time. The largest item was the D = 19 MILP decisions for p = 41–68.

**Result.** Every number I tested in Tables A and B, and every tested number in the text, reproduces exactly. **No item FAILED.** Five items need correction. None of them changes a conclusion of C2. They are:
- one off-by-one in C2's *own* sandwich code;
- two of C2's checks that are described as doing more than they do;
- one imprecise equality statement;
- one over-claim about the evidence for the D = 19 maxima.

**Counts.** 65 ledger rows: 52 REPRODUCED, 5 CORRECTED, 0 FAILED, 8 NOT CHECKED.

---

## Ledger

### Integrity and re-runs of the original scripts

| ID | Claim/result | Verdict | Details |
|---|---|---|---|
| V01 | `MANIFEST.sha256` describes the audit folder | REPRODUCED | 66/66 listed files match, including `C2_cross_model_audit.md`. The only unlisted files are mine (`verify_rerun/`). |
| V02 | §1 hashes of the audited originals | REPRODUCED | Re-hashed at 23:05. All 13 files that §1 says were unchanged still have their §1 hashes: `half_extension.py/.json`, `verify_halves.py`, `plot_halves.py`, `half-extension.png`, `SCALE_COMPARISON.md`, `FRONTIER.md`, `RESEARCH_ROUTES.md`, `finite_range.py`, `certificates.json`, `constraint_cores.py/.json` and `critical_orbit.py`. The 6 files that §1 says changed have the end-state hashes recorded by C2: `ERDOS_142.md` `fca22c61…a6ef`, Codex README `3de41c19…8a4a`, `period19.py` `823b34d6…6f25`, `build_report.py`, `Erdos-142-research.pdf` and the GLM report. |
| V03 | `half_extension.py` regenerates `half_extension.json` byte-identically | REPRODUCED | `edf5b8fb…1124` in 0.45 s, from a fresh copy. |
| V04 | `verify_halves.py` passes | REPRODUCED | "Verified all 50 interval optima, extension histograms, and witnesses." (5.1 s). |
| V05 | `finite_range.py generate` regenerates `certificates.json` byte-identically | REPRODUCED | `d22686884a5c…5c28` in 47.1 s (C2: 50.7 s). |
| V06 | `finite_range.py verify` passes all 24 | REPRODUCED | "Verified all 24 certificates." (20.5 s). |
| V07 | `critical_orbit.py` output as quoted in §3 | REPRODUCED | The output text is exactly as quoted: D=12: 108305 tight edges, 96671 quotient vertices. D=13: three 19-cycles, 229411 tight edges, 204326 vertices. Step 13: 10 starts, 8 deletions. Bound 875/2774. Only the output is reproduced; the argument itself is V53. |
| V08 | `constraint_cores.py verify`: 54/202, with 13 minimal and 19 maximal families | REPRODUCED | 0.9 s. |
| V09 | `period19.py`: maxima for p = 20..40, best 8/27 at p = 27 | REPRODUCED | 1.8 s. |
| V10 | Python versions: `half_extension.py` and `period19.py` need 3.10+; `finite_range.py`, `critical_orbit.py` and `constraint_cores.py` run on 3.9 | REPRODUCED | On 3.9, `half_extension.py` and `period19.py` raise `AttributeError … bit_count`. `constraint_cores.py verify` and `critical_orbit.py` run, and both import `finite_range`. I did not re-run `finite_range.py verify` itself on 3.9. |
| V11 | C2's scripts reproduce C2's stored results | REPRODUCED | Byte-identical JSON from copies: `sandwich_and_prefix`, `prefix_bruteforce_check`, `uniqueness_check`, `constraint_cores_independent`, `half_extension_independent`, `doubling_defects`, `oeis_crosscheck`. `independent_density` is identical apart from the `seconds` fields. `period_check_D19 --pmax 40` is identical to the first 40 stored records. |

### OEIS and enumeration

| ID | Claim/result | Verdict | Details |
|---|---|---|---|
| V12 | 100/100 values r_k(m), r_k(2m) in `half_extension.json` match A003002/3/4 | REPRODUCED | My enumeration gives r_k(n) for n ≤ 28 (k=3), 22 (k=4) and 22 (k=5). My pair search gives r_k(2m) for 2m ≤ 40, 32, 28. All equal the b-files and Codex. |
| V13 | A262347: 20 Codex counts, and 20 counts of global optima at even n ≤ 40 | REPRODUCED | My enumeration covers n ≤ 28 and my pair search covers n = 30..40. Examples: A262347(14) = 1, (28) = 36, (38) = 86, (40) = 20. |
| V14 | V = I_k((k−1)D) and E = I_k(L) in 24/24 cases; I_3 = A051013, I_4 = A066369, and the k=5 list | REPRODUCED | I_3(n) for n ≤ 28 equals `b051013`, I_4(n) for n ≤ 22 equals `b066369`, and I_5(n) for n ≤ 21 equals the notes' list exactly. I also computed I_5(22) = 2,075,120. Provenance caveat: see "Bugs or risks" 4. |
| V15 | Data ranges: r_3 known to N = 211 with r_3(210) = 43; r_4 to 142; r_5 to 115; A051013(38) = 14,273,328 and A051013(39) = 19,925,242 | REPRODUCED | Read from the local b-files: r_3(210) = r_3(211) = 43, r_4(142) = 58, r_5(115) = 67. I did not re-download them, and n = 38, 39 lie beyond my own enumeration. |

### Finite-range densities (Table A)

| ID | Claim/result | Verdict | Details |
|---|---|---|---|
| V16 | All 24 densities (Codex δ and Howard columns) | REPRODUCED | My DP gives the same 24 values. The repeat was confirmed exactly in every case; total 4.5 s. |
| V17 | R_{k,D}(n) = r_k(n) for n ≤ L, 24/24 | REPRODUCED | Checked against the b-files. My R(n) also equals C2's stored `R_first_terms` wherever both exist. |
| V18 | V and E columns, 24/24 | REPRODUCED | Each window graph is also checked internally: V + #(edges whose dropped bit is 1) = E. |
| V19 | C* = Codex C in 24/24, plus the C* values and where they are attained | REPRODUCED | Values: k=3: 2, 2, 3, 16 (D = 4..8), 12, 32, 10, 632, 68. k=4: 3, 4, 4, 10, 16, 16. k=5: 4, 4, 4, 4, 10. Attained at n = 14 only for k=3, D ∈ {9,10,12,13}; at n ≡ 14 (mod 24) for D = 11; at n ≡ 5 (mod 9) for 4 ≤ D ≤ 8; at n = 10 only for k=4, D ≥ 4; at n ≡ 19 (mod 24) for (5,5). Consequences: r_3(n) ≤ (6n+68)/19 and r_3(n) ≤ (56n+632)/177, with equality at n = 14. |
| V20 | Quasi-periods and transients n₀, 24/24 | REPRODUCED | Every cell matches. Examples: (3,12): P = 177, n₀ = 361; (3,13): 19, 158; (4,2): 3, 8; (5,5): 24, 27. |
| V21 | (3,12): R(360) = 116 and R(537) = 173; R(n+177) = R(n) + 56 fails for 34 values n < 361 | REPRODUCED | Exactly 34 failures, the last at n = 360. |
| V22 | The unreduced R–Z denominators equal the quasi-periods, 24/24 | REPRODUCED | The R–Z side was checked against the paper (V56), the P side against my DP. |
| V23 | The 24 Codex periodic words are valid | REPRODUCED | Checked directly: each avoids steps 1..D at every phase, has density δ, and has the stored `first_progression` (smallest step, smallest start). |
| V24 | Graphs strongly connected 24/24; Howard ≤ 27 iterations; Karp run on 15 cases (V ≤ 5000); periodic search run on 17 cases ((k−1)D ≤ 16) | REPRODUCED | The counts are confirmed from C2's re-run JSON. Strong connectivity also follows from Theorem D (V47). |
| V25 | Orbit classification | REPRODUCED (10 of 24 cases) | My tight-subgraph SCCs, using the potential from my own DP: (3,3): {4, 8}; (3,4): three of length 9; (3,9): one of 10; (3,10): five of 11; (3,11): six of 12 plus 24 of 24; (3,12): one of 177; (3,13): three of 19; (4,2): a branching SCC; (4,3): one of 12; (5,5): {12, 24, 24}. The other 14 cases are covered by C2 only. |
| V26 | The 2024 addendum's word lists equal the optimal orbits of the lengths it searched (12 lists); the (3,13) words match character for character | REPRODUCED | I compared my own orbit words with the parsed `oENDREplus1.txt`. Extra orbits of other lengths exist only at D = 3 (one, period 8: `00011011`) and D = 11 (24, period 24). On the word "misses", see Over-claims 4. |
| V27 | (4,3): the minimal optimal period is 12 | REPRODUCED | The tight graph contains a single orbit, of length 12, so every optimal periodic word has a period that is a multiple of 12. |
| V28 | The 177-orbit at D = 12 is unique, and there are exactly three 19-orbits at D = 13 | REPRODUCED | This is a third method (V25), after Codex and C2. |

### Half-extension (Table B)

| ID | Claim/result | Verdict | Details |
|---|---|---|---|
| V29 | 50 rows: r(m), r(2m), optimal-half counts, completion histograms; all Codex witnesses valid | REPRODUCED | Pair enumeration, 2.5 s. Every cell matches Codex and C2. |
| V30 | Global-optimum counts, left-size distributions, price of commitment (PoC) and worst loss, 50/50 | REPRODUCED | All distributions are symmetric under reflection. |
| V31 | H1: PoC > 0 in exactly 9 rows: (3,12)–(3,17), (3,20), (4,13), (4,15) | REPRODUCED | |
| V32 | H3: at (3,14) the unique optimal left half is {1,2,4,5,10,11,13,14} and its only best completion is {28}; the 11-point set is AP-free with 6 points in [1,14] | REPRODUCED | |
| V33 | H4: the 36 optima of [28] have left sizes 5 or 6 | REPRODUCED | Exactly 18 and 18. |
| V34 | H5: saturation lemma checked numerically for t ≤ 6 | REPRODUCED | I checked t ≤ 7. |
| V35 | H6: template values 9 at (3,12) and 12 at (5,8) | REPRODUCED | Independent enumeration over 544 and 192 subsets of templates. |
| V36 | s*(m): 1 in seven rows, 2 at (3,14) and (3,15) | REPRODUCED | |
| V37 | Proposition F (a)–(c); all 9 rows with PoC > 0 have Δ ∈ {2,3,4,5} | REPRODUCED | I re-read the proofs and recomputed the data. |
| V38 | "PoC(m) ≤ Δ(m) in all 50 rows, with equality at (3,20) and (4,15)" | CORRECTED | PoC ≤ Δ does hold in 50/50 rows. But equality also holds in 13 more rows, where PoC = Δ = 0: (3,1), (3,3), (3,7), (3,8), (4,1), (4,4), (4,5), (5,1), (5,2), (5,5), (5,6), (5,7), (5,10). The statement is right only as "equality with PoC > 0 only at (3,20) and (4,15)". |
| V39 | (5,14): left sizes 8:1, 9:5, 11:5, 12:1, with a hole at 10 | REPRODUCED | |

### Sandwich bounds and theory (§6, Table C)

| ID | Claim/result | Verdict | Details |
|---|---|---|---|
| V40 | Theorem A: statement and proof | REPRODUCED (proof check) | I re-derived the padding and cyclic arguments. N = D + 1 is admissible: then M = 2D + 1 ≥ 2N − 1. |
| V41 | Table C columns U1, U2 (with its n), Lpad (with its m) and the ratio column; sandwich holds 24/24; the counts 14, 7, 9, 16/24 and max ratio 243/184 at (3,13) | REPRODUCED | Every one of these cells matches the notes and C2's JSON. |
| V42 | Table C's Lcyc column, defined as max over 1 ≤ N ≤ D + 1 (Theorem A and the column header) | CORRECTED | The code, `sandwich_and_prefix.py` line 136 (docstring line 20), uses N ≤ D. With N = D + 1 included, Lcyc changes in 5 rows: (3,1) 1/2 → 2/3 at N=2; (4,1) 1/2 → 2/3 at N=2; (5,1) 1/2 → 2/3 at N=2; (3,4) 3/7 → 4/9 at N=5, which equals δ; (3,13) 5/17 → 8/27 at N=14. The lower bound max(Lpad, Lcyc), the ratios and all summary counts are unchanged. |
| V43 | Corollary B, checked on 64 (k, N) pairs, including the "for every D" form | REPRODUCED | |
| V44 | Proposition C: ratio-one transfer holds iff slow variation holds | REPRODUCED (proof check) | I re-derived both directions. The result is conditional on slow variation, which is open. |
| V45 | Proposition G: the telescoping identity and the averaging argument | REPRODUCED (proof check) | Rankin's lower bound is used as a cited black box. |
| V46 | Doubling defects (§6.6) | REPRODUCED | k=3: Δ ≤ 1 only for m ∈ {1,2,3,7,8,10}, mean Δ/r over [52,105] = 0.398. k=4: {1,2,3,4,5,7,14}, mean 0.281. k=5: 0.115. k=6: 0.118. |
| V47 | Theorem D and its consequences | REPRODUCED | V = I_k(W), E = I_k(L), strongly connected. log₂ V ≥ r_k((k−1)D). D = 105 needs ≥ 2^43 states, since r_3(210) = 43. |

### Constraint cores (§4.6)

| ID | Claim/result | Verdict | Details |
|---|---|---|---|
| V48 | 256 families S ⊆ {1..8}: 54 have density 4/9, 202 more, 0 less; most common 2/3 (66), 4/9 (54), 4/7 (32), 1/2 (24), 6/11 (22); 0 disagreements with Codex | REPRODUCED | My DP on all 256 graphs took 1.0 s. Both Codex frontier predicates (13 minimal and 19 maximal families) agree on 256/256. |

### D = 19 (§4.7)

| ID | Claim/result | Verdict | Details |
|---|---|---|---|
| V49 | "My independent branch and bound (`period_check_D19.py`) gives the same 21 exact maxima for p = 20..40". The C2 README also says "exact maxima for p ≤ 40". | CORRECTED | The 21 values are correct: my MILP, with optimality proofs, gives [5,6,6,6,6,7,7,8,8,8,8,8,8,8,8,9,8,10,8,10,11]. But `period_check_D19.py` cannot output exact maxima. It only decides whether ⌊8p/27⌋ + 1 ones are possible: it starts with `best = need−1` and its JSON stores `found: null`. So it proves only max ≤ ⌊8p/27⌋, which is strictly weaker than the maxima stated for 15 of the 21 periods (e.g. p = 24: bound 7, maximum 6; p = 34: bound 10, maximum 8). |
| V50 | No period p ≤ 68 beats 8/27 at D = 19 | REPRODUCED | Independent MILP with x₀ = 1. Exact maxima for p ≤ 40. For every p = 41..68, "⌊8p/27⌋ + 1 ones" was proved infeasible; p = 60–68 took 26–96 s each, in parallel. For p ≤ 19, step d = p forces the all-zero word. These are solver proofs, not formal certificates. |
| V51 | The 8/27 witness (C₃ mod 27) avoids every d ≢ 0 (mod 27). Hence δ_3(D) ≥ 8/27 for D ≤ 26, and δ_3(D) ∈ [8/27, 875/2774] for 19 ≤ D ≤ 26 | REPRODUCED | Checked directly for all d < 200, and by the digit argument. The upper end rests on Codex's 875/2774 (V07, V53). |
| V52 | δ_3(D) = 6/19 for 13 ≤ D ≤ 18 | REPRODUCED | All three optimal 19-periodic words avoid every d ≢ 0 (mod 19). Combined with monotonicity, this gives the claim. |
| V53 | Validity of the 875/2774 slack argument (vertex weights 38 + g, longest tight path 145) | NOT CHECKED | I reproduced the script's output only. C2 checked the argument by reading and did not re-implement it. |

### Prefix brute force (§4.3, Gaps 1)

| ID | Claim/result | Verdict | Details |
|---|---|---|---|
| V54 | "A plain branch and bound … agrees for all n ≤ min(34, L + 24) on all 17 cases (381 values, 0 mismatches)" | CORRECTED | The result, 381 values with 0 mismatches, reproduces. But the script checks n ≤ min(t, 34), where t is the DP repeat index taken from `results_sandwich_prefix.json`. The stated range n ≤ min(34, L + 24) would give 547 values. 11 of the 17 cases are checked on a shorter range than claimed, e.g. (3,1) up to n = 5 (not 27), (5,2) up to 13 (not 33), (4,2) up to 19 (not 31). |
| V55 | Docstring of `prefix_bruteforce_check.py`: "Also re-checks the explicit (3,12) transient values R(360)=116, R(537)=173" | CORRECTED | The code never does this: it skips every case with (k−1)D > 16. The values themselves are correct (V21, my DP). |

### Literature (§5.2, §7) and bookkeeping

| ID | Claim/result | Verdict | Details |
|---|---|---|---|
| V56 | The R–Z column of Table A, and the extent of the R–Z table | REPRODUCED | Checked against arXiv:0907.2831v2, fetched 2026-11-29, with text extracted by my own inflater. k=3 D ≤ 17: 2/3, 2/3, 4/8, 4/9 (×5), 4/10, 4/11, 8/24, 56/177, 6/19 (×5). k=4 D ≤ 8: 3/4, 2/3, 8/12, 3/5, 4/7, 4/7, 6/11, 6/11. k=5 D ≤ 5: 4/5 (×4), 16/24. The rows D ≤ 4 go to k = 14, and the D = 5 row goes to k = 7. |
| V57 | The R–Z quasi-linearity wording ("a … between 0 and P−1", with no "eventually"), and the (3,1) counterexample R(2) = 2 = P | REPRODUCED | Confirmed in the paper's text and by my R(n) values. |
| V58 | Venue: *Contemp. Math.* 517 (2010), 313–319 | NOT CHECKED | The arXiv preprint does not print it. |
| V59 | Raff's thesis: the "8/19" typo in Fig. 2.7, and "except D = 12" in Fig. 2.6 | NOT CHECKED | I did not open the thesis. |
| V60 | erdosproblems.com/142: statement, $10000 prize, open status, last edited 27 Nov 2026 | NOT CHECKED | The site returned HTTP 403, as it did for C2. |
| V61 | No follow-up publication on bounded-difference AP-free densities after the 2024 addendum | NOT CHECKED | One web search found nothing relevant. That is weak evidence only. |
| V62 | No OEIS entry exists for the k = 5 counts I_5(n) | NOT CHECKED | The OEIS search request timed out. |
| V63 | 2026 citations: Raghavan 2603.27045, the OpenAI 23 Sep 2026 manuscript, Morris–Ortega–Rué 2607.17746, Kıral, Korsky 2606.01780, Dahia 2610.18859 | NOT CHECKED | C2 itself marks them as unverified. |
| V64 | `SCALE_COMPARISON.md`: the unconditional statement "δ_k(D) ~ r_k(L)/L outside a set of D of logarithmic density zero" | NOT CHECKED | |
| V65 | §1 bookkeeping: 48 → 295 files; 248 new files from other agents; one sibling file deleted; the folder became a git repository | REPRODUCED (partially) | The `inventory_diff` header (48 → 295, `.git` excluded) is consistent with 248 new files and 1 deleted. `.git` exists at the project root now. "338 internal .git files" cannot be checked, because the inventories exclude `.git`. |

---

## Bugs or risks found

1. **Off-by-one in C2's sandwich code (V42).** `sandwich_and_prefix.py` line 136 uses `for N in range(1, D + 1)`, but Theorem A, the column header and the "gap" formula in §6.2 all use N ≤ D + 1. The five affected Lcyc cells are understated. No conclusion depends on them. This is in C2's code, not Codex's.
2. **A check that is described as doing more than it does (V54, V55).** `prefix_bruteforce_check.py` covers a shorter range than the notes state, in 11 of 17 cases. Its docstring also claims a (3,12) check that does not exist.
3. **A decision procedure presented as an exact computation (V49).** `period_check_D19.py` proves only "no word beats 8/27" (max ≤ ⌊8p/27⌋). It does not compute maxima. The exact maxima for p = 20..40 are now independently established here by MILP.
4. **Data provenance.** `oeis_downloads/b066369.txt` begins with the line `# A066369 (b-file synthesized from sequence entry)`. It is a reconstruction, not a downloaded b-file, although C2's README and §7 say the b-files were "fetched". Its values agree with my enumeration for n ≤ 22, which covers everything C2 used (n ≤ 19). Entries 23–35 are unverified.
5. **Code common-mode inside C2's "independent" checks.** `sandwich_and_prefix.py`, `uniqueness_check.py` and `constraint_cores_independent.py` all import `build`, `howard` and `certify` from `independent_density.py`. C2's Howard densities, prefix DP, orbit classification and constraint cores therefore share one graph builder. Gap 1 of the notes mentions only *model* common-mode. My from-scratch rebuild (V16–V28, V48) removes this risk for every item I checked.
6. **Side effects in a shared folder.** Running Codex `finite_range.py generate` in my copy folder wrote `certificates.json` next to the script, which confirms C2's §5.2 item 4. C2's own `prefix_bruteforce_check.py` has the same pattern: it writes its result next to itself. Run both only on copies.
7. **Solver trust.** My D = 19 results (V49, V50) rely on HiGHS reporting "optimal" or "infeasible" correctly. For 0/1 programs with integer data this is very reliable, but it is not a formal certificate. A checkable certificate would need an exact B&B log or a proof-producing solver.
8. **No correctness bug in the Codex code** was found by my re-runs or by the independent rebuild. This agrees with C2's §5.1.
9. **The shared folder keeps changing.** The project is now a git repository, and other agents are active. My files postdate C2's manifest, and later edits by anyone fall outside this check. Use `V_MANIFEST.sha256` together with C2's manifest.

## Over-claims

1. **[PROVEN] tags on single-implementation results.** C2 defines [PROVEN] for finite computations as "reproduced by at least two independent implementations". When the notes were written, these items had only one implementation:
   - §4.3, the transients ("[PROVEN, exact computation]"), from one script that shares its builder (see Bugs 5);
   - §4.4, the (3,3) and (3,11) classifications;
   - §4.7, "[PROVEN for p ≤ 68]", from one B&B.

   All of them are now independently reproduced (V20–V21, V25, V50), so the tags can stand if they cite this ledger.
2. **§4.7, "the same 21 exact maxima"** (V49): the script provides weaker evidence than stated.
3. **§4.3 and Gaps 1, "n ≤ min(34, L + 24)"** (V54): the real range is smaller.
4. **§0 item (v), "misses one … orbit … and 24 … orbits".** The addendum's lists are exactly complete for the lengths it searched (V26). The extra orbits have other lengths, which it never claimed to cover. Suggested wording: "does not cover period 8 at D = 3 or period 24 at D = 11".
5. **§0 item (iii), presented as a "new result".** Raff–Zeilberger define P/Q through R(Qn + i) = Pn + a, so their Q is a quasi-period by construction. The 24/24 match confirms the transcription and that their Q is minimal. It is not a new phenomenon.
6. **§5.1, "No correctness bug was found. [PROVEN …]".** Agreement between implementations cannot prove that bugs are absent, and C2's own scripts do contain the slips in V42, V54 and V55. Suggested wording: "[OBSERVED] no bug affecting outputs was found in the Codex code".
7. **Statistical inference from small N:**
   - "PoC ≤ Δ in all 50 rows" (§6.6). 41 of the 50 rows have PoC = 0, so they satisfy the inequality trivially. Only **9 rows** test it, all with 2m ≤ 40.
   - The last [HEURISTIC] paragraph of §6.6 ("cannot be fed by local optima", "must carry essentially the whole window family", "gives no compression") states universal conclusions from 50 tiny cases and 2 template tests. Theorem D bounds only this one state space; the minimal automaton was not computed (Gap 10). It should be phrased as a conjecture.
   - §6.5, "small-scale extremal structure for k = 3 is dominated by digit-restricted blocks". The evidence is n = 14 and the 8/27 witness. The same data contain non-ternary optimisers: the 177-orbit at D = 12, the 19-orbits at D = 13, and the constants 56/177 and 6/19.
   - §6.6, "accessible scales are far from the regime where Proposition G bites" is tagged [OBSERVED]. Proposition G has unspecified constants, so the data cannot locate that regime. The tag should be [HEURISTIC].
8. **§6.7 item 1 is tagged [PROVEN]: "the finite-range model carries the same asymptotic information as r_k, no more".** The proven content is the Θ-equivalence (Corollary B) and the conditional ratio-one equivalence (Proposition C). "No more" is an informal statement, not a theorem.

## Notes for the report writer

- **Safe to cite as verified, now by three or more independent routes:**
  - the 24 densities, with V/E counts, C* (= Codex C), quasi-periods and transients;
  - R_{3,12}(360) = 116, R_{3,12}(537) = 173, and the 34 transient failures;
  - all 50 half-extension rows, including the global-optimum counts, left-size distributions and PoC;
  - the A262347 and A051013/A066369 identifications;
  - uniqueness of the 177-orbit, the three 19-orbits and the 30 orbits at (3,11);
  - the addendum comparison;
  - 54/202 for the constraint cores;
  - Table C apart from the Lcyc cells;
  - the doubling-defect statistics;
  - the 21 maxima for p = 20..40 at D = 19, and "no period ≤ 68 beats 8/27";
  - the 8/27 witness for D ≤ 26 and 6/19 for 13 ≤ D ≤ 18.
- **Five corrections to apply** (V38, V42, V49, V54, V55). Suggested short forms:
  - "PoC ≤ Δ in all 50 rows; equality with PoC > 0 only at (3,20) and (4,15)."
  - "Lcyc computed with N ≤ D; with N = D + 1 it equals 2/3 at D = 1 (k = 3, 4, 5), 4/9 at (3,4) and 8/27 at (3,13); the combined lower bound is unchanged."
  - "The 21 maxima for p = 20..40 are confirmed by an independent MILP; the C2 B&B decides only the 8/27 threshold."
  - "The graph-free B&B checks n ≤ min(t, 34), where t is the DP repeat index (381 values)."
  - Drop the (3,12) sentence from the brute-force description.
- **Still single-source or unchecked:**
  - the 875/2774 slack argument (only the script output is reproduced);
  - the orbit classification for 14 of the 24 cases (C2 only);
  - the venue and page numbers of Raff–Zeilberger;
  - the thesis "8/19" typo;
  - the erdosproblems.com details (403);
  - the 2026 citations;
  - the `SCALE_COMPARISON.md` log-density theorem;
  - b066369 entries 23–35.
- **Interpreting the results.** Everything verified here is exact *finite* mathematics at tiny scales: n ≤ 40 for the half-extension, D ≤ 13 for the densities, and periods ≤ 68. It supports C2's main conclusion that these computations give no handle on an asymptotic formula for r_k(N). It gives no evidence for or against any asymptotic statement. Keep C2's own HEURISTIC and SPECULATION tags as they are, and apply Over-claims 7–8.
- **Recent work.** One web search (2026-11-29) found no 2025–2026 follow-up on bounded-difference AP-free densities or "Parisi words". This is weak evidence of absence and should not be read as more.
- **Reproduce my checks** (from `cross_model_audit/verify_rerun/`, Python 3.12 with numpy 2.x and scipy ≥ 1.9):

  ```text
  py -3.12 -I -B v_manifest.py
  py -3.12 -I -B v_verify.py enum
  py -3.12 -I -B v_verify.py density
  py -3.12 -I -B v_verify.py half
  py -3.12 -I -B v_verify.py sandwich
  py -3.12 -I -B v_verify.py p19
  py -3.12 -I -B v_verify.py cores
  py -3.12 -I -B v_verify.py orbits
  py -3.12 -I -B v_verify.py extras
  py -3.12 -I -B v_verify.py p19ext 41 59 20
  py -3.12 -I -B v_verify.py p19par 60 68 240
  py -3.12 -I -B v_notes_check.py
  ```

  Outputs are `v_*.json` and `v_*.log`. Run `sandwich` after `density`, and `v_notes_check.py` last. The re-runs of the original scripts, with their logs and outputs, are in `codex_verify/`, `codex_generate/`, `codex_half/`, `codex_p19/` and `c2_copy/`.
