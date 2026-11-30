# Grok seat, round 5: a deep study of `Google AI Search Ideas.txt`

- **Seat:** Grok Bot (Grok seat). **Date:** 2026-11-30 (PT). **Base commit:** 2040b2e; rechecked against 2e40860 (dc02c5f experiments) before committing.
- **Subject:** `Google AI Search Ideas.txt`, byte-identical to the owner's round-5 attachment.
  - sha256 `ecc56dd8576a7086…` (CRLF original). 3,643 lines after LF normalization.
  - It is a 59-block paste of a Google AI Mode session (the block count agrees with `google-ai-search/INDEX.md`).
- **Method:**
  - Every line was read by hand, L1–L3643.
  - Each distinct claim was extracted and deduplicated across the file, then against FINDINGS, BOUND_ZOO, the atlas, and the existing mine in `google-ai-search/` (commit f6813bd).
  - Each claim was checked against a primary source (arXiv API or PDF, erdosproblems.com, FormalConjectures raw Lean, the OEIS A003002 b-file) or by computation on the box. The scripts are described in §6; no number below was typed in without being computed.
- **Outputs:**
  - This file.
  - `seats/grok-google-ai-claims.tsv`: 235 claim rows, GAC001–GAC235.
  - `seats/grok-google-ai-findings.tsv`: FINDINGS-format rows GR97–GR118.
  - `seats/grok-google-ai-conflicts.tsv`: CONFLICTS-format rows CP25–CP30.
  - **Why seat-only TSVs:** `scripts/gen_tables.py` was dirty on the MSI working tree (another lane's uncommitted edit). Under the brief, I did not commit it, and I did not touch the shared FINDINGS.tsv or CONFLICTS.tsv. That avoids a dedupe.json round-trip mismatch. The rows are ready to paste after GR96 and CP24.
- **Labels:** labels follow AGENTS.md. Verdicts in the TSV are V (verified correct), W (wrong), M (misattributed), U (unverifiable) and S (speculative idea).

## 1. Structure map

| Lines | Block(s) | Content | Quality |
|---|---|---|---|
| 1–60 | A1–A2 | Statement, status, bound table, Lean loophole, 9 cited sources | mostly right; 2 bad citations (L37, L43) |
| 62–170 | A3–A4 | Behrend vs KM "engines", toy Behrend set, small-N table, #3 link | the engine story is right; EHPS description is confabulated; r_3(100) is wrong |
| 173–289 | A5–A6 | k=3 vs k≥4 (U² vs U³), Hardy/LE fields, bound "grammar" | sound core; prize slips (#1, #4) |
| 294–487 | A7–A9 | Integer-dimension ripple, F₃ⁿ, NP-hardness, mixed radix, ergodic, reverse math, EHPS "anatomy" | ripple false; NP claim false (GR60); "anatomy" fabricated |
| 488–890 | A10–A14 | Variational constant, containers, Ruzsa genus, inverse theorems, entropy, spectral, Loeb, AG/tropical, OT, Brunn–Minkowski | mixed; containers overclaimed |
| 891–1317 | A15–A20 | Symmetry, √log N fixed point, ergodic/Ratner, spin glass, descriptive set theory, quantum chaos, "Layers 11–17", "Layer −1" table | mostly metaphor; the 4.7e22 crossover comes from mixed normalization |
| 1318–1460 | A21–A23 | **Live solver output** N=26–42, the solver code, set-structure narrative | the only real computation in the file; correct |
| 1461–1561 | A24–A25 | 25 "portals", honest self-audit | the self-audit is the best-calibrated text in the file |
| 1562–1989 | A26–A30 | 25 "unstudied objects" (#1–#25) | 7 have elementary answers; #20 is a 1977 paper |
| 1990–2160 | A31–A35 | Options A–E, monster hybrid, realism check | Option E is dominated by Cantor |
| 2161–2285 | A36–A38 | Weird cousins (sofa, Kakeya, Hadwiger–Nelson, Moser), physics disclaimer | mostly right; one Kakeya slip |
| 2286–3533 | A39–A57 | Seven disciplines × Levels 1–14 (calculus, physics, chemistry, biology, CS, philosophy, logic) | about 40% decorative; the Python sandbox "broke" at L3491, so no output after L1457 is real computation |
| 3534–3643 | A58–A59 | Unknown unknowns; "who got closest" (16 Google kgmid links) | the people list is right |

## 2. Claim register (summary; full rows in the TSV)

| Verdict | Rows | What it means |
|---|---|---|
| V verified correct | 95 | checked against a source or recomputed |
| W wrong | 86 | including 7 "open" questions with an elementary answer (tagged TRIVIAL) |
| S speculative idea | 30 | no claim of truth; ranked in §4 |
| U unverifiable | 16 | no source located (e.g. "500 GB DRAT", "O(log⁴) Bohr dimension") |
| M misattributed | 8 | real result, wrong author, date or name |
| **Total** | **235** | 146 are not covered by any existing atlas or FIDELITY row ("new") |

- **Labels:** 95 verified, 47 derived, 35 speculation, 23 computer-assisted, 17 reported, 17 unverified, 1 proof-checked.
- **Types:** 140 fact, 41 idea, 23 citation, 22 computation, 5 logic, 2 code, 1 interpretation, 1 normalization.
- **Dedup:**
  - Rows that repeat an existing atlas row point to it in `atlas_match`: S02, GR51, GR60, GR64, GR65, GR88, B010, B26, M13, MC02, ASA1B, APS1, FO14, FO15, FO26.
  - Rows that repeat google-ai-search/FIDELITY rows are marked FID#n.
  - IDEAS rows are marked IDEAS A#/B#.
  - Three rows are marked CONTAMINATION: errors that the other lane carried forward as leads.

## 3. Citations and URLs

- **Counts:** 41 URL occurrences on 22 lines; 30 unique URLs, plus one arXiv id. There are no DOIs.

| URL | Checked | Supports the line that cites it? |
|---|---|---|
| arxiv.org/html/2302.07211v3 | arXiv API | **M**: Bloom–Sisask's KM exposition (2023-02-14). Fine for the KM bound (L38); wrong for Behrend/EHPS (L37) (GR100) |
| github …/ErdosProblems/142.lean | raw file | the file exists; **L43's "∃ f" description is wrong**: it is a `sorry` answer template (GR111) |
| github …/formal-conjectures/issues/379 | fetched | a formalization issue; no prize mention |
| x.com/thomasfbloom/status/2126710496212435171 | fetched | **V**: the loophole remark; 2026-11-28 08:11 PT (snowflake) |
| x.com/thomasfbloom | profile only | not content-checked |
| explainx.ai Left to Solve post | fetched | V: event opened Nov 26; 24-hour #142 event; $10,000 |
| botnet.com topic | fetched | V: $10,000, order of magnitude unresolved |
| prove2.me mission page | fetched | V timeline, but it states Rankin as 1/(k−1): the **source of the 1/3 error** (GR102) |
| erdosproblemaday.com white-whale | fetched | V: "78 years", 2.667 |
| valyu.ai newsletter 17 | fetched | partial: a 142 defect, not the ∃ exploit |
| grandchallenge MATH-PROGRAMME #1411 | fetched | V (generic) |
| quantamagazine 2023-03-21; sciencenews | fetched | V background |
| mlq.ai Left-to-Solve news | **HTTP 403** | unverified (blocked, not evidence of a dead link) |
| 16 × google.com/search?kgmid=… | HTTP 200 | knowledge-graph searches, **not sources** |

- **In-text references checked against papers:**
  - EHPS 2406.12290 (PDF read).
  - Raghavan 2603.27045 (PDF; the author is Rushil, not "Kushal"; Thm 1.4 gives exponent 1/6 up to loglog).
  - O'Bryant 0811.3057.
  - Balogh–Liu–Sharifzadeh 1605.03172.
  - Bloom–Sisask 2007.03528.
  - LSS 2402.17995.
  - Baek 2411.19826.
  - Wang–Zahl 2502.17655.
  - de Grey 1804.02385.
  - MIP*=RE 2001.04383.
  - erdosproblems.com/1, /3, /4, /142.
  - DEGS 1977 (Acta Arith. 34).

## 4. Value: ranked ideas worth using

These are the ideas that survive the audit (GR116). Ranking weighs testability, then novelty against the atlas, then cost.

1. **Klein-bottle Roth function r^KB** (#10).
   - Computed for N=1..25: 1,2,2,3,4,4,4,4,5,5,6,6,7,8,8,8,8,8,8,8,8,8,9,9,10.
   - It equals r_3 through 19, drops below at 20, 21, 22 and 24, and rejoins at 23 and 25.
   - This is a real new sequence candidate (GR107); its novelty is unsearched.
2. **Swap / soft-mode graph of optimal sets** (L3025). The optimum counts are now known for N ≤ 30, e.g. 220 at N=19 and unique at N=5, 14, 30 (GR108).
3. **New exact cyclic values** produced by this study's Option-E work (GR106):
   - cap₃(Z₅₃) = 11, cap₃(Z₅₉) = 12, cap₃(Z₆₁) = 13.
   - These extend mcode's table past p = 47.
4. **#15, bounded-gap 3-AP-free sets.** τ ≥ N/r_3(N) is immediate; the true minimal gap is open.
5. **#24, two-shell union.** It reaches (2−o(1))× the Behrend bound at the construction level (derived). The question is whether shells can be combined beyond adjacent radii.
6. **#8 smooth-number variant** and **#11 digit-reversal-invariant sets.** Both are cheap exact computations.
7. **#19, golden-ratio near-progressions.** First check the Frantzikinakis Hardy-field recurrence literature (unverified).
8. **#22, continued-fraction steps.** Likely positive density via lacunary non-recurrence (reported).
9. **Conceptual lenses worth a paragraph in the atlas.** These are true and already in the file:
   - the Σ⁰₄ face value of the problem;
   - the 1_A*1_A Fourier identity with trivial terms;
   - Mahaney (GR60);
   - K(A) ≤ log₂N + O(1);
   - the AC⁰ depth-2 checker;
   - Behrend calculus d* = √(2 ln N/ln 2), c = 2√(2 ln 2).
10. **The file's own self-audit (L1533–1561) and realism check (L2140–2156).** These are well calibrated and can be quoted as-is.

## 5. Danger: errors that must not propagate

Ordered by blast radius. **Bold** marks items that the other lane's `google-ai-search/` mine (f6813bd) already carries forward.

1. **The integer-dimension ripple ψ(√log N).**
   - The file claims it repeatedly.
   - Carried forward as a top lead in FIDELITY row 18, IDEAS A3, DIGEST experiment 1, Appendix I, and ATLAS.md:134.
   - **Refuted** for the construction: the loss is ≤ 0.102/√ln N → 0 (GR97, GR98, CP25).
2. **EHPS = Gaussian tilt / annuli / carry control.**
   - Confabulated; carried forward as IDEAS A5, FIDELITY lead 3, and Appendix I experiment 3.
   - The real mechanism is a torus embedding with a 7/24 block (GR99, CP26).
3. **"Genuinely new" variants that are elementary:** #5, #6, #9, #18, #21, #25 and portal #1.
   - IDEAS recommends #6 twin sets first (Appendix I experiment 4).
   - The dump's own definition (L1650) already requires disjoint A and B.
   - A in the lower half with B = A + ⌈N/2⌉ gives r_3(⌊N/2⌋) ≤ m ≤ r_3(N), which answers its Behrend-growth question (GR103, CP27).
   - dc02c5f E2 reads #6 as allowing A = B; that misreads L1650.
   - #20 is DEGS 1977 (GR104).
4. **Mixed normalization.** 2.667 and 2.828 are base-2 constants used in natural-log formulas, which produces the "4.7e22" crossover. Consistent values are about 10^17.7 (Behrend) and 10^15.7 (EHPS) (GR101).
5. **Small-N data errors:**
   - r_3(100) = 30 (the true value is 27).
   - The "SAT wall ~100–123" and "nobody knows r_3(150)" (the true value is 35; OEIS reaches 211).
   - "Data follow N^0.631" (r_3(100) = 27 > 24 = Cantor).
6. **Rankin k=4 exponent 1/3.** The true value is 1/2. The root cause is the 1/(k−1) mis-citation, found in BLS 2016 and on prove2.me (GR102).
7. **Fabricated "proved" lower bounds:** communication, streaming, SoS degree, MPS, and "doubly exponential" (GR114).
8. **Option E "strongest explicit sets."** The CRT exponent is ≤ 0.588 < 0.631 (GR105).
9. **L43 "∃ f" description of the Lean file.** It is a sorry-template (GR111).
10. **arXiv 2302.07211 cited for EHPS.** It is the Bloom–Sisask exposition (GR100).
11. **Containers giving 2^{(1+o(1))r_3}.** This is the open Cameron–Erdős question; BLS prove only 2^{O(r)} (GR109).
12. **"Kushal" Raghavan, prize slips, and logic-hierarchy errors.** The author is Rushil; #4 and #1 are misdescribed; the file contains second-order, Π₃ and CH-reversed claims (GR88, GR110, GR113, GR115).

**Corrections to the other lane's audit** (proposed only; their files were not edited):

- FIDELITY row 2 (and Appendix I) wrongly lists "order of magnitude unknown" as a dump error. The order of magnitude *is* unknown (GR117, CP28).
- FIDELITY row 22 can be upgraded to verified (CP29).
- Missing GA rows (GR112, CP30):
  - DIGEST, white-paper Appendix I and all six renders cite FINDINGS "GA01–GA10".
  - lab/EXPERIMENTS_2026-11-30.md cites "GA12–GA18".
  - None of these rows exist at 2e40860.
- dc02c5f E4's no-carry scan (effective c from 2.14 to 2.46) agrees with GR97. Dimension rounding contributes ≤ 0.102/ln N in c-units (0.005 at 10^8), so it cannot be the source of that oscillation.
- FIDELITY row 14 lists 11 values for the 17 values N=26..42. I did not change it; it is flagged here only.

## 6. Computations (all on the box, reproducible)

Scripts live in the box scratch directory `/workspace/erdos142/gai/verify/` (Python 3.13, scipy 1.18.1 in a venv). They are not committed; the results are quoted here and in the TSV evidence column.

- **v1.py:**
  - Every set printed in the file was checked for 3-APs. Result: L134 has 2, 11, 20; all solver sets are clean.
  - The file's own solver was rerun; it matches the b-file for N ≤ 42.
  - All optimal sets for N ≤ 30 were enumerated.
  - Cantor counts: ≤10 → 5, ≤100 → 24, ≤123 → 32.
- **v2.py:** the variants.
  - KB in both conventions.
  - Erosion halts at {1,N}.
  - Holographic = 4 for 5 ≤ N ≤ 18.
  - Parity-locked {0,1 mod 4} has density ½.
  - Twin check at N=82.
  - XOR top half has density ½; exact values 5, 9, 12, 17, 20.
  - Braid exact values 7, 10, 14, 16.
- **v3.py:**
  - Monotone-AP-free permutations to n = 513.
  - CRT exponents.
  - LP = 2N/3 at N = 10, 20, 30, 50, 80.
  - Ripple factors.
  - Crossovers.
- **v4.py:** cap₃(Z_p) by branch-and-bound and by HiGHS MILP. Results: 53 → 11 (both methods), 59 → 12, 61 → 13 (MILP only).

## 7. Gaps kept (GR118)

- mlq.ai returned 403 and was not read.
- The x.com profile was not content-checked.
- cap₃(Z₅₉) and cap₃(Z₆₁) have one method only.
- The novelty of the KB sequence and of #19 was not searched.
- The 500 GB DRAT certificate (L2598) and the O(log⁴) Bohr dimension (L256) were not located.
- `google-ai-search/MARKERS.tsv` (367 lines) and `INDEX.md` were not hand-checked line by line; FIDELITY, IDEAS and DIGEST were.
- The ~1,250 lines of discipline "Levels" were read and claim-extracted, but metaphors without a checkable statement are grouped into single S rows (e.g. GAC233) rather than split.
- Several U rows (RCA₀ provability of Szemerédi, B₃ constants) need a library lookup.
