# V — Reproducibility ledger for C1 (computational experiments, Opus track)

*Independent verifier, 2026-11-29, 22:26–22:50 local time, on the same machine (shared with other agents).*

* **Target.** `C1_computation_experiments.md`, with its package `erdos142-opus-computation\` (README, `src\`, `results\`, `logs\`, `data\oeis\`, `MANIFEST.sha256`).
* **Rules kept.** No file of the package or of any other agent was edited, moved or deleted. Every rerun used copies. All my artefacts are in a new folder, `erdos142-opus-computation\verify_rerun\`:
  * `src\`: copied code plus my own checkers `brute_indep.c`, `compare_exact.py`, `verify_constructions.py`, `verify_misc.py` and `lead_changes.py`;
  * `out\`: raw outputs and JSON verdicts;
  * `results\` and `data\`: outputs of the rerun Python pipeline and the inputs it needs.
* **Manifest.** `MANIFEST.sha256` was re-checked at the end: all 45 entries were still OK.

**What was rerun.**

1. **Rebuild.** The solver was rebuilt from `src\rk_exact.c` with the README flags. A second build used `-O2` without `-march=native`, as a toolchain cross-check.
2. **Decision runs.** k = 3/4/5, each capped at 200 s, with the original thread counts of 24/12/12.
3. **Counting run.** k = 3, N = 1–88.
4. **Independent brute force.** I wrote a separate program, `brute_indep.c`. It uses plain arrays and its only pruning is "count + r(remaining) ≥ target". It computes r_k(N) and counts maximum sets and self-symmetric maximum sets.
5. **Brute-force tests of the counting code.** These covered the base-3 and Behrend digit DPs. An independent meet-in-the-middle Behrend counter was added.
6. **Independent re-implementation.** I rewrote the fits, structure statistics and bound arithmetic.
7. **Pipeline rerun.** The copied Python pipeline was rerun and its outputs compared byte for byte.
8. **Literature spot-checks.** I read the arXiv abstract/HTML of the three 2026/2024 papers the numbers depend on, and sampled the live OEIS b-files.

**Bottom line.** Every exact value, count, construction number and bound number in C1 that I tested reproduces. Nine statements need correction: one count (the slack mode), one threshold (where L first exceeds 1), one m-value claim, one lead-change count, one task-count claim, two undisclosed or too-narrow ranges, one mislabelled plateau start, and one vacuous inference. One reasoning claim fails: that models K and R "contradict nothing proven". The rerun also upgrades one sampled claim to a rigorous one: Behrend's first win at N\*.

## Ledger

| ID | Claim/result (C1) | Verdict | Details |
|---|---|---|---|
| V01 | `MANIFEST.sha256` covers 45 files, including the notes file | REPRODUCED | `sha256sum -c`: 45/45 OK at the start and again at the end. |
| V02 | Rebuild with `gcc -O3 -march=native -fopenmp -Wa,-muse-unaligned-vector-move` gives the binary used | REPRODUCED | gcc 16.1.0 WinLibs. Same size (78,028 B). The hash differs (PE timestamp), but every output is identical (V04–V06). |
| V03 | Toolchain artefact: an `-O3 -march=native` build without the `-Wa` flag crashes | REPRODUCED | Segfault (exit 139) at both 4 and 24 threads. README says "segfault at N=4"; the first crashing N depends on thread count and unflushed stdout (4 threads printed rows to N=7). An `-O2`, non-AVX build gives values and UNSAT node counts identical to the `-Wa` build (k=3 to N=120, k=5 to N=100). The mechanism (AVX spill alignment) was not separately diagnosed. |
| V04 | r_3 to N=152, r_4 to 109 and r_5 to 107 equal OEIS A003002/3/4; all 368 values agree | REPRODUCED | **Rebuilt-solver rerun:** exact to N=140 (k=3), 94 (k=4) and 106 (k=5); every value equals both the original CSV and OEIS. **Independent brute force:** k=3 to N=75, k=4 to 70, k=5 to 70, all equal OEIS. **Not rerun:** k=3 141–152, k=4 95–109 and k=5 107 (file-vs-OEIS only). |
| V05 | Status counts and node totals | REPRODUCED | Status counts PRE/SAT/UNSAT: k=3 5/33/112, k=4 1/45/60, k=5 17/61/25. Nodes 1.40e11, 2.52e10, 3.66e9. Hardest N: 149 (101 s), 98 (73 s), 107 (105 s). The copied `verify_exact.py` regenerates `exact_summary.json` byte-identically. |
| V06 | UNSAT node counts are deterministic; a rebuilt binary reproduced them bit for bit for N ≤ 100 | REPRODUCED (extended) | Bit-identical UNSAT node counts: 102 rows (k=3, N≤140), 51 (k=4, N≤94), 24 (k=5, N≤106). The `-O2` build also matches (86 + 19 rows). Determinism holds only at equal thread counts (the task threshold is 200×threads). SAT node counts depend on scheduling. |
| V07 | Every SAT witness is re-checked in C and in Python and uses both endpoints | REPRODUCED | My own third re-check of all 33 + 45 + 61 witnesses: sizes, k-AP-freeness and endpoints are all correct. |
| V08 | PRE fired at N = 6, 15, 16, 42, 123 (k=3); 11 (k=4); 10, 15, …, 98 (k=5) | REPRODUCED | Matches the raw CSV and an independent recomputation from the b-files. |
| V09 | N=122 witness is the Szekeres set; N=145 witness is non-Szekeres, size 34, found after 9.5·10^9 nodes | REPRODUCED | From the files. The SAT node count is one scheduling-dependent run. N=145 lies between its UNSAT neighbours (1.24e10 nodes at N=144, 6.1e9 at N=146). |
| V10 | UNSAT growth ×1.139 / ×1.197 / ×1.182 per N; N=212 needs ~10^2–10^3 machine-hours | REPRODUCED (order of magnitude) | **Growth factors:** regenerated exactly. **My estimate:** from the same regression and the observed ~2.1·10^8 nodes/s (24 threads), N=212 alone takes ≈33 h, and 153–212 run sequentially (as the solver must) take ≈270 h. So 10^2–10^3 h is right only for the full sequential run. **Fragility:** this extrapolates 60 units of N past the fit; k=5 rests on 14 points. |
| V11 | "generates prefix tasks adaptively (at least 4800 of them)" | CORRECTED | The threshold is 200×threads: 4800 only for the 24-thread k=3 runs, 2400 for the 12-thread k=4/k=5 runs. Generation also stops at depth 14 even below the threshold. |
| V12 | b-files end at 211 / 142 / 115 / 147 | REPRODUCED | The package b-files have the same data lines as the separate `cross_model_audit\oeis_downloads` copies. **Live OEIS sample:** A003002 at n = 100, 122, 150, 152, 193, 200, 210, 211 agrees, and the file ends at "211 43". A262347 at n = 50, 91, 104, 108, 114, 122, 136, 140 agrees, and the file ends at "140 550". |
| V13 | Ergezer arXiv:2606.04016 (31 May 2026): r_3(212) ∈ {43, 44} is open; 2 of 45 resistant chunks remain unclosed | REPRODUCED | **Abstract on arXiv:** 45 resistant chunks remained after the 300-s recap. HiGHS closed 25/45; CDCL/SAT closed 18 of the other 20, with DRAT proofs; two resist all tested paradigms. The search "supports but does not prove" r_3(212)=43. **Later work:** one web search found no later resolution. |
| V14 | Provenance: the A003002 b-file is by Cariboni; Dybizbański (EJC 2012) gave the first 120 terms | NOT CHECKED | I did not read the OEIS entry page. The live b-file has no author header line. |
| V15 | All 108 maximum-set counts (N=1–108) equal A262347 | REPRODUCED | **Rebuilt count-mode run (N=1–88):** r, nsets, norbits, nselfsym, node counts and orbit representatives are all identical to `k3_maxsets.csv`. **Independent brute force (N ≤ 56):** equals A262347 and the CSV. **N = 89–108:** file-vs-OEIS only. |
| V16 | Orbit counts have no external reference | REPRODUCED (N ≤ 56) | Independently re-derived for N ≤ 56 (self-symmetric count, and norbits = (nsets+nself)/2). The identity 2·norbits = nsets + nselfsym holds in all 108 rows. |
| V17 | Maximum-set details | REPRODUCED | **Claims:** unique at N = 1, 2, 5, 14, 30, 41, 74, 84, 104; the single-orbit list; at most 3903 orbits (N=50); 7,726 sets at N=50; 2,879 at N=91; the N=84 set; Szekeres sets at 14 and 41; 177,355 at N=136 (OEIS). **Check:** all match the files, the brute force (to N=56) and live OEIS. **Structural note:** uniqueness can occur only at jump points; all nine are jump points (V62). |
| V18 | Inductive table excerpt (N = 10, 14, 41, 100, 122, 150, 193, 211) | REPRODUCED | `k3_inductive_table.csv` regenerates byte-identically; my recomputation agrees. |
| V19 | "lnL/lnlnN … is negative until N ≈ 44, where L first exceeds 1" (also in the "Negative exponents" bullet) | CORRECTED | L first exceeds 1 at N=39 (r=14, L=1.0245). L is below 1 again for N=40–43 and above 1 for every N ≥ 44 up to 211. |
| V20 | Correlations 0.9984 / 0.9991 / 0.99992 / 0.9986, all > 0.994; condition number 424 | REPRODUCED | Independent numpy computation: identical to 4–6 digits. |
| V21 | Coordinate-range table, including (lnN)^{1/9} from 1.097 to 1.205 and the values at 10^100 and 10^10000 | REPRODUCED | |
| V22 | Seven fits: parameters, RMS 0.028–0.043, out-of-sample RMSE/bias on N=171–211, extrapolations from 84.8/9802 to 97.2/9995, and the jump-point fits (A a=2.90, b=−1.52; B θ=1.24; C a=0.340) | REPRODUCED | I re-implemented all seven models independently (numpy lstsq, scipy curve_fit); results match to 4 decimal places. |
| V23 | Window-sensitivity ranges (A: a ∈ [−22.0, 7.9], b ∈ [−7.1, 24.4]; B: θ ∈ [1.10, 1.34]; …) | REPRODUCED | `inductive_fits.json` regenerates byte-identically. The grid was not re-implemented independently. |
| V24 | Model B is contradicted at N=10^12 by base-3 (L 10.73 vs ≤ 9.90) | REPRODUCED | Values are 10.726 and 9.897. |
| V25 | "K and R contradict nothing proven, because the upper-bound constants are not explicit" | FAILED | **R:** R says L = 1.299·lnlnN − 0.64, i.e. r ≈ N/(lnN)^{1.30}. Kelley–Meka 2023 gives L ≥ c(lnN)^{1/12}, which eventually exceeds any multiple of lnlnN, so R is false asymptotically for every c > 0. The unknown c only moves where the contradiction appears. **K:** K says L ≈ 10.06(lnN)^{1/9}. The Raghavan 2026 bound that C1 tabulates gives L ≥ c(lnN)^{1/6}/lnlnN, which grows faster, so K is false asymptotically if that preprint is correct. **Survivor:** of the seven models only A0 (a = 1.316 < 2.220) is consistent with every bound cited in C1. |
| V26 | k=4/k=5 light table: out-of-sample RMSE ranges 0.006–0.031 and 0.047–0.070; log10 r at 10^100 from 46.9 to 98.3 and from 74.1 to 99.1 | CORRECTED | **Parameters:** reproduced. **Ranges:** they silently exclude model C3, which hard-codes the k=3 exponent 1 − log2/log3. With C3 included, the RMSE upper ends are 0.131 (k=4) and 0.194 (k=5), and the k=5 10^100 range starts at 63.6. Either state the exclusion or widen the ranges. |
| V27 | "r_3 behaves locally like a power N^{0.67±0.03}" | CORRECTED | Model C's own window-sensitivity range, a ∈ [0.317, 0.381], gives an exponent of 0.62–0.68 (−0.05/+0.01 around 0.671). |
| V28 | k=5 window sensitivity (a ∈ [−14.6, 44.4], θ ∈ [0.60, 2.09]); density 0.660 at N=50 and 0.681 at N=94 | REPRODUCED | These are raw densities. N=50 is not a plateau start (see V61). |
| V29 | Base-3 digit-DP count; greedy = base-3 up to 2·10^5 | REPRODUCED | `base3_count` matches a brute-force enumeration for all N ≤ 3000 and 300 random N ≤ 2·10^5. The greedy = base-3 assertion passes in the rerun (a known theorem; my independent re-check went to N = 20,000 only). |
| V30 | Behrend shell counts are exact (digit DP with a tight cut-off) | REPRODUCED | **Brute force:** 8,540 cases (N ≤ 20,000; m = 2..11; bases 2m and 2m−1), 0 mismatches. **Meet-in-the-middle:** an independent counter gives the same best-shell count and shell s at 10^3, 10^6, 10^9, 10^10, 10^12, 10^15 and 10^16. **AP-freeness:** every shell, not only the best, is 3-AP-free in 5 sampled (N, m, B). |
| V31 | Large-N table, 10^3 to 10^18 (base-3; Behrend in bases 2m and 2m−1; (m, d); ratios; deficits; 2√(2ln2·lnN)) | REPRODUCED | All 8 rows were recomputed and agree digit for digit. |
| V32 | The construction's deficit is 1.3–2.8 nats below the leading term 2√(2ln2·lnN) throughout 10^3–10^18 | REPRODUCED | 1.272–2.816 over all 61 grid points. |
| V33 | "For N ≤ 10^7 the best Behrend shell uses m = 2, … strictly worse than base-3" | CORRECTED | False at the grid point N = 10^5.25, where the best m is 3 (base 5). m = 2 holds at every other grid point up to 10^7.75 and for all N ≤ 211. The conclusion that Behrend is below base-3 still holds, and V35 now makes it rigorous. |
| V34 | Base-3 is exactly optimal for N ∈ {1–8, 10–19, 38–50, 119–136}; maximum ratio 1.375; 43/32 at N=211; Behrend gives 10 (base 2m−1) and 6 (base 2m) at N=211 | REPRODUCED | |
| V35 | First win N* ∈ [174104643090797, 174104791535814]; Behrend passes 2^30 while base-3 is flat; "short earlier wins … not ruled out rigorously, only by sampling" | REPRODUCED and made rigorous | **Endpoints:** behrend(lo) = 1,073,740,710 ≤ 2^30 < behrend(hi) = 1,073,746,924, with base-3 = 2^30 at both. **Monotonicity:** both counts are non-decreasing in N; the m-window m ≤ 3m*(N)+6 grows with N. **No earlier win:** 1,306 geometric intervals [a, b] with behrend(b) ≤ base3(a), plus a pointwise check for N ≤ 1000, exclude any win on [1, lo]. So N* is the first win for the construction as defined (best single shell, base 2m−1, the searched m-window). **Window check:** at 10^6, 10^9, 10^12 and 10^15, a 4× wider m-scan finds the same optimum. |
| V36 | Staircase ratios 0.712 … 1.467 and 0.473 … 1.070 (j = 27–32); 0.907 at 3^29 | REPRODUCED | |
| V37 | "After N*. The two trade the lead 6 more times"; the 401-point scan found 7 sign changes up to ~1.07·10^15 | CORRECTED | **Scan:** reproduced (the same 7 flip points). **Finer check:** monotone bracketing at 10^-6 relative resolution on [hi, 3.03·10^15] finds **8** lead changes after N*. The scan misses a short Behrend lead on about [7.1737, 7.1767]·10^14 and the return of base-3. **Last base-3 lead:** ends at ≈1.06618·10^15; from there to 3.03·10^15 Behrend is ahead at every N (rigorous). **Resolution:** the count depends on resolution; unresolved near-tie slivers of width ≤ 10^-6·N may hide unit-level flips. |
| V38 | In base 2m the first quarter-decade grid win is at ≈1.78·10^15 | REPRODUCED | This is grid-sampled only, as C1 states. |
| V39 | Product exponent: maximum log2/log3 at M+1 = 2, 5, 14, 41, 122; runner-up M+1 = 174 (0.630650); k=4 best D is the 48-element set, exponent 0.7221 | REPRODUCED | Recomputed independently. The existence of the 48-element 4-AP-free set in [1,107] is the verified SAT witness at N=107. |
| V40 | "If Szekeres-type equality r_3((3^n+1)/2) = 2^n held forever, the product construction would never beat it" | CORRECTED (inference) | **Does not follow:** equality at the points (3^n+1)/2 does not bound r_3 in between; monotonicity only gives an exponent ≤ (n+1)·log2/(n·log3). **Vacuous:** the hypothesis is false anyway (Behrend), as C1 notes elsewhere. Delete or restate. |
| V41 | Random greedy sizes (82, 81, 84, 83, 80; …; 1054, 1033) and growth ≈ N^{0.55} | REPRODUCED | The seeded rerun is identical; log10 growth ratios are 0.554 and 0.550. |
| V42 | Explicit Behrend sets were rebuilt and checked 3-AP-free at N = 100, 211, 1000, 5000 | REPRODUCED | The assertions pass in the rerun. |
| V43 | k=3 lower-bound deficits at 10^10 / 10^100 / 10^1000 / 10^10000 | REPRODUCED | Independent mpmath re-implementation; every printed digit agrees. **Values:** base-3 8.47 / 84.70 / 849.75 / 8498.06. Behrend form 11.30 … 357.33. O'Bryant/Elkin 10.02 … 354.32. EHPS form 10.65 … 336.87. Behrend DP 9.54; CLT 35.06 / 113.27 / 359.29. |
| V44 | k=3 upper-bound deficits (Roth, Bloom–Sisask 2020 with c'→0, Kelley–Meka, Bloom–Sisask 2023, Raghavan; c ∈ {.01, .1, 1}) | REPRODUCED | Independent recomputation. |
| V45 | Gap 5.33 / 28.25 / 98.79 / 326.83 nats (10^{2.3}, 10^{12.3}, 10^{42.9}, 10^{141.9}) | REPRODUCED (arithmetic) | The meaning is conditional: unknown constants set to 1 and o(1) terms dropped (see Over-claims 1). |
| V46 | Crossovers in log10 log10 N | REPRODUCED | **Values:** 13.0 / 24.4 / 34.8 (Bloom–Sisask 2023); 19.6 / 34.5 / 48.2 (Kelley–Meka); 33.75 (Raghavan vs Bloom–Sisask 2023). **Kelley–Meka r < N/2 thresholds:** log10 N > 5.3·10^21 (c=.01) and 5.3·10^9 (c=.1). **Method:** independent bisection on the large root. |
| V47 | k=4 bounds | REPRODUCED | **O'Bryant (C=1):** 10.42 / 34.28 / 110.97 / 354.72. **Product construction in base 213:** 7.54 / 63.8 / 641.8 / 6402.9. **Gaps:** 4.40 / 28.25 / 98.79 / 326.83. |
| V48 | k=4: "From 10^100 on, the best known lower bound for 4-APs is the 3-AP construction" | REPRODUCED (under C=1) | **Margin:** at 10^100 EHPS beats O'Bryant (C=1) by only 0.59 nats, so the claim needs O'Bryant's unknown C_4 < e^0.59 ≈ 1.8. At 10^1000 it needs C_4 < e^4.44 ≈ 85. It holds unconditionally only asymptotically (see Over-claims 5). |
| V49 | k=5 bounds | REPRODUCED | **Lower bounds:** O'Bryant n=3 (C=1) 12.79 / 27.84 / 60.70 / 131.96; base-5 digits {0,1,2,3} 3.02 / 31.85 / 319.1 / 3192.3. **Crossover:** log2 N = 129.8 (10^39.07). **Gowers:** c_5 ≈ 10^{−4932.08}. **Leng–Sah–Sawhney:** the tabulated ranges. **Gaps:** 22.40 / 52.96 / 121.91; −0.11 nats at 10^10. **Exponent bound:** c_5 < 0.968 (computed: 0.9677). |
| V50 | EHPS constant C = 2√log2(24/7) < 2√2 (Theorem 1.1, arXiv:2406.12290); Raghavan bound exp(−c(logN)^{1/6}(loglogN)^{−1}) (arXiv:2603.27045) | REPRODUCED | Read on arXiv 2026-11-29. **EHPS:** Theorem 1.1 (HTML) gives C = 2√log2(24/7) ≈ 2.667. **Raghavan:** "Improved Bounds for 3-Progressions", submitted 27 Mar 2026, with the stated bound. |
| V51 | Behrend local-CLT approximation is calibrated against the exact DP to 0.05–0.13 nats (10^6–10^18) | REPRODUCED | Differences are 0.055–0.126 nats. The CLT picks a different m than the exact DP (for example 8 vs 13 at 10^15), so it approximates the deficit, not the construction's parameters. |
| V52 | Other literature inputs | NOT CHECKED | **Constants and shapes:** O'Bryant prefactor √360/(eπ^{3/2}); Kelley–Meka 1/12; Bloom–Sisask 1/9 and 2020 shape; Green–Tao; Leng–Sah–Sawhney shape; Gowers c_k = 2^{−2^{k+9}}. **Manuscript:** the OpenAI 2026 manuscript. C1 itself marks several of these as "from memory". |
| V53 | r(N+1) − r(N) ∈ {0, 1} "for all four b-files" | REPRODUCED | True, but `structure.py` checks only k = 3, 4, 5. I checked k=6 (A003005) separately: OK. |
| V54 | Chain r_3 ≤ r_4 ≤ r_5 ≤ r_6 to N=115; adjacent ratios at N = 20, 100, 115 | REPRODUCED | |
| V55 | Subadditivity: 0 violations in 11,130 / 5,041 / 3,306 pairs; 64 tight pairs; k=3 slack from 0 to 14 | REPRODUCED | Independent recomputation. |
| V56 | "Slack histograms (k=3) … with mode 6" | CORRECTED | The mode is 8 (1,374 pairs); slack 6 has 1,170. The median is 7. |
| V57 | Tight splits with both parts ≥ 2 only at N = 5, 6, 11, 13, 14, 15, 16, 26, 32, 41, 42, 84, 122, 123, 165 | REPRODUCED | Independent recomputation. |
| V58 | Doubling and tripling | REPRODUCED | **k=3 doubling:** exact only at N ∈ {1, 3, 7, 8}; defect ≤ 14. **Tripling:** the equality list for r_3(3N−1) = 2r_3(N), N ≤ 70. **k=5 doubling:** the list at N = 1, 2, 5, 6, 7, 10, 22, 23, 32, 35, 47, 48. |
| V59 | Szekeres values for n ≤ 5; base-5 analogue r_5(4, 19, 94) = 4, 16, 64; next unknown points 365 and 469 | REPRODUCED | |
| V60 | k=3 plateau-start density increases at N = 5, 14, 26, 32, 41, 74, 84, 95, 114, 122, 165, 169; longest plateaus [174,193], [122,136], [41,50] | REPRODUCED | |
| V61 | "For k=5 the start-of-plateau density rises … e.g. 0.6809 at N = 94 against 0.6600 at N = 50" | CORRECTED | N=50 is not a plateau start: r_5 jumps at N=49 (33/49 = 0.6735), and N=50 ends that plateau. The point survives with the correct comparator: 0.6809 at N=94 > 0.6735 at N=49. |
| V62 | "Plateau ends carry many maximum sets and plateau starts carry very few" | REPRODUCED | This is largely a theorem, not an empirical regularity. Within a plateau every maximum set of [1,N] is one of [1,N+1], so nsets is non-decreasing. At a non-jump N, A and A+1 are two distinct maximum sets, so nsets ≥ 2. |
| V63 | Whole Python pipeline (`verify_exact`, `constructions`, `inductive`, `uncanny`, `structure`) | REPRODUCED | Copies were rerun on the same inputs. All 13 result files are byte-identical, except the runtime field `seconds` in `constructions_summary.json` (3.96 vs 3.79). |
| V64 | Timing claims (≈29 min of compute; caps at 720 / 480 / 470 s; per-N seconds) | REPRODUCED (from logs) | Consistent with the logs; wall time cannot be re-measured on a shared machine. My 200-s reruns stopped at N = 141 / 95 / 107, consistent with the reported speed. |

**Tally.** 64 rows: 52 REPRODUCED, 9 CORRECTED, 1 FAILED, 2 NOT CHECKED.

## Bugs or risks found

1. **No correctness bug found in `rk_exact.c`.** I read the code line by line:
   * the interval bound;
   * the free-scan bound;
   * the reflection symmetry, with needL = ⌈(T−1)/2⌉ for odd N, which stays valid when the middle element is used for k ≥ 4;
   * the k ≥ 4 check that the forced endpoint does not complete a progression;
   * the k=3 forbidding through reflection and midpoints;
   * count mode, with no forcing and no symmetry.

   A small, safe speed-up was noticed: for k=3 and odd N the middle element is always forbidden, so ⌈T/2⌉ could be used.
2. **Cosmetic: BASE rows are not flushed.** Only PRE and decided rows call `fflush`. A crash before the first search loses the BASE rows, which is why V03's "first crashing N" cannot be read reliably.
3. **Node counts are a cost proxy, not a tree size.** Each adaptive-depth iteration re-traverses the top of the tree, and task roots are counted twice. The counts are deterministic only at a fixed thread count, and SAT node counts depend on scheduling.
4. **`finalize.py` would sweep in other folders.** Its manifest walk excludes only `cross_model_audit/` and `__pycache__/`. Re-running it would hash this verifier's `verify_rerun/` (and any other new subfolder) into `MANIFEST.sha256`. Exclude `verify_rerun` before re-finalizing.
5. **`structure.py` checks increments only for k = 3, 4, 5.** C1 says "all four b-files"; k=6 was checked separately here.
6. **Evidence for the UNSAT steps.** There are still no certificates (DRAT or search logs). An algorithmically independent re-derivation now covers k=3 to N=75 and k=4/5 to N=70. Beyond that, the evidence is agreement with OEIS (an independent prior computation) plus same-code reruns with deterministic node counts. Counting mode shares the decision mode's pruning code; an independent count exists only to N=56.
7. **Behrend's first win is defined relative to the m-window** m ≤ 3m*(N)+6. At the four tested N the optimum lies far inside the window, but the window is not proven non-binding everywhere.
8. **Silent model exclusion.** The k=4/5 summary ranges exclude model C3 without saying so (V26).
9. **Dropped o(1) terms at huge N.** At 10^10000, √log2 N ≈ 182.6. An o(1) of 0.1 in the EHPS exponent would shift the deficit by ≈12.7 nats, so the "10^142" gap can move by tens of nats even before the constants are considered.
10. **Toolchain.** The `-Wa` workaround is needed (V03), but nothing suggests it affects results: the AVX `-O3` build and a non-AVX `-O2` build agree bit for bit.
11. **Tooling during verification.** Firecrawl search was unavailable (out of credits), so the literature spot-checks used direct arXiv and OEIS page reads and one web search.

## Over-claims

1. **Headline 6.** It says "the best construction (EHPS 2024 form) gives r_3 ≥ N·e^{−336.9}" and "the best proven upper bound … with constant 1, gives only r_3 ≤ N·e^{−10.0}", and that the truth is "pinned only within a factor of about 10^{142}". These are evaluations of leading-term formulas with o(1) dropped, the implied constants set to 1 and c' → 0. They are not proven numerical bounds at N = 10^10000. §4 says this, but the headline should carry the qualifier too.
2. **Headline 5: "The two trade the lead 6 more times".** This is the count at the 401-point sampling resolution. At 10^-6 relative resolution the count is 8, and it depends on resolution (V37). Conversely, C1 under-claims the first win: it is rigorous, not just sampled (V35).
3. **Headline 3 and §6: "Maximum sets are rare and often unique" / "rigid and often unique".** The maximum set is unique at only 9 of 108 N (8%), and there is a single orbit at 21 of 108. Plateau ends reach thousands of sets (7,726 at N=50). Uniqueness is also structurally confined to jump points (V62), so its occurrence there is not evidence of rigidity.
4. **§2: "K and R contradict nothing proven".** This fails (V25). Only A0 survives the bounds C1 itself cites. The fits therefore do discriminate, but only through theorems, which is consistent with C1's own "falsification only through theorems" point.
5. **§4 k=4, in bold: "From 10^100 on, the best known lower bound for 4-APs is the 3-AP construction".** At 10^100 this needs O'Bryant's unknown constant to satisfy C_4 < 1.8 (V48).
6. **§6: "N^{0.67±0.03}".** The window spread is 0.62–0.68 (V27).
7. **Headline 2 / §1: N=212 cost.** The 10^2–10^3-hour figure extrapolates the per-N cost by a factor of about 2,500 beyond the data. It describes the full sequential run 153–212 (≈270 h by my regression), not N=212 alone (≈33 h). It is correctly labelled an extrapolation, but the headline wording ("N = 212 would take") is ambiguous (V10).
8. **§3: the Szekeres-forever sentence.** This inference is vacuous and does not follow (V40).

## Notes for the report writer

* **Safe to quote as reproduced.** All exact values (independently re-derived to N = 75 / 70 / 70 and solver-rerun to 140 / 94 / 106), all maximum-set and orbit counts, every construction number (Behrend counts exact via two independent algorithms), every fit parameter, and every bound and crossover number. The package regenerates its own outputs byte for byte (V63), and the manifest is intact.
* **Use the corrected statements:**
  * slack mode 8, not 6 (V56);
  * L first exceeds 1 at N = 39 and stays above 1 from N = 44 (V19);
  * Behrend's best m is 3 at N = 10^5.25, so "m=2 for all N ≤ 10^7" is false (V33);
  * 8 lead changes after N* at fine resolution, not 6 (V37);
  * R refuted by Kelley–Meka, K by Raghavan 2026 (if correct), only A0 survives (V25);
  * the k=4/5 ranges exclude C3 (V26);
  * the local exponent is 0.62–0.68 (V27);
  * the k=5 plateau-start comparator is N = 49 (0.6735), not N = 50 (V61);
  * the task threshold is 200×threads (V11).
* **Upgrades the report may claim.**
  * N* ∈ (174,104,643,090,797, 174,104,791,535,814] is *rigorously* Behrend's first win over base-3, for the construction as defined (V35).
  * Behrend is ahead of base-3 at *every* N in [1.0662·10^15, 3.03·10^15].
  * Uniqueness of the maximum set can only happen at jump points (V62).
* **New raw data, not checked against OEIS.** The verifier's brute force also produced counts of maximum 4-AP-free sets (N ≤ 45; e.g. 938 at N=42) and 5-AP-free sets (N ≤ 40). They are in `verify_rerun\out\brute_k4.csv` and `brute_k5.csv`. Check OEIS before calling them new.
* **Keep conditional.**
  * Everything at N ≥ 10^100 is a formula evaluation with placeholder constants.
  * The UNSAT steps are uncertified beyond the brute-force range.
  * The A003002 provenance (Cariboni, Dybizbański) was not re-read (V14).
* **Literature.**
  * Ergezer arXiv:2606.04016 confirmed: r_3(212) ∈ {43, 44} still open as of that preprint. One web search found no later resolution.
  * Raghavan arXiv:2603.27045 and the EHPS Theorem 1.1 constant ≈ 2.667 confirmed.
  * The other constants were not re-checked (V52).
* **Files.** All under `Z:\[Vibe Coded (AI)]\OpenCode & Abliterated Heretic Uncensored\Erdos 142\erdos142-opus-computation\verify_rerun\`:
  * `out\compare_exact.json`: solver reruns, brute force and witness checks;
  * `out\verify_constructions.json`: base-3 and Behrend DP tests, the meet-in-the-middle counter, the table, the bracket and the rigorous no-earlier-win check;
  * `out\lead_changes.json`: the lead-change pattern;
  * `out\verify_misc.json`: independent fits, structure statistics and bounds;
  * `out\k3_count_rerun.csv` and `out\k*_dec_*.csv`: raw reruns;
  * `results\`: the rerun Python pipeline outputs.
