# C1 — Computational experiments on Erdős #142 (Opus track)

*2026-11-29. The code, data, logs and the SHA-256 manifest are in
`erdos142-opus-computation\` (README.md there gives exact rebuild/rerun commands).
Compute used: about 29 minutes of wall-clock on a 24-core Core Ultra 9 275HX, shared with
other agents. Every number below comes from a file in `results\`; file names are given
in brackets.*

Erdős #142 asks for an asymptotic formula for r_k(N), the largest size of a subset of
{1,…,N} with no non-trivial k-term arithmetic progression (k-AP). A relative asymptotic
r_k(N) ~ f(N) is the same as pinning the deficit L(N) = ln(N / r_k(N)) to within o(1).
These experiments measure what finite computation can and cannot say about that.

---

## 0. Headline findings

1. **Exact values, re-derived independently.** A new bitset branch-and-bound solver
   (`src/rk_exact.c`) recomputed r_3(N) for N ≤ 152, r_4(N) for N ≤ 109 and
   r_5(N) for N ≤ 107, using only its own values as bounds. All 368 values agree with
   the OEIS b-files A003002/A003003/A003004. No discrepancy was found. Every
   "value went up" step comes with a witness set that was re-checked twice: once in C
   and once in pure Python. [exact_values.csv, exact_summary.json]
2. **The known frontier is far away.** The b-files end at N = 211 (k=3), 142 (k=4),
   115 (k=5) and 147 (k=6, A003005). A May-2026 preprint reports r_3(212) ∈ {43, 44}
   as still open after CP-SAT, MIP and SAT campaigns (Ergezer, arXiv:2606.04016).
   For UNSAT instances this solver's search tree grows by a factor of about 1.14 per unit
   of N (k=3), 1.20 (k=4) and 1.18 (k=5). At that rate, N = 212 would take on the order
   of 10^2–10^3 machine-hours. That estimate is an extrapolation, not a measurement.
3. **Maximum sets are rare and often unique.** The program enumerated every maximum
   3-AP-free set for N ≤ 108, with no symmetry breaking. All 108 counts equal OEIS
   A262347. The maximum set is unique (one self-symmetric set) at N = 1, 2, 5, 14, 30, 41,
   74, 84 and 104. All maximum sets lie in a single reflection orbit at
   N = 1, 2, 4, 5, 14, 20, 24, 26, 30, 32, 36, 41, 54, 58, 63, 74, 75, 84, 100, 104 and 105.
   The largest number of orbits is 3903, at N = 50. [k3_maxsets.csv]
4. **Curve fitting cannot tell the asymptotic hypotheses apart.** Over 10 ≤ N ≤ 211,
   √lnN, lnlnN, (lnN)^{1/9} and lnN are pairwise correlated above 0.994. The pair
   lnlnN and (lnN)^{1/9} correlates at 0.99992. (lnN)^{1/9} itself moves only from 1.097
   to 1.205. Seven incompatible models fit L(N) with RMS 0.028–0.043. Their out-of-sample
   error on the top 20% of N is 0.022–0.061, about 2–6% in r. Extrapolated to
   N = 10^10000, the same fits predict log10 r anywhere from −1964 (impossible) to 9995.
   The best-fitting "stretched" model, L = 0.223 (lnN)^{1.167}, is already contradicted at
   N = 10^12 by the explicit base-3 construction. [inductive_fits.json]
5. **Behrend versus base-3: the crossover is a band, not a point.** Both sets were counted
   exactly, Behrend by a digit DP with an exact upper cut-off.
   * **First win.** With digits < m in the smallest carry-free base 2m−1, Behrend's
     construction first beats the base-3 ({0,1} ternary digits) set at
     N* ∈ [174104643090797, 174104791535814] ≈ 1.741·10^14. That is where Behrend passes
     2^30 while base-3 is flat on [(3^30+1)/2, 3^30].
   * **Before N\*.** It loses at every sampled N, including the end of the previous flat
     stretch, 3^29, where the ratio is 0.907.
   * **After N\*.** The two trade the lead 6 more times. Base-3 last leads near its local
     maximum just below (3^32+1)/2 ≈ 9.3·10^14 (ratio 0.88). From the next local maximum,
     about 2.8·10^15 (ratio 1.07), Behrend leads at every checked point.
   * **Base 2m.** In base 2m, as literally stated, the first quarter-decade grid win is at
     about 1.8·10^15.
   * **At N = 211.** The true value is 43, base-3 gives 32 and Behrend gives 10.
   * Greedy = base-3 was re-verified up to 2·10^5.

   [constructions_summary.json, constructions_large.csv]
6. **The "uncanny valley".** At N = 10^10000, the best construction (EHPS 2024 form)
   gives r_3 ≥ N·e^{−336.9}. The best proven upper bound in that range, a
   Bloom–Sisask-2020-type N/(lnN)^{1+c} with constant 1, gives only r_3 ≤ N·e^{−10.0}.
   The Kelley–Meka and Bloom–Sisask (ln N)^{1/9} bounds give e^{−3.05·c} with
   *unknown* c. The truth is pinned only within a factor of about 10^{142}. With c = 1, the
   1/9-power bound only beats the (lnN)^{−1}-type bound once log10 log10 N > 13.0. With
   c = 0.01 that becomes log10 log10 N > 34.8. Raghavan's 2026 1/6 bound beats the 1/9
   bound, at equal constants, only once log10 log10 N > 33.75. At N = 10^10 the best lower
   bounds are elementary digit sets, not asymptotic formulas:
   * base-3 for k = 3;
   * for k = 4, a tensor power of the 48-element 4-AP-free set the solver found in [1,107];
   * base-5 digits {0,…,3} for k = 5.

   For k = 5 that base-5 set refutes the placeholder "c = 1" version of the
   Leng–Sah–Sawhney bound at N = 10^10. [uncanny_bounds.json]
7. **Structure.** Zero subadditivity violations were found among 11,130 + 5,041 + 3,306
   pairs (k = 3, 4, 5). The Szekeres values r_3((3^n+1)/2) = 2^n hold for n ≤ 5
   (N = 122); N = 365 is unknown. A prime-k analogue holds for k = 5:
   r_5((3·5^n+1)/4) = 4^n for n = 1, 2, 3 (N = 4, 19, 94). The "product construction"
   exponent log r_3(M+1)/log(2M+1) never exceeds log2/log3 for M+1 ≤ 211. It reaches that
   value exactly at M+1 = 2, 5, 14, 41, 122, so no small optimal set beats Szekeres's
   exponent by tensoring. [structure_checks.json, constructions_summary.json]

---

## 1. Exact values (Task 1)

### Method

For each N, set T = r(N−1)+1 and decide whether a k-AP-free T-subset of [1,N] exists.
Such a set must contain both 1 and N, which are forced. Elements are added left to right.
The search state is three 256-bit bitsets:

* the selected set;
* its reflection rev(s) = 255−s;
* the forbidden positions, i.e. those that would complete a k-AP whose other k−1 terms are
  already selected. For k = 3 this is the shifted reflection rev ≪ (2y−255); for k ≥ 4 it
  comes from a loop over selected s with membership tests of y−j(y−s).

Pruning and decision rules:

* **Interval bound.** After choosing y, the interval (y, N] can hold at most r(N−y) more
  elements. This gives a maximum position ymax for the next element.
* **Free-scan bound.** For every non-forbidden z > y, the count in (y, N] is at most
  #free(y, z) + r(N−z+1), and also at most #free + 1 for the forced N.
* **Reflection symmetry.** Require |A∩L| ≥ |A∩R|, with L the left half.
* **Subadditivity shortcut (PRE).** If r(a) + r(N−a) < T for some a, then r(N) = r(N−1)
  with no search.

Parallelism: the program generates prefix tasks adaptively (at least 4800 of them) and runs
them under OpenMP dynamic scheduling. UNSAT node counts are deterministic; a rebuilt binary
reproduced them bit-for-bit for N ≤ 100. Counting mode is a separate search with no endpoint
forcing and no symmetry breaking. It enumerates all maximum sets, re-checks every set,
rejects duplicates, and canonicalises each set under x → N+1−x.

### Results [exact_summary.json]

| k | exact range recomputed | OEIS b-file range | PRE / SAT / UNSAT | nodes | hardest N (s) | UNSAT node growth per unit N |
|---|---|---|---|---|---|---|
| 3 | 1–152 (N=153 hit the 720 s cap) | A003002: 0–211 | 5 / 33 / 112 | 1.40·10^11 | 149 (101 s, 24 thr) | ×1.139 (doubling every 5.3) |
| 4 | 1–109 (N=110 hit the 480 s cap) | A003003: 1–142 | 1 / 45 / 60 | 2.52·10^10 | 98 (73 s, 12 thr) | ×1.197 (doubling every 3.9) |
| 5 | 1–107 (N=108 > 300 s per-N cap) | A003004: 1–115 | 17 / 61 / 25 | 3.66·10^9 | 107 (105 s, 12 thr) | ×1.182 (doubling every 4.2) |
| 6 | not attempted | A003005: 1–147 | — | — | — | — |

**Discrepancies: none.** Every computed value equals the b-file value. Every increment is
in {0, 1}, and every SAT witness uses both endpoints. Examples of the solver's witnesses:

* N = 122, size 32: the Szekeres set
  {1,2,4,5,10,11,13,14,28,29,31,32,37,38,40,41,82,83,…}.
* N = 145: a non-Szekeres witness of size 34 (starting 1 5 7 8 10 16 17 20 21 36 38 …), found
  after 9.5·10^9 nodes. A SAT case can be as hard as the neighbouring UNSAT cases.

The PRE shortcut fired at N = 6, 15, 16, 42, 123 (k=3); N = 11 (k=4); and N = 10, 15, 20, 40,
45, 46, 60, 65, 70, 71, 80, 85, 90, 95, 96, 97, 98 (k=5). For k = 5, multiples of 5 dominate.

### Provenance of the frontier

* The A003002 b-file (0–211) is by Fausto A. C. Cariboni. Dybizbański (EJC 19(2), 2012) gave
  the first 120 terms (per the OEIS entry, read 2026-11-29).
* Ergezer (arXiv:2606.04016, 31 May 2026) frames r_3(212) ∈ {43, 44} as open. His campaign
  left 2 of 45 resistant chunks unclosed by any tested paradigm.
* This solver's cost curve, about ×1.14 per N, suggests that recomputing 153–211 and then
  attacking 212 needs about 10^2–10^3 hours here. A smarter algorithm would be needed (see
  Leads).

---

## 2. Inductive analysis (Task 2) [k3_inductive_table.csv, inductive_fits.json]

### The table (excerpt, k=3; the full 1..211 table is in the CSV)

| N | r_3 | r/N | L=ln(N/r) | L/√lnN | L/(lnN)^{1/9} | lnL/lnlnN |
|---|---|---|---|---|---|---|
| 10 | 5 | .5000 | 0.6931 | 0.4568 | 0.6318 | −0.439 |
| 14 | 8 | .5714 | 0.5596 | 0.3445 | 0.5024 | −0.598 |
| 41 | 16 | .3902 | 0.9410 | 0.4883 | 0.8133 | −0.046 |
| 100 | 27 | .2700 | 1.3093 | 0.6101 | 1.1050 | 0.177 |
| 122 | 32 | .2623 | 1.3383 | 0.6106 | 1.1241 | 0.186 |
| 150 | 35 | .2333 | 1.4553 | 0.6501 | 1.2167 | 0.233 |
| 193 | 40 | .2073 | 1.5738 | 0.6860 | 1.3086 | 0.273 |
| 211 | 43 | .2038 | 1.5907 | 0.6876 | 1.3202 | 0.277 |

What the columns show:

* **lnL/lnlnN** would tend to θ if L ~ (lnN)^θ. Here it is *negative* until N ≈ 44, where
  L first exceeds 1, and only 0.28 at N = 211.
* **L/√lnN** would tend to Behrend's constant. It is 0.69 at N = 211. EHPS (2024)
  implies limsup L/√lnN ≤ 2.220, and Kelley–Meka and Bloom–Sisask allow L/√lnN → 0.
  The value 0.69 is compatible with everything.

### Fits (N ∈ [10, 211], all points; OLS standard errors are shown but are not meaningful, because residuals are deterministic plateau patterns)

| model | fitted parameters (all N) | RMS | out-of-sample RMSE / bias on N ∈ [171, 211] (train N ≤ 170) | parameter range across N-windows | log10 r predicted at 10^100 / 10^10000 |
|---|---|---|---|---|---|
| A: a√lnN + b lnlnN + c | a=3.13 (±0.20), b=−1.81 (±0.20), c=−2.64 | 0.0285 | 0.023 / +0.008 | a ∈ [−22.0, 7.9], b ∈ [−7.1, 24.4] | 84.8 / 9802 |
| A0: a√lnN + c | a=1.316, c=−1.489 | 0.0340 | 0.041 / +0.033 | a ∈ [1.23, 1.56] | 92.0 / 9914 |
| B: a(lnN)^θ | a=0.223, θ=1.167 (±0.011) | 0.0285 | 0.022 / +0.006 | θ ∈ [1.10, 1.34] | 44.6 / **−1964** |
| C: a lnN + b (power law) | a=0.329 ⇒ r ≈ 1.20·N^{0.671} | 0.0291 | 0.025 / +0.012 | a ∈ [0.317, 0.381] | 67.2 / 6713 |
| C3: (1−log2/log3) lnN + b | b=−0.368 | 0.0413 | 0.036 / −0.030 | b ∈ [−0.381, −0.340] | 63.3 / 6309 |
| K: a(lnN)^{1/9} + c | a=10.06, c=−10.58 | 0.0405 | 0.056 / +0.049 | a ∈ [9.0, 12.2] | 96.6 / 9991 |
| R: a lnlnN + c ⇒ r ≈ 1.9N/(lnN)^{1.30} | a=1.299 | 0.0427 | 0.061 / +0.054 | a ∈ [1.15, 1.59] | 97.2 / 9995 |

The jump-point-only fits (N = first N with each value of r; 38 points in [10, 211]) give the
same picture: A has a = 2.90, b = −1.52; B has θ = 1.24; C has a = 0.340.

### Why these data cannot discriminate (the numbers)

| quantity over N ∈ [10, 211] | min | max | max/min | same quantity at N = 10^100 | at N = 10^10000 |
|---|---|---|---|---|---|
| ln N | 2.303 | 5.352 | 2.32 | 230.3 | 23026 |
| √ln N | 1.517 | 2.313 | 1.52 | 15.17 | 151.7 |
| (ln N)^{1/9} | 1.097 | 1.205 | **1.098** | 1.830 | 3.053 |
| ln ln N | 0.834 | 1.677 | 2.01 | 5.44 | 10.04 |
| L (observed) | 0.560 | 1.600 | 2.86 | ? | ? |

* Correlations over the data: corr(√lnN, lnlnN) = 0.9984, corr(√lnN, (lnN)^{1/9}) = 0.9991,
  corr(lnlnN, (lnN)^{1/9}) = 0.99992 and corr(√lnN, lnN) = 0.9986. The condition number
  of [√lnN, lnlnN, 1] is 424.
* A Kelley–Meka-shaped model needs the absurd coefficient a ≈ 10 on a regressor that varies
  by only 10%.
* Model A's coefficients change sign across sub-windows: a ranges from −22 to +7.9.
* Every model predicts the held-out top 20% (N = 171–211) to within 2–6% in r. The data
  therefore constrain only a local slope dL/dlnN ≈ 0.33 near N ≈ 100–200. Every candidate
  asymptotic shape can be tuned to reproduce that slope.
* Falsification is possible only through *theorems*, not data:
  * B (θ > 1) is false: the base-3 set gives L ≤ 0.369 lnN + O(1). It is already violated
    at N = 10^12, where B predicts L = 10.73 but base-3 gives L ≤ 9.90.
  * C and C3 (power laws) are false: Behrend forces L = o(lnN).
  * A with a = 3.13 > 2.220 is false asymptotically (EHPS).
  * K and R contradict nothing proven, because the upper-bound constants are not explicit.
  * Even a model that survives all known bounds would be an inference, not evidence.

### Lighter version, k = 4 (N ∈ [10,142]) and k = 5 (N ∈ [10,115])

| k | A: (a, b) | B: θ | C: a ⇒ exponent | out-of-sample RMSE range | log10 r at 10^100 across models |
|---|---|---|---|---|---|
| 4 | (1.64, −0.77) | 1.28 | 0.216 ⇒ r ≈ N^{0.784} | 0.006–0.031 | 46.9 … 98.3 |
| 5 | (0.30, +0.15) | 1.24 | 0.118 ⇒ r ≈ N^{0.882} | 0.047–0.070 | 74.1 … 99.1 |

The coordinate ranges are even narrower: (lnN)^{1/9} spans 1.097–1.195 (k=4) and
1.097–1.189 (k=5). For k = 5 the window sensitivity is extreme: model A's a ranges over
[−14.6, 44.4] and B's θ over [0.60, 2.09]. That is because r_5/N is *not* monotone at
these scales. The density rises from 0.660 at N=50 to 0.681 at N=94, the base-5 digit
point.

---

## 3. Constructions versus truth (Task 3)
[constructions_small.csv, constructions_large.csv, constructions_summary.json]

### Implemented, exactly counted

* **Base-3 / Szekeres:** x−1 has ternary digits in {0,1}. Counted by a digit DP. The
  lexicographic greedy set from 1 (Stanley sequence S(0,1)) was simulated directly and is
  identical to it for N ≤ 200,000.
* **Behrend:** digits a_i ∈ [0, m−1] in base B, with all x ≤ N−1 enforced exactly by a
  digit DP with a tight upper cut-off; take the most popular shell Σ a_i² = s. Two bases
  were used: B = 2m, as in the task statement, and B = 2m−1, the smallest carry-free base. Base 2m−1 is never worse. The best m is searched up to 3× the heuristic
  optimum. Explicit sets were rebuilt and checked AP-free at N = 100, 211, 1000 and 5000.
* **Product construction:** an exact optimal set D ⊆ [0, M] used as the digit set in
  base 2M+1. Its exponent is log|D|/log(2M+1).
* **Random greedy:** random insertion order, keeping x unless it completes a 3-AP.

### Small N (exact r_3 from OEIS, N ≤ 211)

* Base-3 is **exactly optimal** for N ∈ {1–8, 10–19, 38–50, 119–136}. These windows sit
  around the Szekeres points 14, 41 and 122.
* The largest ratio r_3/base3 is 1.375 for N ≤ 211; at N = 211 it is 43/32.
* Behrend is useless at this scale: 10 (base 2m−1) or 6 (base 2m) at N = 211, against the
  true 43. For N ≤ 10^7 the best Behrend shell uses m = 2, i.e. it is a single shell of the
  base-3 set and is therefore strictly worse than base-3 itself.

### Large N (exact counts)

| N | base-3 | Behrend, base 2m | Behrend, base 2m−1 (m, d) | Behrend / base-3 | ln(N/Behrend) | 2√(2ln2·lnN) |
|---|---|---|---|---|---|---|
| 10^3 | 105 | 12 | 34 (2, 7) | 0.32 | 3.38 | 6.19 |
| 10^6 | 8,192 | 861 | 1,716 (2, 13) | 0.21 | 6.37 | 8.75 |
| 10^9 | 524,288 | 93,186 | 153,890 (4, 11) | 0.29 | 8.78 | 10.72 |
| 10^10 | 2,097,152 | 494,257 | 717,902 (6, 10) | 0.34 | 9.54 | 11.30 |
| 10^12 | 50,331,648 | 14,851,449 | 21,278,559 (9, 10) | 0.42 | 10.76 | 12.38 |
| 10^15 | 4,294,967,296 | 3,279,340,732 | 4,135,561,239 (13, 11) | 0.96 | 12.40 | 13.84 |
| 10^16 | 1.718·10^10 | 1.982·10^10 | 2.476·10^10 (12, 12) | 1.44 | 12.91 | 14.29 |
| 10^18 | 2.749·10^11 | 7.900·10^11 | 9.296·10^11 (24, 11) | 3.38 | 13.89 | 15.16 |

* **First win.** In base 2m−1, Behrend first beats base-3 at
  N* ∈ [174,104,643,090,797, 174,104,791,535,814] ≈ 1.741·10^14, found by bisection.
* **Interleaving.** A 401-point log-scan of [N*/10, 10N*] found 7 sign changes up to about
  1.07·10^15. The cause is that base-3 is a self-similar staircase: it is flat on
  [(3^j+1)/2, 3^j] at 2^j and then catches up.
* **Staircase ratios.** Behrend/base-3 at the ends 3^j of the flat stretches is 0.712, 0.781,
  0.907, 1.098, 1.269, 1.467 for j = 27–32. Just below the next jump, (3^{j+1}+1)/2 − 1, it is
  0.473, 0.537, 0.662, 0.747, 0.883, 1.070.
* **How sure the first win is.** Both counts are non-decreasing in N, but base-3 has flat
  sub-stretches at every scale. Very short wins earlier than N* are therefore not ruled out
  rigorously, only by sampling: the quarter-decade grid from 10^3, the 401-point scan and
  every 3^j. [constructions_summary.json: staircase_ratios]
* **Base 2m.** The first grid win is at about 1.78·10^15.
* **The asymptotic formula is pessimistic here.** The actual construction's deficit is
  1.3–2.8 nats *smaller* than the leading term 2√(2ln2·lnN) throughout 10^3–10^18, because
  lower-order factors are positive at this scale.

### Random greedy

| N | sizes over trials | mean |
|---|---|---|
| 10^3 | 82, 81, 84, 83, 80 | 82.0 |
| 10^4 | 295, 297, 291, 296, 291 | 294 |
| 10^5 | 1054, 1033 | 1044 |

The empirical growth is about N^{0.55}. Random greedy lies below base-3 (105, 512, 2048)
but above Behrend at these N (34, 126, 462).

### Product construction

max over 2 ≤ M+1 ≤ 211 of log r_3(M+1)/log(2M+1) = log2/log3 = 0.630930. It is attained
exactly at M+1 = 2, 5, 14, 41, 122 (the Szekeres points). The runner-up is M+1 = 174 with
0.630650 (r = 40). Tensoring an exactly-optimal small set therefore never beats the Szekeres
exponent within the known range. If Szekeres-type equality r_3((3^n+1)/2) = 2^n held
forever, the product construction would never beat it.

### Skipped, and why

* **Elkin's refinement** (thin annulus plus removal of the progressions annulus points form,
  or Green–Wolf's random torus embedding) was not implemented. Its correctness depends on
  parameter choices and an averaging argument that I could not reproduce faithfully from
  the papers within budget.
* **EHPS 2024** was not implemented either. Its torus building blocks of area → 7/24 and the
  lifting argument are beyond a safe quick implementation.
* Only their *formulas* enter Task 4. The EHPS constant C = 2√(log2(24/7)) < 2√2, in
  r_3(N) ≥ N·2^{−(C+o(1))√log2 N}, was checked against Theorem 1.1 of arXiv:2406.12290
  (HTML).

---

## 4. "Uncanny valley" numbers (Task 4) [uncanny_bounds.json, uncanny_bounds.csv]

All entries are deficits D = ln(N/r), so a set of size N·e^{−D}. Lower bounds come from
constructions (smaller D is better); upper bounds come from theorems (larger D is better).
All "o(1)" terms are dropped. The leading constants of the lower bounds are explicit:
Behrend, O'Bryant/Elkin with prefactor √360/(eπ^{3/2}), and EHPS. O'Bryant's constant C_k
for k ≥ 4 is not explicit. **Among the upper bounds only Gowers' c_5 is explicit.** The
others are tabulated for c ∈ {0.01, 0.1, 1}, with the implied multiplicative constant set
to 1.

### k = 3

| N | base-3 set (exact integer count) | Behrend form 2√(2ln2)√lnN | O'Bryant/Elkin explicit | EHPS 2024 form | Behrend construction (exact DP at 10^10; local-CLT beyond) |
|---|---|---|---|---|---|
| 10^10 | **8.47** | 11.30 | 10.02 | 10.65 | 9.54 |
| 10^100 | 84.70 | 35.73 | 33.88 | **33.69** | 35.06 |
| 10^1000 | 849.75 | 113.00 | 110.57 | **106.53** | 113.27 |
| 10^10000 | 8498.06 | 357.33 | 354.32 | **336.87** | 359.29 |

| N | Roth N/lnlnN | N/(lnN)^{1+c'} (Bloom–Sisask 2020, c'→0) | Kelley–Meka c(lnN)^{1/12}, c = .01 / .1 / 1 | Bloom–Sisask 2023 c(lnN)^{1/9}, c = .01 / .1 / 1 | Raghavan 2026 c(lnN)^{1/6}/lnlnN, c = 1 |
|---|---|---|---|---|---|
| 10^10 | 1.14 | 3.14 | .013 / .13 / 1.30 | .014 / .14 / 1.42 | 0.54 |
| 10^100 | 1.69 | 5.44 | .016 / .16 / 1.57 | .018 / .18 / 1.83 | 0.46 |
| 10^1000 | 2.05 | 7.74 | .019 / .19 / 1.91 | .024 / .24 / 2.36 | 0.47 |
| 10^10000 | 2.31 | 10.04 | .023 / .23 / 2.31 | .031 / .31 / 3.05 | 0.53 |

**Gap** between the best lower bound and the strongest non-claimed upper bound with all
unknown constants set to 1:

| N | gap (nats) | factor | best lower bound | best upper bound |
|---|---|---|---|---|
| 10^10 | 5.33 | 10^{2.3} | base-3 | N/(lnN)^{1+c'} |
| 10^100 | 28.25 | 10^{12.3} | EHPS | N/(lnN)^{1+c'} |
| 10^1000 | 98.79 | 10^{42.9} | EHPS | N/(lnN)^{1+c'} |
| 10^10000 | 326.83 | **10^{141.9}** | EHPS | N/(lnN)^{1+c'} |

At 10^10000, a factor of about 10^142 separates what is constructed from what is excluded.
At 10^10 the best lower bound is the classical digit set (Erdős–Turán 1936, credited to Szekeres), not any asymptotic formula.

Crossover scales:

| comparison | log10 log10 N at crossover |
|---|---|
| Bloom–Sisask 2023 beats (lnN)^{−1}-type, c = 1 / 0.1 / 0.01 | 13.0 / 24.4 / 34.8 |
| Kelley–Meka 2023 beats (lnN)^{−1}-type, c = 1 / 0.1 / 0.01 | 19.6 / 34.5 / 48.2 |
| Raghavan 2026 beats Bloom–Sisask 2023 (same c) | 33.75 |

* Kelley–Meka with c = 0.01 does not even prove r_3(N) < N/2 until log10 N > 5.3·10^21
  (log10 N > 5.3·10^9 for c = 0.1).
* The Raghavan form is the abstract's exp(−c(logN)^{1/6}(loglogN)^{−1}), checked on arXiv;
  a stronger theorem statement was reported by another agent and is not verified here.

### k = 4

* **Lower bound.**
  * O'Bryant, n = ⌈log2 4⌉ = 2, constant C unknown and set to 1: D = 10.42, 34.28, 110.97,
    354.72.
  * The inherited bound r_4 ≥ r_3 ≥ EHPS gives 10.65, 33.69, 106.53, 336.87.
  * The explicit product construction (§3) uses the exact 4-AP-free witness of size 48 in
    [0, 106], found by our solver at N = 107, as digits in base 213. Its exponent is 0.7221
    and its deficits are **7.54** at 10^10, then 63.8, 641.8 and 6402.9.
  * So the best lower bound at 10^10 is a tensor power of a computer-found set. **From
    10^100 on, the best known lower bound for 4-APs is the 3-AP construction.**
* **Upper bounds.**
  * Green–Tao 2017, N/(lnN)^c: D = c·lnlnN, i.e. 3.14c, 5.44c, 7.74c, 10.04c.
  * OpenAI manuscript (2026, claimed for all k ≥ 3, not independently verified), with c = 1:
    D = (lnN)^ε = 1.03–1.11 for ε = 0.01 and 1.37–2.73 for ε = 0.1.
* **Gap** with constants set to 1: 4.40 nats at 10^10, then 28.25, 98.79 and 326.83 at
  10^10000. From 10^100 on these are the same numbers as for k = 3, because
  Green–Tao (c=1) and Bloom–Sisask 2020 (c'→0) share the lnlnN shape.

### k = 5

* **Lower bound.**
  * O'Bryant, n = 3, with C = 1: D = 12.79, 27.84, 60.70, 131.96.
  * The inherited EHPS bound gives 10.65, 33.69, 106.53, 336.87.
  * The explicit base-5 set (digits {0,1,2,3}, prime-k construction, exact count) gives
    **3.02** at 10^10, then 31.85, 319.1 and 3192.3.
  * Comparing the two *formulas*: 6·ln2·(log2 N)^{1/3} for O'Bryant against EHPS's
    C·ln2·√(log2 N), the inherited 3-AP bound is better below log2 N = 129.8, i.e.
    N ≈ 10^{39.07}. In absolute terms, both lose to the elementary base-5 set at 10^10.
    At 10^100 the base-5 set (31.85) still beats EHPS but not O'Bryant with C = 1 (27.84),
    and O'Bryant's C is unspecified.
* **Upper bounds.**
  * Gowers 2001 has the explicit constant c_5 = 2^{−2^{14}} ≈ 10^{−4932.08}. That gives
    D ≈ 10^{−4932} even at N = 10^10000: numerically r_5 ≤ N(1 − 10^{−4932}).
  * Leng–Sah–Sawhney 2024, N·exp(−(lnlnN)^{c_5}): D = 1.01–1.02 (c_5 = .01), 1.12–1.26
    (c_5 = .1), 3.14–10.04 (c_5 = 1).
* **Gap**, with LSS exponent 1 as the strongest upper bound: 22.40 nats at 10^100, 52.96 at
  10^1000 and 121.91 (10^{52.9}) at 10^10000.
* **At 10^10 the gap is negative (−0.11 nats).** The explicit base-5 set has deficit 3.02,
  while "LSS with exponent 1 and constant 1" would demand at least 3.14. So the placeholder
  constants are *refuted* by an elementary construction. Any true LSS constant pair must
  make the bound weaker than that at N = 10^10. With implied constant 1 this means
  c_5 < 0.968.

---

## 5. Structure checks (Task 5) [structure_checks.json, k3_maxsets.csv]

### 5.1 Increments and chains

* r(N+1) − r(N) ∈ {0, 1} everywhere, for all four b-files.
* r_3 ≤ r_4 ≤ r_5 ≤ r_6 holds for N ≤ 115.

Adjacent ratios at N = 115: r_3/r_4 = 0.600, r_4/r_5 = 0.746, r_5/r_6 = 0.870. At N = 20
they were 0.75, 0.75 and 0.94. They decay slowly and non-monotonically; r_4/r_5 dips to 0.688
at N = 100 and rises back to 0.746 at 115. The data say nothing about whether
r_k/r_{k+1} → 0, which is the Szemerédi-attributed question in Erdős's survey.

### 5.2 Subadditivity r(m+n) ≤ r(m) + r(n)

Zero violations in 11,130 (k=3, N ≤ 211), 5,041 (k=4) and 3,306 (k=5) pairs. That is
guaranteed by splitting the interval, so it is a data-integrity check.

Slack histograms (k=3) run from 0 to 14, with mode 6 and 64 tight pairs. Tight splits with
both parts ≥ 2 exist only at N = 5, 6, 11, 13, 14, 15, 16, 26, 32, 41, 42, 84, 122, 123, 165
(k=3). For every other N, a maximum set cannot be glued from two maximum halves.

### 5.3 Doubling and tripling

* r_3(2N) = 2r_3(N) only for N ∈ {1, 3, 7, 8}. The defect 2r(N) − r(2N) grows to 14.
* r_3(3N−1) ≥ 2r_3(N) holds throughout: two copies at distance 2N−1 have no cross AP. It is
  an equality at N = 1–6, 13–17, 26, 27, 30, 32, 33, 36, 37, 40–45, 54, 63, 64 among the
  N ≤ 70 testable.
* For k = 5, doubling is exact surprisingly often: r_5(2N) = 2r_5(N) at N = 1, 2, 5, 6, 7, 10,
  22, 23, 32, 35, 47, 48.

### 5.4 Szekeres values and a prime-k analogue

| n | (3^n+1)/2 | r_3 | 2^n |
|---|---|---|---|
| 1 | 2 | 2 | 2 |
| 2 | 5 | 4 | 4 |
| 3 | 14 | 8 | 8 |
| 4 | 41 | 16 | 16 |
| 5 | 122 | 32 | 32 |
| 6 | 365 | unknown (beyond every b-file) | 64 |

For k = 5 (prime), the integers avoiding the digit 4 in base 5 have 4^n elements in
[1, (3·5^n+1)/4]. The data show **r_5(4) = 4, r_5(19) = 16, r_5(94) = 64**: equality for
n = 1, 2, 3. The next case, N = 469, is unknown. Each of these points starts a long plateau,
for example r_5 = 64 on N = 94–104.

### 5.5 Shape of r(N)/N

* r(N)/N is a sawtooth: it rises exactly at the jump points and falls on plateaus.
* The density at the *start* of plateaus is not monotone. For k=3 it increases at N = 5, 14,
  26, 32, 41, 74, 84, 95, 114, 122, 165, 169; for example 0.2623 at 122 and 0.2303 at 165
  versus 0.2308 at 169.
* The longest k=3 plateaus are [174, 193] at r = 40 (20 values), [122, 136] at r = 32 and
  [41, 50] at r = 16.
* For k=5 the start-of-plateau density rises above earlier values repeatedly, e.g. 0.6809 at
  N = 94 against 0.6600 at N = 50.

### 5.6 Number of maximum 3-AP-free sets and reflection orbits

Every maximum set was enumerated for N = 1–108: runs 1–100 and 101–108, with N = 109
stopped by the cap. All 108 counts equal **A262347** (OEIS b-file to N = 140); no mismatch.

* The set is **unique** (hence self-symmetric) at N = 1, 2, 5, 14, 30, 41, 74, 84 and 104.
  OEIS adds 114 and 122 beyond our range. At N = 14 and 41 the unique set is the Szekeres
  set. At N = 30, 74, 84 and 104 it is not; for example, at N = 84 it is
  {1,3,4,8,9,16,18,21,22,25,30,37,48,55,60,63,64,67,69,76,77,81,82,84}.
* All maximum sets form **a single reflection orbit** at N = 1, 2, 4, 5, 14, 20, 24, 26, 30,
  32, 36, 41, 54, 58, 63, 74, 75, 84, 100, 104 and 105. At every other N ≤ 108 there are
  several genuinely different extremal sets.
* The counts explode elsewhere: 7,726 sets in 3,903 orbits at N = 50, and 2,879 at N = 91.
  OEIS gives 177,355 at N = 136, the end of the 122–136 plateau.
* Plateau ends carry many maximum sets and plateau starts carry very few. A plateau end is
  where the extremal size has the most room.

---

## 6. What the data suggest, and what they cannot show

**Suggest** (heuristic only):

* Over N ≤ 211, r_3 behaves locally like a power N^{0.67±0.03}, slightly above the Szekeres
  exponent 0.631. That is consistent with base-3 being near-optimal in windows around
  (3^n+1)/2.
* L/√lnN is creeping upward (0.46 → 0.69), still far below the EHPS ceiling of 2.22.
* At these scales, maximum sets are rigid and often unique. Some are Szekeres sets
  (N = 14, 41, 122); others are not (N = 30, 74, 84, 104).

**Cannot show:**

* Any limiting exponent θ for L ~ (lnN)^θ. The data's "θ" is 0.28 by the direct ratio and
  1.17 by a fit; both are artefacts.
* Whether L/√lnN converges, and whether the true size is Behrend-like or Kelley–Meka-like:
  at this scale the two regressors are 0.999 correlated.
* Any statement about r_k/r_{k+1} → 0.
* Whether the Szekeres equality persists at N = 365. Behrend says it must fail eventually,
  but the first failure is unknown.
* Anything that requires the o(1) in the exponent. A relative asymptotic needs L to within
  o(1) additively; the data's own RMS is 0.03, and the *theoretical* gap at 10^10000 is about
  327 nats.

---

## Gaps, holes and blindspots

* **Verification is partial, not total.** About 33% of the k=3 b-file range (153–211),
  about 23% of k=4 (110–142) and about 7% of k=5 (108–115) were *not* recomputed. The
  structure checks and fits for those N rest on OEIS values alone.
* **UNSAT steps are trust-the-code.** Every SAT step has a re-checked witness. UNSAT steps,
  which make up most of the values, carry no certificate (no DRAT proof, no search log), so
  a bug that wrongly prunes could produce a matching-but-wrong pattern. Agreement with an
  independent prior computation (OEIS) is strong evidence, but not a proof. The bounds use
  only self-computed r values, so an early error would propagate. None was seen.
* **The counting mode has only one external cross-check.** It agrees with A262347 for all
  108 N computed, but it relies on the same pruning code as the decision mode. Orbit counts
  have no external reference at all; OEIS does not list them. Counts for 109 ≤ N ≤ 140 were
  not recomputed.
* **Timing is noisy.** Other agents shared the machine, and the k=4 and k=5 runs shared it
  with each other. The node counts are the reliable cost measure.
* **The "growth factor" is a regression over UNSAT rows in the top half of each range**, and
  plateau structure makes it lumpy. The 10^2–10^3-hour estimate for N = 212 is
  order-of-magnitude only.
* **Behrend counts are exact only up to 10^18.** The Task 4 values beyond 10^10 use a
  local-CLT approximation, calibrated against the exact DP to 0.05–0.13 nats at 10^6–10^18.
  "Best m" is searched up to 3× a heuristic optimum, not proven optimal.
* **Constructions not tried.** Behrend variants with other norms, digit sets or mixed radices
  could move the 1.74·10^14 crossover. So could stacking several shells with a carry buffer.
* **Constants in Task 4 are placeholders.** Their c ∈ {0.01, 0.1, 1} and implied constant 1
  are not from the papers. Using the true implied constants (unknown, possibly enormous)
  could shift every crossover by many orders of magnitude.
* **Literature checks were partial.**
  * Verified: the OpenAI manuscript's Theorem 1.1, read in the local copy downloaded by
    another agent (`opus-dossier\sources\quasipoly_AP_paper.txt`).
  * Verified on arXiv: Raghavan (abstract), EHPS (Theorem 1.1 in the HTML version) and
    O'Bryant (abstract).
  * From memory, not re-checked today: Kelley–Meka, Bloom–Sisask, Green–Tao, Leng–Sah–Sawhney
    and Gowers.
* **Fitting choices.** Least squares on L treats each N equally, but plateaus make
  neighbouring points highly dependent, so the effective sample size is closer to the 38
  jump points. Weighted or plateau-collapsed fits are only partly explored (the jump-point
  fits).
* **The "(lnN)^{1/6} hypothetical" row in Task 4 is a shape, not a theorem.** A Zenodo claim
  reported in FRONTIER.md was not checked here.

## Weird, opposite and distorted angles

* **Opposite crossover.** The asymptotically *superior* lower-bound construction (Behrend)
  is numerically inferior at every sampled N below 1.7·10^14. The asymptotically *superior* upper
  bounds (Kelley–Meka, Bloom–Sisask, Raghavan) are numerically weaker than a 2020-style
  (lnN)^{−1−c} bound until log10 log10 N ≈ 13–35. In both directions the "best" theorem is
  the worst number on any physical scale.
* **Borrowed bounds win.** Among the formulas, for k = 4 beyond about 10^100 and for k = 5
  below about 10^39, the best lower bound for longer progressions comes from the 3-AP
  construction. In absolute terms, at N = 10^10 all formulas lose to classical digit sets.
* **Computer-found sets as building blocks.** For k = 4 at N = 10^10, the best explicit
  lower bound found here is a tensor power, in base 213, of the 48-element witness the
  exact solver produced for N = 107. Exact small-N data feed back into large-N bounds,
  though only with a fixed exponent (0.722 < 1).
* **Placeholder constants are falsifiable.** With every unknown constant set to 1, the
  Leng–Sah–Sawhney bound for k = 5 at N = 10^10 contradicts an explicit construction
  (gap −0.11 nats). Tables that "plug in c = 1" can thus be internally inconsistent, so
  every table of this kind, including this one, is illustrative only.
* **Not a point.** The Behrend/base-3 crossover is an interleaved band about a factor 6 wide.
  "Where does Behrend first win" depends on the base convention (2m versus 2m−1) by a factor
  of about 10.
* **Greedy = optimal = lexicographic, and then not.** The lexicographic greedy set *is* the
  Szekeres set. It is exactly optimal in four windows up to 136, then falls behind (32
  versus 43 at 211). Random greedy is worse than both but beats Behrend up to at least 10^5.
* **Hard SATs.** "r jumps" can be as hard as "r stays". N = 145 needed 9.5·10^9 nodes to
  *find* a set.
* **Negative "exponents".** lnL/lnlnN is negative until N ≈ 44. Any "θ from data" is
  literally sign-unstable.
* **Toolchain artefact.** The exact solver crashed with -O3 -march=native under MinGW (AVX
  spills to a 16-byte-aligned Windows stack). A purely software-environment bug could
  masquerade as a mathematical anomaly if outputs were not cross-checked.
* **Uniqueness islands.** At N = 14, 41 and 122 (Szekeres) the extremal set is unique and
  self-symmetric. At N = 30, 74, 84 and 104 it is unique and *not* a Szekeres set.
  Uniqueness is not a signature of the digit construction.
* **Density can go up.** r(N)/N is a sawtooth, and even the density at plateau starts is
  non-monotone, e.g. r_5(94)/94 = 0.681 > r_5(50)/50 = 0.660 and r_3(169)/169 > r_3(165)/165.
  "Density decreases with N" is false at every k checked, even along plateau starts.

## Leads not followed

1. **Certify the UNSAT steps.** Emit DRAT-style or search-tree certificates, or re-run with a
   different algorithm (CP-SAT/SAT with the same window cardinalities), for an independent
   proof of N ≤ 152.
2. **A smarter exact algorithm for 153–212.** Options include two-ended search, which applies
   the cross-reflections between the forced endpoints early, and DP-based interval bounds at
   shallow depth. Another is meet-in-the-middle over near-extremal halves (tight splits are
   rare, see §5.2). Then attack Ergezer's two resistant r_3(212) chunks.
3. **Extend A262347** (counts beyond N = 140) and tabulate orbit counts, which OEIS does not
   list.
4. **N = 365.** Search heuristically for a 65-element 3-AP-free set in [1, 365]. Finding one
   would give the first counterexample to Szekeres-type equality.
5. **Implement Elkin / Green–Wolf and EHPS faithfully,** and re-measure the crossover with
   base-3 and with plain Behrend.
6. **k = 6:** A003005 (to N = 147) was downloaded but not recomputed. The solver supports
   it directly.
7. **Entropy side.** Count all k-AP-free subsets, log2 I_k(N), and compare with r_k(N). This
   bears on the counting results quoted in FRONTIER.md.
8. **Plateau-aware statistics.** Use change-point models for plateau lengths (e.g. the
   lengths following Szekeres points) instead of smooth fits of L.
9. **Product constructions with near-optimal digit sets,** using non-extremal sets with better
   "carry room", and mixed-radix Behrend.
