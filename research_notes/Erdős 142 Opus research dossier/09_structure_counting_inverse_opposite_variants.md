# 09 — Structure of extremal and near-extremal AP-free sets, counting, supersaturation and opposite problems, sparse random analogues, recursive/self-similar structure, and distorted variants of r_k(N) (Erdős #142)

> Researcher scope 09. Compiled 2026-11-29 (today). Training data may be stale; every 2024–2026 item below was fetched from a primary page (arXiv abstract/PDF, OEIS, erdosproblems.com via Firecrawl, journal/Crossref pages) unless tagged otherwise.
>
> Tags: **[PROVEN]** (with citation) · **[PROVEN-comp]** (exhaustive computer search: published data, or my own enumeration with method stated) · **[CONSENSUS]** · **[HEURISTIC]** · **[SPECULATION]** · **[UNVERIFIED]**. "Derived here" = an elementary argument written out in this note that I did not find in the literature; it is checkable but has not been refereed.
>
> Own computations: Python 3.12 scripts in the session scratchpad `E:\Temp\claude\0172d9c51aac2f3f\70dfd4ed-4e1f-4327-9287-24c0f417adf2\scratchpad\comp\` (maxsets.py, maxsets2.py, zn.py, zn_brute.py, ce_ratio.py, plateaus.py). They are NOT in the project folder (I write only this file). All numbers needed are reproduced below. Where they overlap OEIS, they agree with OEIS exactly.
>
> Cross-links: (02) k=3 upper bounds; (03) constructions; (04) k≥4; (05) exact values/computation; (06) analogues; (08a) meaning of "asymptotic formula"; (08b) beliefs; (10) formalization; (12) blockbusting; (13) critique.
>
> **Five headline items for the report writer**
> 1. **New in 2026, in scope:** Morris–Ortega–Rué (arXiv 2607.17746, v1 20 Jul 2026) prove the Cameron–Erdős counting conjecture #{k-AP-free subsets of [n]} = 2^{(1+o(1))r_k(n)} **for k ≥ 5 along an infinite sequence of n**, and 2^{O(r_k(n))} **for all n and all k ≥ 3**. Their method needs a Behrend/Rankin-type lower bound r(n) ≥ n·exp(−O((log n)^γ)) with **γ < 1/2**; Behrend's exponent for k = 3, 4 is exactly 1/2, the boundary. k = 3, 4 and "all n" remain open (their Question 7.1).
> 2. **Small-N extremal structure is fully tabulated** (OEIS A262347, n ≤ 140): maximum 3-AP-free subsets of [N] are unique exactly for N ∈ {1, 2, 5, 14, 30, 41, 74, 84, 104, 114, 122} (plus N = 0). This includes **every Szekeres point (3^k+1)/2, k ≤ 5**, where the unique maximiser is the ternary "Cantor" set. Between jumps of r_3 the number of maximisers explodes, reaching 177,355 at N = 136.
> 3. **No inverse or stability theorem** for near-extremal 3-AP-free subsets of [N] was found. The only "stability-like" signal is a data pattern: the maximiser counts just after successive Szekeres points coincide (1, 4, 14, 41, 99 after both N = 41 and N = 122).
> 4. **Every "neighbour function" examined is a shadow of r_k.** Supersaturation, popular differences, the many-k-APs-but-no-ℓ-AP function F_k(N,ℓ), the finite-range density, Z_N, arbitrary ground sets and the sparse random version are each equivalent to r_k up to constants or polynomial factors, or are bounded only through r_k. None gives a route to an asymptotic formula that is easier than #142 itself.
> 5. **Provable recursions are "blind" to the shape.** Subadditivity, r_k(mn) ≤ n·r_k(m) and the digit product r_k((2m−1)n) ≥ r_k(m)·r_k(n) are satisfied by N·exp(−c(log N)^β) for every β ∈ (0,1]. A multiplicative *upper* recursion is false. All exact data (N ≤ 211) lie in a pre-asymptotic, Cantor-like regime (local growth exponent about 0.5–0.85).

---

## Q1. What is known about the structure of maximum or near-maximum 3-AP-free subsets of [N]: uniqueness, symmetry, Szekeres-like structure at small N, inverse or stability theorems?

### Takeaway
At small N the structure is fully computable and strange. Maximum 3-AP-free subsets of [N] are unique only at certain "jump points" of r_3, including all Szekeres points N = (3^k+1)/2 with k ≤ 5, where the unique maximiser is the ternary Cantor set. Elsewhere there are up to 177,355 maximisers, and often none is reflection-symmetric. Asymptotically nothing structural is known. No uniqueness, symmetry, inverse or stability theorem for near-extremal sets in [N] was found, and Behrend's sphere construction has itself been beaten (Elsholtz–Hunter–Proske–Sauermann 2024), so even the conjectural shape of extremisers is open.

### Cited Findings
**Exact values (scope 05 owns this; recorded for context)**
- r_3(N) is known for N ≤ 211: OEIS A003002 b-file by F. A. C. Cariboni, ending r_3(209..211) = 43. Selected values: r_3(14)=8, r_3(41)=16, r_3(122)=32, r_3(137)=33 **[PROVEN-comp]** — [OEIS A003002 b-file](https://oeis.org/A003002/b003002.txt); [OEIS A003002](https://oeis.org/A003002).
- Dybizbański (Electron. J. Combin. 19(2) (2012) P15, DOI 10.37236/2061) computed exact r(n) for all n ≤ 123 (previously known only for n ≤ 27 and 41 ≤ n ≤ 43). His abstract states that r(122) = 32 shows Szekeres's conjecture holds for k = 5 **[PROVEN-comp]** — [Dybizbański 2012](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v19i2p15).
- Gasarch–Glenn–Kruskal (arXiv 2501.01634, 3 Jan 2025) report exact values up to sz(186) by intelligent backtracking, and only bounds for 187 ≤ n ≤ 250. Their "thirds method" found optimal sets for all m ≤ 186 **[PROVEN-comp]** — [GGK 2025](https://arxiv.org/abs/2501.01634).
- Ergezer (arXiv 2606.04016, 31 May 2026) ran a SAT/CDCL search for a 44-element 3-AP-free subset of [212] and found none. He closed 18 hard subproblems with DRAT proofs but left 2 open, so r_3(212) = 43 is supported, not proven **[UNVERIFIED as a theorem]** — [Ergezer 2026](https://arxiv.org/abs/2606.04016).

**Number of maximum sets: uniqueness islands and plateau explosions**
- OEIS A262347 counts the "subsets of [1..n] of maximal size that are free of 3-term arithmetic progressions". It was started by N. McNew (2015) and extended by R. Israel and F. A. C. Cariboni; the b-file covers n = 0..140 **[PROVEN-comp]** — [OEIS A262347](https://oeis.org/A262347); [b-file](https://oeis.org/A262347/b262347.txt).
  - From the b-file, **a(n) = 1 exactly for n ∈ {0, 1, 2, 5, 14, 30, 41, 74, 84, 104, 114, 122}** within 0 ≤ n ≤ 140 **[PROVEN-comp]**.
  - **a(122) = 1**, so the 32-element Szekeres set T_5 is the *unique* maximum 3-AP-free subset of [122] **[PROVEN-comp]**.
  - Plateau counts (values of a(n) while r_3 stays constant), all **[PROVEN-comp]**:
    - r_3 = 4 on N = 5..8: 1, 4, 10, 25
    - r_3 = 8 on N = 14..19: 1, 4, 14, 43, 97, 220
    - r_3 = 16 on N = 41..50: 1, 4, 14, 41, 99, 266, 674, 1505, 3510, 7726
    - r_3 = 32 on N = 122..136: 1, 4, 14, 41, 99, 262, 641, 1341, 2996, 6366, 12405, 24635, 47295, 87435, **177355**; then r_3 jumps to 33 at N = 137 with a(137) = 8.
- **Own enumeration (agrees with A262347 for all N ≤ 60 and N = 64).** Method: branch-and-bound over 1..N in increasing order with include/exclude choices. A bitmask records the forbidden completions 2b − a, so a candidate b is rejected exactly when it closes a 3-AP with two earlier chosen elements. A suffix bound prunes: |S ∩ [i,N]| ≤ r_3(N−i+1), using A003002. Columns are N, r_3, number of maximisers, number that are reflection-symmetric (x ↦ N+1−x), and number of reflection orbits. Data source for r_3: [OEIS A003002](https://oeis.org/A003002) **[PROVEN-comp, this note; counts match A262347]**.
```
N r3 #max #sym #orb | N r3 #max #sym #orb | N r3 #max #sym #orb
1  1   1   1   1    | 21  9   18   0    9 | 41 16    1   1    1
2  2   1   1   1    | 22  9   62   0   31 | 42 16    4   2    3
3  2   3   1   2    | 23  9  232   0  116 | 43 16   14   2    8
4  3   2   0   1    | 24 10    2   0    1 | 44 16   41   7   24
5  4   1   1   1    | 25 10   33   1   17 | 45 16   99   7   53
6  4   4   2   3    | 26 11    2   0    1 | 46 16  266  10  138
7  4  10   2   6    | 27 11   12   0    6 | 47 16  674  26  350
8  4  25   5  15    | 28 11   36   0   18 | 48 16 1505  29  767
9  5   4   0   2    | 29 11  106   0   53 | 49 16 3510  44 1777
10 5  24   0  12    | 30 12    1   1    1 | 50 16 7726  80 3903
11 6   7   3   5    | 31 12   11   3    7 | 51 17   14   0    7
12 6  25   3  14    | 32 13    2   0    1 | 52 17   50   0   25
13 7   6   0   3    | 33 13    4   0    2 | 53 17  156   0   78
14 8   1   1   1    | 34 13   14   0    7 | 54 18    2   0    1
15 8   4   2   3    | 35 13   40   0   20 | 55 18    8   0    4
16 8  14   2   8    | 36 14    2   0    1 | 56 18   26   0   13
17 8  43   7  25    | 37 14    4   0    2 | 57 18   56   0   28
18 8  97   7  52    | 38 14   86  10   48 | 58 19    2   0    1
19 8 220  12 116    | 39 14  307  13  160 | 59 19    4   0    2
20 9   2   0   1    | 40 15   20   0   10 | 60 19    6   0    3
```
- **Explicit maximisers from my enumeration** **[PROVEN-comp, this note]**:
  - N = 14 (unique): {1,2,4,5,10,11,13,14} = T_3.
  - N = 41 (unique): {1,2,4,5,10,11,13,14,28,29,31,32,37,38,40,41} = T_4, where T_k = {1 + Σ_{i<k} ε_i 3^i : ε_i ∈ {0,1}}.
  - N = 30 (unique, not a Szekeres point): {1,3,4,8,9,11,20,22,23,27,28,30} = A ∪ (A+19) with A = {1,3,4,8,9,11}, a maximum set of [11] (r_3(11) = 6). It is reflection-symmetric.
  - N = 20: exactly two maximisers, {1,2,6,7,9,14,15,18,20} and its mirror image, so there is no symmetric maximiser.
  - The unique maximisers for N = 74, 84, 104, 114 are in Cariboni's listing file [a262347.txt](https://oeis.org/A262347/a262347.txt) (n = 4..130). I could not parse it (1.9 MB, grouped by cardinality and maximum).
- **Symmetry fails often.** No maximiser is reflection-symmetric for N ∈ {4, 9, 10, 13, 20–24, 26–29, 32–37, 40, 51–60} **[PROVEN-comp, this note]**.
- **Longest plateaus of r_3 up to 211** (start–end, value, length): 174–193 (40, 20 values); 122–136 (32, 15); 41–50 (16, 10); 194–203 (41, 10); 63–70, 74–81, 84–91 and 137–144 (8 values each). The largest one-step increase of r_3 is 1 **[PROVEN-comp, from A003002]** — [A003002 b-file](https://oeis.org/A003002/b003002.txt).

**Szekeres's conjecture: the self-similar regime**
- Erdős–Turán's base-3 lower bound gives r(3,(3^t+1)/2) ≥ 2^t. Szekeres conjectured equality for every t; the secondary summaries I found disagree on how far it has been verified (k ≤ 4 vs k = 5) **[PROVEN for the lower bound]** — [Dybizbański 2012](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v19i2p15); [GGK course notes](https://www.cs.umd.edu/users/gasarch/COURSES/858/S18/3free.pdf).
- The conjecture is true for k ≤ 5: r_3(2)=2, r_3(5)=4, r_3(14)=8, r_3(41)=16, r_3(122)=32 **[PROVEN-comp]** — [A003002](https://oeis.org/A003002/b003002.txt). It is false for large k, because 2^k = N^{log_3 2 + o(1)} ≈ N^{0.631} while Behrend's construction gives N^{1−o(1)} **[PROVEN]**. Behrend's bound with Elkin's log^{1/4} factor is quoted in [BLS](https://arxiv.org/abs/1605.03172).

**Inverse / stability**
- Targeted searches found **no stability theorem** for near-extremal 3-AP-free subsets of [N], and no result saying near-extremal sets are "Behrend-like" or "Cantor-like". This negative result is **[UNVERIFIED]** — absence in my search, not proof of absence — [example search hit, Gasarch's Roth notes](https://www.cs.umd.edu/users/gasarch/TOPICS/mathnotes/roth.pdf).
- The only robust inverse-type structure is density increment. A dense 3-AP-free set (or a sifted version of it) has noticeably larger density on a structured set: a long AP, Bohr set or subspace (Roth/Meshulam; Kelley–Meka sifting) **[CONSENSUS]** — [Kelley–Meka arXiv 2302.05537](https://arxiv.org/abs/2302.05537).
- Finite-field contrast (cap sets): the maximum caps in AG(n,3) for n = 1..6 have sizes 2, 4, 9, 20, 45, 112.
  - Every 45-cap in AG(5,3) is obtained by deleting an 11-hyperplane from the 56-point Hill cap in PG(5,3), and the 45-cap type is unique (Edel–Ferret–Landjev–Storme) **[PROVEN]** — [EFLS PDF](https://mathi.uni-heidelberg.de/~yves/Papers/EFLS.pdf).
  - AG(6,3): Potechin, "Maximal caps in AG(6,3)", Des. Codes Cryptogr. 46(3) (2008) 243–259 **[PROVEN per secondary table; uniqueness not checked]** — [Crossref](https://api.crossref.org/works/10.1007/S10623-007-9132-Z).
- Behrend's sphere is not the extremal shape. Elsholtz–Hunter–Proske–Sauermann (arXiv 2406.12290, 18 Jun 2024) give "the first improvement upon a classical construction of Behrend from 1946" beyond lower-order factors (a quasipolynomial improvement). Over F_p^n they give (cp)^n with an absolute c > 1/2 **[PROVEN]** — [EHPS](https://arxiv.org/abs/2406.12290). The paper merges Hunter's arXiv 2401.16106 (v3 2 Jul 2024) — [Hunter](https://arxiv.org/abs/2401.16106) — and Elsholtz–Proske–Sauermann's arXiv 2401.12802. Constants and structure: see scope 03.
- **Arbitrary ground sets (Erdős #201).** G_k(N) is the size guaranteed for a k-AP-free subset of *any* N-element set of integers, so G_k(N) ≤ R_k(N) (R_k = r_k, the interval case). The inequality can be strict: G_3(5) = 3 < R_3(5) = 4, and G_3(14) ≤ 7 < 8. Komlós–Sulyok–Szemerédi proved R_k(N) ≪_k G_k(N). Erdős's question lim R_3(N)/G_3(N) = 1 is open **[PROVEN / OPEN per site]** — [Erdős #201](https://www.erdosproblems.com/201). Semchankau (Math. Notes 102 (2017) 396–402; arXiv 2010.04490) says "it is sufficient, in a certain sense, to consider the interval" **[UNVERIFIED exact statement]** — [Semchankau](https://arxiv.org/abs/2010.04490).

### Inferences
- **Elementary structure facts (derived here; all trivially checkable)** **[PROVEN-elementary]**:
  1. On a plateau interior, i.e. when r_3(N) = r_3(N−1) ≥ 1, every maximiser S of [N−1] gives two distinct maximisers S and S+1 of [N]. So **uniqueness can occur only at jump points** of r_3; all 11 observed uniqueness islands are jump points.
  2. At a jump point (r_3(N) > r_3(N−1)), **every maximiser contains both 1 and N**. Otherwise it would fit in [1, N−1] or [2, N].
  3. Along a plateau the count a(N) is **non-decreasing**, since S ↦ S is an injection.
  4. A unique maximiser is reflection-symmetric.
- **Self-similar "echo" [SPECULATION].** The plateau counts after successive Szekeres points converge term by term:
  - 5-plateau: 1, 4, 10, 25
  - 14-plateau: 1, 4, 14, 43, …
  - 41-plateau: 1, 4, 14, 41, 99, 266, …
  - 122-plateau: 1, 4, 14, 41, 99, 262, …

  The agreement grows by roughly two terms per level. This suggests that maximum sets in [(3^k+1)/2 + i] for small i are T_k with *local boundary modifications*, and that their number tends to a limit c(i) as k → ∞. That would be a stability phenomenon at Szekeres scales, valid only while Cantor sets are extremal (k ≤ 5 is all we know). It is the only stability-like signal found anywhere, and it lives in the asymptotically wrong regime.
- An asymptotic formula for r_3 must be compatible with violent non-uniqueness (tens of thousands of maximisers), absent symmetry and Cantor-type rigidity at special N. It will describe a size function, not a canonical extremal object **[HEURISTIC]**.
- All exact data (N ≤ 211) are pre-asymptotic. The density at Szekeres points falls 1, 0.8, 0.5714, 0.3902, 0.2623, a factor of about 0.67–0.7 per tripling, which is Cantor-like. Extrapolating extremal *structure* from data is therefore likely to mislead **[HEURISTIC]**.

### Gaps
- Where Szekeres first fails: is r_3(365) > 64? The exact range stops at 211, and I found no lower-bound construction beating 2^6 at N = 365.
- The structure of the unique non-Szekeres maximisers at N = 74, 84, 104, 114 was not examined (file not parsed). Are they unions A ∪ (A+t) like N = 30?
- Is a(N) = 1 for infinitely many N? Unknown. Is a(N) unbounded along jump points? Unknown.
- No stability or inverse theorem for near-maximum sets in [N]: nothing found for "|A| ≥ (1−ε)r_3(N) ⇒ A is close to X".
- For which N does a reflection-symmetric maximiser exist? Data only.
- Do near-maximum sets for large N look Behrend-like, EHPS-like, Cantor-like or random-like? No theory, and no data beyond N ≈ 211.

---

## Q2. Counting: number of k-AP-free subsets of [N] (Cameron–Erdős; Balogh–Liu–Sharifzadeh 2^{O(r_k(N))}; is 2^{(1+o(1))r_k(N)} known?), and how this relates to an asymptotic formula for r_k itself

### Takeaway
As of 2026-11-29 the answer is **partially yes**: 2^{(1+o(1))r_k(N)} is known for **k ≥ 5 along an infinite sequence of N**, and 2^{O(r_k(N))} for **all N and k ≥ 3** (Morris–Ortega–Rué, July 2026 preprint). This strengthens Balogh–Liu–Sharifzadeh (IMRN 2017: 2^{O(r_k)} for infinitely many N). For k = 3, 4, and for all N, the (1+o(1)) form is open. The method fails exactly because (a) Behrend-type lower bounds have exponent 1/2, the boundary case, and (b) "smoothness" of r_k across scales is available only along subsequences. That smoothness is precisely what an asymptotic formula would supply. Small-N data (N ≤ 80) give log_2(count)/r_3 ≈ 1.5–1.9 and rising, nowhere near 1.

### Cited Findings
- **Cameron–Erdős** ("On the number of sets of integers with various properties", Number Theory (Banff 1988), de Gruyter 1990, 61–79) asked whether the number R_k(n) of k-AP-free subsets of [n] is 2^{(1+o(1))r_k(n)}. They improved the trivial lower bound by proving **limsup_n R_k(n)/2^{r_k(n)} = ∞** **[PROVEN]**, as quoted in — [BLS arXiv 1605.03172](https://arxiv.org/abs/1605.03172).
- **Trivial sandwich:** 2^{r_k(n)} ≤ R_k(n) ≤ Σ_{i ≤ r_k(n)} C(n,i) ≤ 2^{r_k(n) log_2(en/r_k(n))} **[PROVEN]** — [MOR eq. (1)](https://arxiv.org/abs/2607.17746).
- **Containers.** Balogh–Morris–Samotij (JAMS 28(3) (2015) 669–709) and Saxton–Thomason (Invent. Math. 201(3) (2015) 925–992): for every β > 0 there is C such that, for m ≥ C n^{1−1/(k−1)}, at most β^m·C(n,m) of the m-subsets of [n] are k-AP-free. This implies the sparse random Szemerédi theorem **[PROVEN]** — [Nenadov arXiv 2109.02964 (short inductive proof)](https://arxiv.org/abs/2109.02964).
- **Balogh–Liu–Sharifzadeh** (Int. Math. Res. Not. IMRN 2017, 6168–6186; arXiv 1605.03172, 10 May 2016) **[PROVEN]** — [BLS](https://arxiv.org/abs/1605.03172):
  - Thm 1.2: R_k(n) = 2^{O(r_k(n))} for infinitely many n.
  - Cor 1.3: for every ε > 0 there is b such that the set of n with R_k(n) ≤ 2^{b·r_k(n)} has upper density ≥ 1 − ε.
  - Thm 1.4 (all n): if r_k(n) ≤ n/h(n) with h(n) ≤ (log n)^c, then R_k(n) ≤ 2^{O(n/h(n))}.
  - Thm 1.6 (supersaturation): there are C = C(k) and an infinite sequence (n_i) such that every A ⊆ [n_i] with |A| = C·r_k(n_i) contains superlinearly many k-APs. The count is of order n·(n/r_k(n))^{k−1}, up to a (log n)^{3k−2} factor; the exact placement of the polylog was garbled in PDF extraction **[UNVERIFIED exact form]**.
  - BLS explicitly hedged: "it is not inconceivable that the answer to Question 1.1 is no".
- **Morris–Ortega–Rué** ("Counting subsets of integers free of arithmetic configurations", arXiv 2607.17746, v1 20 Jul 2026, 30 pp.; a preliminary version was presented at EUROCOMB 2025) **[PROVEN — preprint, v1 only, not yet refereed]** — [MOR](https://arxiv.org/abs/2607.17746):
  - **Thm 1.3:** for k ≥ 5, R_k(n) = 2^{r_k(n)(1+o(1))} for infinitely many n.
  - **Thm 1.4:** for k ≥ 3, R_k(n) ≤ 2^{O(r_k(n))} for **all** n.
  - **Thm 2.6 (general):** for a translation-invariant system A ⊆ Z^{m×kd}, if r_A(n) ≥ n^d·exp(−O((log n)^γ)) for some **0 < γ < 1/2**, then the number of A-free sets in [n]^d is ≤ 2^{(1+o(1))r_A(n)} for infinitely many n.
  - **Thm 2.7 (general):** if the same holds with 0 < γ < 1, the count is ≤ 2^{O(r_A(n))} for all n.
  - k ≥ 5 qualifies through Rankin's lower bound; k = 3, 4 have only the Behrend bound, with γ = 1/2.
  - **Lemma 4.2 (smoothness only along a subsequence):** under γ < 1/2 there is an infinite sequence (n_i) with r_A(n_i)/n_i^d ≥ (1 − 1/log log n_i)·r_A(m_i)/m_i^d, where m_i = n_i·e^{−(log n_i)^{1/2}}. They write that "such a hypothesis seems fundamentally necessary for our approach".
  - **Question 7.1:** does Thm 2.6 hold for k = 3, 4? For all n? They "believe the answer to both questions is positive". Even assuming a form like r_3(n) = n·exp(−√log n), "the random sampling argument … hits a natural obstacle".
  - **Question 7.2:** for which single equations is the count 2^{r_A(n)(1+o(1))}? Another stated goal is a k-independent constant in Thm 1.4; iterated containers are the cause of the k-dependence.
  - Side remark: after Kelley–Meka, BLS's all-n bound "became weaker than the trivial upper bound", and Thm 1.4 repairs this.
- **Counter-models where (1+o(1)) fails** **[PROVEN]** — [MOR intro](https://arxiv.org/abs/2607.17746):
  - Sidon sets: maximum size (1+o(1))√n, but the count lies between 2^{(1.16+o(1))√n} and 2^{(55+o(1))√n} (Saxton–Thomason). Kohayakawa–Lee–Rödl–Samotij sharpen the upper constant to log_2(32e) + o(1).
  - C_6-free graphs: at least 2^{1.0007·ex(n,C_6)} for infinitely many n (Morris–Saxton).
- **Models where (1+o(1)) holds for all n:** sum-free sets (Calkin, Bull. LMS 22 (1990) 141–144), antichains (Kleitman), intersecting families (Balogh–Das–Delcourt–Liu–Sharifzadeh, as cited by MOR) **[PROVEN]** — [MOR](https://arxiv.org/abs/2607.17746).
- **Higher-dimensional counting:** for X ⊆ Z^d with |X| ≥ 5 there are 2^{r_X(n)(1+o(1))} X-free subsets of [n]^d for infinitely many n (MOR Thm 1.8); for |X| ≥ 3, 2^{O(r_X(n))} for all n (Thm 1.9). Earlier work: Y. Kim (EJC 29(2) P2.53, 2022) on corner-free sets; Behague–Hyde–Morrison–Noel–Wright (Combinatorica 45 (2025) Paper 42) **[PROVEN]** — [MOR](https://arxiv.org/abs/2607.17746).
- MOR record the current best k = 3 upper bound as r_3(n) ≤ n·exp(−c(log n)^{1/6}(log log n)^{−1}), citing Raghavan, arXiv 2603.27045 (v3 15 May 2026), whose abstract states exactly this bound **[PROVEN — preprint]** — [Raghavan](https://arxiv.org/abs/2603.27045).
- **Own data (computed here from OEIS A051013, number of 3-AP-free subsets of [n], b-file to n = 80, and A003002)** **[PROVEN-comp]** — [A051013](https://oeis.org/A051013); [b-file](https://oeis.org/A051013/b051013.txt):
```
n   r3   R3(n)=#3-AP-free subsets   log2R/r3   log2R - r3   log2R / (r3*log2(e n/r3))
16   8   4151                       1.502       4.02        0.615
24  10   96847                      1.656       6.56        0.612
32  13   1794256                    1.598       7.77        0.583
40  15   27893419                   1.649       9.73        0.577
48  16   369130957                  1.779      12.46        0.587
64  20   45125832219                1.770      15.39        0.567
72  21   436770716627               1.841      17.67        0.572
80  22   3954433860697              1.902      19.85        0.575
```

### Inferences
- **The 1/2 coincidence [HEURISTIC].** The γ < 1/2 hypothesis of MOR Thm 2.6 coincides with Behrend's exponent √(log N). Some experts suspect the truth for k = 3 is N·exp(−Θ(√log N)) (scope 08b). If so, the MOR method fails *exactly at the truth*. Proving Cameron–Erdős for k = 3 would then need either a new supersaturation argument or the very regularity that #142 asks for.
- **"Longer progressions are easier" [INFERENCE].** For counting, k ≥ 5 is done while k = 3, 4 are not. This inverts the usual difficulty order, because Rankin's construction is relatively stronger than Behrend's (exponent 1/⌈log_2 k⌉ ≤ 1/3).
- **Counting as an entropy proxy [HEURISTIC].** If Cameron–Erdős holds for all n, then r_k(n) ~ log_2 R_k(n), so an asymptotic formula for r_k is equivalent to one for the log of the number of independent sets of the k-AP hypergraph on [n]. That number is the hard-core partition function at fugacity 1, which opens a statistical-mechanics portal (cluster expansions, entropy methods). R_k is better behaved than r_k: R_k(m+n) ≤ R_k(m)·R_k(n), so log R_k is subadditive, and it has no plateaus (it increases strictly).
- **Obstruction as a smaller target [INFERENCE].** Counting results need r_k to be smooth between scales n and n·e^{−√log n} (MOR Lemma 4.2), which is proved only along subsequences. Any asymptotic formula would give this at all n. So "smoothness of r_k at all n" (for example r_3(2n)/r_3(n) → 2; see Q6) is a *strictly weaker, concrete sub-problem of #142* that would also upgrade counting from "infinitely many n" to "all n".
- **Small-n data cannot decide Cameron–Erdős [HEURISTIC].** The ratio log_2 R_3/r_3 rises to about 1.9 by n = 80. Data at this scale are indistinguishable from a Sidon-like constant c > 1. The stable ratio of about 0.57–0.61 in the last column says R_3(n) behaves like C(n, r_3(n))^{0.57} at small n: the count is dominated by the multitude of near-maximum sets (compare the plateau explosions in Q1), not by subsets of a few extremal sets.
- **Progress causing regress [INFERENCE].** Improving the *upper* bound for r_3 (Kelley–Meka) made BLS's all-n counting theorem weaker than trivial, as MOR note: a quantitative advance in one neighbour function degraded a theorem about another.

### Gaps
- Is the count 2^{(1+o(1))r_k(n)} for k = 3, 4 (for any infinite sequence of n)? For any k and *all* n? (MOR Question 7.1.)
- An explicit or k-independent constant in R_k(n) ≤ 2^{O(r_k(n))}.
- Counting k-AP-free sets in Z_N, or cap sets in F_3^n (is the number of caps 2^{(1+o(1))·(max cap size)}?). Nothing found.
- The fine structure of the number of k-AP-free m-subsets for m between n^{1−1/(k−1)} and r_k(n) (the "counting curve").
- Supersaturation *just above* r_3(n): forced number of 3-APs in sets of size r_3(n)+t for small t. Nothing found beyond BLS/MOR at scale C·r_k(n).
- MOR is a 4-month-old v1 preprint and has not yet been independently checked.

---

## Q3. Supersaturation/Varnavides: minimum number of k-APs in sets of density δ; quantitative Varnavides; popular common differences (Bergelson–Host–Kra; Green; Green–Tao)

### Takeaway
Varnavides (1959) gives c(δ)N² 3-APs at density δ. Quantitatively the supersaturation function s_3(α) lies between exp(−O(log(1/α)^{12})) (Kelley–Meka in counting form; later work improves the exponent) and α^{c·log(1/α)} = exp(−c·log²(1/α)) (Behrend blow-up). It is therefore a polynomially equivalent shadow of r_3 with exactly the same gap. Popular differences: the constants α³ (k = 3, Green 2005) and α⁴ (k = 4, Green–Tao 2010) are sharp; the statement is false for k ≥ 5 (Ruzsa); and the threshold N_0(ε) grows like a tower of height Θ(log 1/ε) (Fox–Pham–Zhao 2023). Regularity-type structure therefore carries no usable quantitative information for r_3. The opposite problem — many k-APs but no ℓ-AP — is polynomially tied to r_ℓ(N)/N (Fox–Pohoata).

### Cited Findings
- **Varnavides,** "On certain sets of positive density", J. London Math. Soc. 34 (1959) 358–360: any A ⊆ [n] with |A| = Ω(n) contains Ω(n²) k-APs **[PROVEN]** — [BLS refs](https://arxiv.org/abs/1605.03172).
- **Croot–Sisask** (Proc. AMS 137 (2009) 805–809), as quoted by BLS: for every A ⊆ [n] and 1 ≤ M ≤ n, the number of 3-APs in A is at least (|A|/n − (r_3(M)+1)/M)·n²/M⁴. BLS note this does not help at |A| = O(r_k(n)) **[PROVEN; formula reconstructed from a garbled PDF extraction, so the exponent 4 is UNVERIFIED]** — [BLS](https://arxiv.org/abs/1605.03172).
- **Kelley–Meka** (arXiv 2302.05537): if A ⊆ [N] has density ≥ 2^{−d}, then the number of (x,y,z) ∈ A³ with x+y = 2z is at least 2^{−O(d^{12})}·N² **[PROVEN]** — [KM](https://arxiv.org/abs/2302.05537).
  - Bloom–Sisask's exposition: if |A| = αN, then A has at least exp(−O(L(α)^{11}))·N² 3-APs, where L(α) is a logarithmic function of the density **[PROVEN]** — [BS exposition arXiv 2302.07211](https://arxiv.org/abs/2302.07211).
  - Bloom–Sisask improvement: |A| ≤ exp(−c(log N)^{1/9})·N for 3-AP-free A **[PROVEN]** — [BS arXiv 2309.02353](https://arxiv.org/abs/2309.02353).
  - Raghavan (2026): exponent 1/6 with a 1/log log N factor **[PROVEN — preprint]** — [Raghavan](https://arxiv.org/abs/2603.27045).
- **Behrend-type upper bounds on counts.** For k ≥ 5, Ruzsa's construction (appendix to Bergelson–Host–Kra) gives sets of density δ with at most δ^{c_k·log(1/δ)}·N k-APs *for every common difference* **[PROVEN]** — [Sah–Sawhney–Zhao arXiv 2004.07722](https://arxiv.org/abs/2004.07722). For k = 3, sets of density α with at most α^{c·log(1/α)}·N² 3-APs in total exist **[CONSENSUS; standard Behrend blow-up, derived in Inferences]**.
- **Popular differences** **[PROVEN]** — [SSZ "Patterns without a popular difference"](https://arxiv.org/abs/2004.07722); [Fox–Pham–Zhao, JEMS 25 (2023) 3795–3831, DOI 10.4171/JEMS/1271](https://doi.org/10.4171/JEMS/1271) (arXiv 2004.13690); [Fox–Pham, popular progression differences in vector spaces](https://arxiv.org/abs/1708.08486):
  - Bergelson–Host–Kra conjectured that for k = 3, 4 some common difference carries at least about α^k·N k-APs.
  - Green (2005) proved k = 3 via an arithmetic regularity lemma: for each ε there is N_0(ε) such that, for N ≥ N_0 and density α, some d ≠ 0 has at least (α³ − ε)N 3-APs with difference d.
  - Green–Tao (2010) proved k = 4 with α⁴ − o(1), which is sharp.
  - The statement is false for k ≥ 5 (Ruzsa).
  - Fox–Pham–Zhao: N_0(ε) is a tower of 2s of height on the order of log(1/ε), and both the lower and upper bounds are new.
  - Fox–Pham, part II: for p ≥ 19 the tower height of n_p(α,β) is determined up to an absolute constant factor and an additive term depending only on p.
  - Sah–Sawhney–Zhao: among 4-point patterns, those with k_0 + k_3 = k_1 + k_2 achieve α⁴; for patterns with |P| ≥ 5, the popular-difference density is < α^{c·log(1/α)}.
- **Opposite supersaturation (Erdős #179, Fox–Pohoata).** F_k(N,ℓ) is the threshold count of k-APs that forces an ℓ-AP. It satisfies (c·r_ℓ(N)/N)^{2(k−1)}·N² < F_k(N,ℓ) < (r_ℓ(N)/N)^{O(1)}·N², and F_k(N,ℓ) = N^{2−o(1)}. Via Leng–Sah–Sawhney, F_k(N,ℓ) ≤ N²·exp(−(log log N)^{c_ℓ}) **[PROVEN]** — [Erdős #179](https://www.erdosproblems.com/179).
- **Opposite density version (BLS Thm 1.7).** For every δ > 0 and k ≥ 3 there is a set S of primes in [n] with |S| = n^{1−1/k−o(1)} that is (k+1)-AP-free, yet every subset of size ≥ δ|S| contains a k-AP. This is a density version of the Nešetřil–Rödl and Spencer answers to an Erdős question **[PROVEN]** — [BLS](https://arxiv.org/abs/1605.03172).
- **Colouring supersaturation (Erdős #1186).** δ_k is defined by: every 2-colouring of [n] has at least (δ_k + o(1))n² monochromatic k-APs.
  - 1675/32768 ≈ 0.0511 ≤ δ_3 ≤ 117/2192 ≈ 0.0533 (Parrilo–Robertson–Saracino, who conjecture the upper bound is correct). Graham offered $100 for δ_3 (1999).
  - Erdős said "perhaps one can get an asymptotic formula" for δ_k; the site comments that "this seems unlikely".
  - Finite-field analogue: δ̃_3 = 1/8 exactly. For δ̃_4, Wolf proved 1/32 ≤ δ̃_4 ≤ (1 − 1/259200)/16, improved by Lu–Peng to 7/192 ≤ δ̃_4 ≤ 17/300 **[PROVEN per site]** — [Erdős #1186](https://www.erdosproblems.com/1186).

### Inferences
- **Supersaturation is polynomially equivalent to r_3 (derived here from standard arguments) [HEURISTIC/derived].** Let M(α) := min{M : r_3(M) < αM/2}.
  - (a) *Varnavides averaging.* A random M-term AP inside [N] (there are about N²/(2M) of them) meets A in ≥ αM/2 points with probability ≥ α/2, and then contains a 3-AP of A. A fixed 3-AP lies in at most M² such APs. So s_3(α) ≥ α/(4·M(α)³).
  - (b) *Blow-up.* Take B ⊆ [1, M] maximum 3-AP-free and A = {x ≤ N : x mod 2M ∈ B}. The residues of a 3-AP in A satisfy b_1 + b_3 ≡ 2b_2 (mod 2M) with |b_1 + b_3 − 2b_2| < 2M, so b_1 = b_2 = b_3 and the difference is divisible by 2M. So A has density r_3(M)/(2M) and only about r_3(M)·N²/(8M²) 3-APs. Hence s_3(r_3(M)/(2M)) ≲ (r_3(M)/M)/(8M).
  - Together, log(1/s_3(α)) lies between about log M(2α) and 3·log M(α/2), up to O(log 1/α) terms. An asymptotic formula for r_3 would determine log(1/s_3) only *up to a constant factor (≤ 3)*. Conversely, an asymptotic formula for s_3 would give r_3 only up to polynomial factors in M. Neither problem solves the other.
- **Popular differences [INFERENCE].** They show that the best difference always sees at least the "random" count (an anti-Behrend phenomenon for k = 3, 4), but the Fox–Pham–Zhao tower lower bound means structural regularity arguments cannot yield quantitative control. This is a *negative* signal for structure-based routes to #142.
- **A sister quantity with real progress [INFERENCE].** Erdős's own hope for an "asymptotic formula" for the colouring constant δ_k parallels #142. There the first two digits of δ_3 are pinned (0.051–0.053), and in F_p the exact value 1/8 is known. Colouring and finite-field "softenings" make asymptotic constants accessible; the extremal problem for [N] does not.

### Gaps
- The counting-form version of the Bloom–Sisask and Raghavan exponent improvements (the best proven exponent of log(1/α) in the lower bound for s_3(α)) was not checked.
- No conjecture was found for the true asymptotics of s_3(α) as α → 0.
- Popular differences near the extremal density α ≈ r_3(N)/N (α depending on N) — nothing found.
- δ_3 exactly (Graham's $100) is open. The Parrilo–Robertson–Saracino upper bound 117/2192 is conjectured to be correct.
- Minimum number of k-APs in sets of size exactly r_k(N)+1 — nothing found.

---

## Q4. Sparse random analogues: Kohayakawa–Łuczak–Rödl 1996, Conlon–Gowers 2016, Schacht 2016 (threshold N^{−1/(k−1)})

### Takeaway
The threshold for "every δ-dense subset of [n]_p contains a k-AP" is p ≍ n^{−1/(k−1)}: Kohayakawa–Łuczak–Rödl for k = 3 (threshold n^{−1/2}); Conlon–Gowers and Schacht (Annals 2016) for all k; later reproved and strengthened by containers. The finer sparse analogue of r_k — the largest k-AP-free subset of [n]_p — is controlled only by transferring deterministic bounds (BLS: ≤ C·p·n/h(n) for h ≤ polylog). Whether it equals (1+o(1))·p·r_k(n) above the threshold is open. The random setting inherits the deterministic gap and cannot by itself resolve it.

### Cited Findings
- **Kohayakawa–Łuczak–Rödl** supplied the matching upper bound for k = 3, so the threshold is n^{−1/2}. The general lower bound for Szemerédi-type properties is n^{−1/(k−1)} **[PROVEN]**, as described by Schacht — [Schacht arXiv 1603.00894](https://arxiv.org/abs/1603.00894). The KŁR paper is in Acta Arith. 75 (1996); title and page numbers were not directly verified.
- **Conlon–Gowers,** "Combinatorial theorems in sparse random sets", Ann. of Math. 184(2) (2016) 367–454, DOI 10.4007/annals.2016.184.2.2. Szemerédi's theorem is among the results transferred to sparse random sets **[PROVEN]** — [Annals p02](https://annals.math.princeton.edu/2016/184-2/p02).
- **Schacht,** "Extremal results for random discrete structures", Ann. of Math. 184(2) (2016) **[PROVEN]** — [Annals p01](https://annals.math.princeton.edu/2016/184-2/p01).
- **Statement and refinement (per BLS)** **[PROVEN]** — [BLS](https://arxiv.org/abs/1605.03172):
  - For any δ > 0 and k ≥ 3 there is C such that [n]_p is almost surely (δ,k)-Szemerédi for p ≥ C·n^{−1/(k−1)}. This follows from Conlon–Gowers, Schacht, and also from the BMS/Saxton–Thomason counting.
  - BLS Cor 1.5: if r_k(n) ≤ n/h(n) with h ≤ (log n)^c, then for p_n ≥ n^{−1/(k−1)+ε}, with high probability [n]_p is (C/h(n), k)-Szemerédi. For example, it is (C(log log n)^4/log n, 3)-Szemerédi for p ≥ n^{−1/2+o(1)}, transferring Bloom's 2016 bound. BLS remark that the bound on p is optimal up to the additive error in the exponent.
- **Short proofs:** Nenadov (arXiv 2109.02964) gives a short proof of the sparse counting statement and of Szemerédi in random subsets, a companion to "A new proof of the KŁR conjecture" (arXiv 2108.05687) **[PROVEN]** — [Nenadov](https://arxiv.org/abs/2109.02964).
- **Primes as a sparse pseudo-random host:** BLS Thm 1.8 shows the number of k-AP-free subsets of the primes up to n is 2^{o(|P_n|)} **[PROVEN]** — [BLS](https://arxiv.org/abs/1605.03172). Green–Tao (arbitrarily long APs of primes) is #219 — [Erdős #219](https://www.erdosproblems.com/219).

### Inferences
- **Two trivial bounds sandwich the sparse problem [CONSENSUS/PROVEN-elementary].**
  - Below the threshold (p ≪ n^{−1/(k−1)}), the expected number of k-APs in [n]_p is of order p^k·n² ≪ pn. Deleting one element per AP leaves a k-AP-free subset of size (1−o(1))pn.
  - Above the threshold, intersecting a maximum set with [n]_p gives r_k([n]_p) ≥ (1−o(1))·p·r_k(n) by Chernoff.
  - So r_k([n]_p)/(p·r_k(n)) lies between 1 − o(1) and (C·n/h(n))/r_k(n). The upper side is only as good as the deterministic upper bound: the random problem carries the same gap, scaled by p.
- **Transfer of current bounds [UNVERIFIED].** MOR's Thm 1.4 removes the h ≤ polylog restriction, so it should transfer Kelley–Meka/Raghavan-strength bounds to [n]_p. I did not find this stated.
- **A random asymptotic formula [SPECULATION].** r_k([n]_p) ~ p·r_k(n) would need a (1+o(1))-precise transference. Containers presently give such precision for counting only along subsequences (MOR).
- **Two regimes [HEURISTIC].** Near the threshold, the "random greedy/deletion" regime, of size about n^{1−1/(k−1)}, competes with the "intersect an extremal set" regime, of size p·r_k(n). The crossover p·r_k(n) ≈ n^{1−1/(k−1)} is a natural place for non-trivial behaviour; I found no analysis of it.

### Gaps
- Is r_k([n]_p) = (1+o(1))·p·r_k(n) for p ≥ n^{−1/(k−1)+ε}? Not found.
- The behaviour in the window p ∈ [C·n^{−1/(k−1)}, n^{−1/(k−1)+o(1)}], and at the crossover above.
- Sharp-threshold results for van der Waerden/Szemerédi properties in random sets (e.g. Friedgut–Hàn–Person–Schacht): not verified in this session.
- Quantitative Roth in the primes after Kelley–Meka (pre-2023 milestones: Green 2005; Helfgott–de Roton; Naslund): a targeted search returned nothing prime-specific.

---

## Q5. Distorted variants: restricted differences, APs in primes or squares, r_k on Z/NZ, infinite sets (upper density; Erdős–Turán #3), AP-free colourings, almost-APs, lattices [N]^d, finite-range density. Which have known asymptotics?

### Takeaway
Every distortion examined falls into one of two classes.
- **(i) Equivalent to r_3 up to constants or polynomial factors,** so its asymptotic formula is exactly as hard as #142: finite-range density, Z_N, supersaturation, F_k(N,ℓ), arbitrary ground sets G_k(N), sparse random.
- **(ii) A genuinely different problem whose asymptotics are also unknown,** sometimes with an even worse gap. For square differences the exponent is unknown, between 0.733 and 1. Random differences, primes, reciprocal sums f(k) and Stanley sequences are also in this class.

Exact asymptotic constants appear only in "softened" settings: δ̃_3 = 1/8 in F_p; the popular-difference constants α³ and α⁴; maximum Sidon size ~ √n; sum-free counts Θ(2^{n/2}).

### Cited Findings
**Restricted differences**
- **Squares (Furstenberg–Sárközy).** Green–Sawhney (arXiv 2411.17448, v1 26 Nov 2024; v2 10 Jan 2025): if A ⊆ [N] has no two elements differing by a square, then |A| ≪ N·e^{−c√log N} (v2). The v1 abstract stated the weaker |A| ≪ N·e^{−(log N)^c} for any c < 1/4. Ruzsa's lower bound is N^{1/2+κ} with κ = log 7/(2 log 65) ≈ 0.2331, i.e. about N^{0.733} **[PROVEN]** — [Green–Sawhney](https://arxiv.org/abs/2411.17448).
- **Intersective polynomials** (Adajar, Agrawal, Choudhuri, Chuah, Fan, Hegde, Lott, Nandakumar, Ponagandla; arXiv 2605.16216, v1 15 May 2026, v2 28 Aug 2026): D(h(N),X) ≤ X·exp(−c_0(log X)^μ) for every 0 < μ < 1/2 **[PROVEN — preprint]** — [Adajar et al.](https://arxiv.org/abs/2605.16216).
- **Random differences** (Frantzikinakis–Lesigne–Wierdl, J. Anal. Math. 130 (2016) 91–133) — [FLW](https://digitalcommons.memphis.edu/facpubs/5560). Summaries of later work give the following **[PROVEN per secondary summaries; exact statements UNVERIFIED]** — [On Szemerédi's theorem with differences from a random set, arXiv 1905.05045](https://arxiv.org/abs/1905.05045); [Zheng, arXiv 2508.01187](https://arxiv.org/abs/2508.01187):
  - The k = 3 threshold is at most N^{1/2+o(1)} (FLW; independently Christ).
  - Briët–Gopi: P(d ∈ S) = ω(log N/N^{1/⌈k/2⌉}) suffices.
  - Briët–Castro-Silva: m*_t(N) ≲ N^{1−2/(t+1)+o(1)}.
  - Lower bounds come via locally decodable codes (Briët–Dvir–Gopi).
  - Zheng (2025) improves finite-field lower bounds; the finite-field threshold is reported to differ from the integer one.
- **Differences in B − B (Erdős #1185):** the statement is false already at k = 3, since Furstenberg gave an infinite B with B − B not 2-intersective **[PROVEN per site]** — [#1185](https://www.erdosproblems.com/1185).
- **Restricted 3-APs in F_p^n with difference in {0,1,2}^n:** studied by Bhangale–Khot–Minzer (arXiv 2308.06600), with a 2026 slice-rank note (arXiv 2605.13628) **[UNVERIFIED details]** — [BKM](https://arxiv.org/abs/2308.06600).

**Primes, squares, infinite sets**
- **Primes** (Erdős problems) **[status per site]** — [AP tag page](https://www.erdosproblems.com/tags/arithmetic%20progressions):
  - #141: k consecutive primes in AP? Open; verified for k ≤ 10; whether there are infinitely many is open even for k = 3.
  - #200: is the longest prime AP in [N] of length o(log N)? Open; (1+o(1))·log N follows from the prime number theorem.
  - #219: arbitrarily long prime APs — yes (Green–Tao).
  - #1187: monochromatic prime APs in finite colourings — yes (Green–Tao). Monochromatic APs with prime common difference — trivially no.
- **Infinite sets** — [#3](https://www.erdosproblems.com/3); [Moser 1953](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/8EEC5A032BCEA2A71CED8677D6574DBD/S0008414X00043911a.pdf/on-non-averaging-sets-of-integers.pdf); [Heath-Brown](https://www.cs.umd.edu/users/gasarch/TOPICS/vdw/heathbrown.pdf):
  - #3 (Erdős–Turán, $5000): does ∑1/n = ∞ force arbitrarily long APs? The k = 3 case was proved by Bloom–Sisask. The site lists a formalised proof of "the original conjecture of Erdős" and a companion PDF *claiming* |A| ≤ exp(−(log N)^{c_k})·N for all k ≥ 3 **[UNVERIFIED claim; scope 04/10]**.
  - Moser, "On non-averaging sets of integers" (Canad. J. Math. 1953), constructs an *infinite* 3-AP-free sequence whose counting function is ≥ N·exp(−C√log N) for all N, as cited by Heath-Brown. The OCR reads n^{1−c/√(log n)}, which is the same form **[PROVEN; exact constant UNVERIFIED]**.
- **Reciprocal sums (Erdős #169).** f(k) := sup ∑_{n∈A} 1/n over k-AP-free A **[PROVEN per site]** — [#169](https://www.erdosproblems.com/169):
  - f(3) ≥ 3.00849 (Wróblewski); f(4) ≥ 4.43975 (Walker).
  - Walker: Kempner sets (base-b digit-restricted sets) suffice to approach f(k).
  - Berlekamp: f(k) ≥ (log 2/2)·k. Gerver: f(k) ≥ (1−o(1))·k·log k.
  - Trivially f(k)/log W(k) ≥ 1/2; improving 1/2 is open.
  - Gerver: #3 is equivalent to f(k) < ∞ for all k.
- **Stanley sequences (Erdős #271)** — [#271](https://www.erdosproblems.com/271); [Moy arXiv 1101.0022](https://arxiv.org/abs/1101.0022); [On the growth of Stanley sequences, arXiv 1408.4710](https://arxiv.org/abs/1408.4710); [Rolnick, Novel structures, arXiv 1502.06013](https://arxiv.org/abs/1502.06013); [Character values, arXiv 1706.05444](https://arxiv.org/abs/1706.05444):
  - A(1), the greedy sequence started at 0, 1, is the set of integers with no digit 2 in base 3.
  - Odlyzko–Stanley conjecture a dichotomy: a_k ≍ k^{log_2 3} or a_k ≍ k²/log k. **No sequence is proven to have the second growth**; Lindhurst's data suggest A(4) (OEIS A005487) does.
  - Moy: a_k ≤ (1/2+ε)k². van Doorn–Sothanaphan (site comments): a_k ≤ (k−1)(k+2)/2 + n **[PROVEN per site]**.
  - Rolnick–Venkataramana and others: Type-1 structure results; every λ ∉ {1,3,5,9,11,15} is attainable as the character of an independent Stanley sequence **[PROVEN per search summaries; wording UNVERIFIED]**.

**Colourings and permutations**
- **Colourings** **[PROVEN per site]** — [#160](https://www.erdosproblems.com/160); [#1186](https://www.erdosproblems.com/1186):
  - #1186: δ_3 bounds (see Q3).
  - #160: h(N) is the least number of colours for [N] such that every 4-AP has ≥ 3 colours. h(N) ≪ N^{log 3/log 22 + o(1)} (Hunter; log 3/log 22 ≈ 0.355). h(N) ≫ exp(c(log N)^{1/9}) via r_3 bounds.
  - Related entries: #187 (Cohen; Beck: f(d) ≤ (1+o(1))log_2 d), #190 (canonical van der Waerden H(k)), #645 (monochromatic x, x+d, x+2d with d > x — yes, by Alweiss's argument), #984 (Spencer's question, answered yes by Hunter) — [AP tag page](https://www.erdosproblems.com/tags/arithmetic%20progressions).
- **Permutations / words** **[per site]** — [#195](https://www.erdosproblems.com/195); [#196](https://www.erdosproblems.com/196); [#192](https://www.erdosproblems.com/192):
  - #194: some ordering of ℝ has no monotone 3-AP (Ardal–Brown–Jungić).
  - #195: for permutations of ℤ, k ≤ 5 (Geneson), then k ≤ 4 (Adenwalla).
  - #196: every permutation of ℕ has a monotone 3-AP, and 5-APs can be avoided (Davis–Entringer–Graham–Simmons); 4-APs are open.
  - #192: unit-step walks in ℝ^d must contain a 3-AP iff d ≤ 3 (abelian squares).

**Other ground structures**
- **Lattices / multidimensional:** MOR Thms 1.8 and 1.9 (counting X-free subsets of [n]^d, see Q2); corners belong to scope 06 **[PROVEN]** — [MOR](https://arxiv.org/abs/2607.17746).
- **Linear equations:** Ruzsa, "Solving a linear equation in a set of integers I", Acta Arith. 65 (1993) 259–282. Shapira, "Behrend-type constructions for sets of linear equations", Acta Arith. 122 (2006) 17–33: Behrend-type lower bounds hold for almost all translation-invariant systems, which MOR use to get counting results for "almost all" systems. MOR Question 7.2 asks the single-equation case **[PROVEN]** — [MOR](https://arxiv.org/abs/2607.17746).
- **Complete / saturated 3-AP-free sets (opposite extremal problem)** **[PROVEN as reported; the extraction was partly garbled]** — [Problem sessions arXiv 1406.3558](https://arxiv.org/abs/1406.3558); [Csajbók–Nagy arXiv 2606.30186](https://arxiv.org/abs/2606.30186); [arXiv 2401.06283](https://arxiv.org/abs/2401.06283):
  - Larsson's problem (Problem Session IV, 30 May 2009, item 2009.4.1) asks how small a maximal 3-AP-free subset of [n] can be; μ(n) is that minimum.
  - Upper bounds: the base-3 "no 2s" set gives μ(3^t) ≤ 2^t; the base-4 set with digits in {0,1} gives μ(4^t) ≤ 2^t = √(4^t).
  - Lower bound: each pair blocks at most 3 numbers, giving |A| ≥ c√n; "attention to detail" gives √(2n/3). A further refinement under a uniform-distribution assumption appears garbled as √(420n/401). Larsson conjectures μ(4^t) = 2^t.
  - Csajbók–Nagy (29 Jun 2026): for every cyclic group Z_m there are complete 3-AP-free sets of size < 2√m (for m ≥ 81 even "complete (2,−1)-avoiding"; m < 81 by finite check). In F_p^n the minimum is ≤ C_{p,ε}·n^{1+ε}·p^{n/2}.

**Own computations (no external URL; method stated)**
- **r_3(Z_N), odd N** **[PROVEN-comp, this note; brute force confirms N ≤ 23]**. A ⊆ Z_N is 3-AP-free if there is no x+z ≡ 2y with x ≠ z; by translation WLOG 0 ∈ A; exact search by branch-and-bound.
```
N        3 5 7 9 11 13 15 17 19 21 23 25 27 29 31 33 35 37 39 41 43 45 47 49 51 53 55 57 59 61
r3(Z_N)  2 2 3 4  4  4  4  5  6  6  6  7  8  8  8  8  9 10 10  9  9 10 10 10 11 11 11 12 12 13
r3([N])  2 4 4 5  6  7  8  8  8  9  9 10 11 11 12 13 13 14 14 16 16 16 16 16 17 17 18 18 19 19
```
  - r_3(Z_N) is **not monotone**: Z_37 and Z_39 have 10, but Z_41 and Z_43 have 9.
  - Z_41 has only 9 although [41] has the unique 16-element Szekeres set.
  - The trivial sandwich r_3(⌈N/2⌉) ≤ r_3(Z_N) ≤ r_3(N) holds throughout. The lower bound holds because elements of [0, N/2) have no wrap-around; the upper bound because an integer 3-AP inside {0..N−1} is also one mod N.

### Inferences
- **Finite-range density: equivalent to r_3 up to a constant factor (derived here) [PROVEN-elementary].** Let f(D) be the supremum of upper densities of A ⊆ Z containing no 3-AP x, x+d, x+2d with 1 ≤ d ≤ D.
  - *Upper bound.* Every window of 2D+1 consecutive integers meets A in a set with no 3-AP at all, because any 3-AP inside such a window has d ≤ D. So f(D) ≤ r_3(2D+1)/(2D+1).
  - *Lower bound.* Let A = ⋃_j (S + j(L+D)) with S ⊆ [L] maximum 3-AP-free. Consecutive blocks are separated by D+1 > D missing integers, so a 3-AP with d ≤ D cannot leave its block. So f(D) ≥ r_3(L)/(L+D) for every L.
  - Hence **r_3(2D+1)/(3D+1) ≤ f(D) ≤ r_3(2D+1)/(2D+1)**, so f(D) = Θ(r_3(D)/D).
  - **f(D) ~ r_3(2D+1)/(2D+1) holds if r_3(N)/N is slowly varying** (take L = c(D)·D with c → ∞ slowly). The slow variation of r_3(N)/N is itself unproven (Q6). The variant's "asymptotic formula" is therefore #142 plus a regularity statement. I found no literature on this variant.
- **Z_N [HEURISTIC].** r_3(Z_N) is a different, non-monotone function. Whether lim r_3(Z_N)/r_3(N) exists is unknown to me. For 5 ≤ N ≤ 61 the data give ratios between 0.5 and 0.8 (e.g. 9/16 ≈ 0.56 at N = 41 and 13/19 ≈ 0.68 at N = 61), and the trivial sandwich allows anything in [r_3(⌈N/2⌉)/r_3(N), 1].
- **The Behrend shape appears on opposite sides [INFERENCE].** N·e^{−c√log N} is the best *lower* bound for 3-APs (Behrend) and the best *upper* bound for square differences (Green–Sawhney). For squares, the lower bound is polynomial (N^{0.733}), so even the *exponent* of the truth is unknown. Square differences sit "beyond" #142 in difficulty-of-shape.
- **van der Waerden versus density [PROVEN-elementary + CONSENSUS].** If r_k(N) < N/2, every 2-colouring of [N] has a monochromatic k-AP. From A003002, the least N with r_3(N) < N/2 is N = 17 (r_3(17) = 8), whereas W(3;2) = 9 [CONSENSUS value, not re-verified]. Colouring problems exploit structure that densities ignore; Ramsey and extremal shadows diverge.
- **Squares [CONSENSUS, not re-verified].** Fermat's theorem (no four squares in AP) makes "r_4 inside the squares" trivial. The interesting square question is the opposite one: how many squares an N-term AP can contain (Rudin-type, not followed).
- **Which variants have asymptotics?** (Sources as above.)
  - Exact or sharp: δ̃_3 = 1/8 in F_p; popular-difference constants α³, α⁴ (sharp, with tower-type N_0); sum-free counts and Sidon maximum size (classical, cited via MOR).
  - Threshold known up to constants: random Szemerédi, p ≍ n^{−1/(k−1)}.
  - Limit exists, value unknown: cap-set capacity (Q6).
  - No asymptotics known: all r_3-like functions (Z_N, finite range, G_k, s_3, F_k(N,ℓ)), square differences (exponent unknown), f(3), Stanley growth, μ(n) in [n] (known only up to constants along n = 4^t).

### Gaps
- Literature on the finite-range variant (bounded common difference): none found. Only my elementary sandwich exists here.
- r_3(Z_N) for even N (several "non-trivial" conventions); the existence of lim r_3(Z_N)/r_3(N); an OEIS entry for r_3(Z_N) (an OEIS text search found none; I did not search by terms).
- Is μ(n) = Θ(√n) for *all* n in [n]? (Shown only along n = 4^t, as reported.) Does Csajbók–Nagy's Z_m construction transfer to intervals?
- Infinite version: the largest possible liminf A(N)/r_3(N) over infinite 3-AP-free A. Not found; Moser gives only the Behrend order.
- An upper bound for f(3): finiteness follows from Gerver's equivalence and Bloom–Sisask, but no explicit numerical upper bound was found.
- Quantitative Roth/Szemerédi for subsets of primes in the Kelley–Meka era: not found.
- "Almost-APs" (approximate APs with tolerance): not researched (lead not followed).
- Shifted-square common differences (arXiv 2309.08359): seen only as a title.
- The exact Bhangale–Khot–Minzer statements: not read.

---

## Q6. Recursive and self-similar structure: Szekeres/base-3 sets, Behrend digit structure, recursive inequalities and product constructions for r_k (e.g. relations for r(mn)); which recursions are provable?

### Takeaway
The following recursions are provable:
- subadditivity r_k(m+n) ≤ r_k(m) + r_k(n);
- the covering bound r_k(mn) ≤ n·r_k(m);
- the digit/product construction r_k((2m−1)n) ≥ r_k(m)·r_k(n), hence r_3(3n) ≥ 2r_3(n);
- unions A ∪ (A+t) with large gaps.

They pin down nothing finer than N^{1−o(1)}: every function N·exp(−c(log N)^β) with β ∈ (0,1] satisfies them. The multiplicative *upper* recursion r_3(mn) ≤ r_3(m)·r_3(n) is false, since it would contradict Behrend. At small N, base-3 self-similarity is tight surprisingly often (r_3(3m) = 2r_3(m) for 24 of the m ≤ 70). The local growth exponent is about 0.5–0.85, so all exact data are Cantor-regime. In F_3^n, supermultiplicativity yields a capacity (a limit); over the integers it yields no limit — the action is in the o(1).

### Cited Findings
- **Base-3 (Szekeres/Erdős–Turán) sets:** r(3,(3^t+1)/2) ≥ 2^t; the greedy Stanley sequence A(1) is the integers with no digit 2 in base 3 **[PROVEN]** — [Dybizbański](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v19i2p15); [#271](https://www.erdosproblems.com/271).
- **Behrend** (Proc. Nat. Acad. Sci. 32 (1946) 331–332), with Elkin's log^{1/4} improvement (see also Green–Wolf): r_3(n) ≫ n·(log n)^{1/4}/2^{2√2·√(log_2 n)}, as quoted by BLS **[PROVEN]** — [BLS](https://arxiv.org/abs/1605.03172).
- **Rankin** (Proc. Roy. Soc. Edinburgh Sect. A 65 (1960/61) 332–344), with the best constants from O'Bryant (Electron. J. Combin. 18(1) (2011) Paper 59): r_k(n) ≥ n·exp(−C_k(log n)^{1/⌈log_2 k⌉}). The exponent is 1/2 for k = 3, 4 and 1/3 for k = 5..8 **[PROVEN; the ceiling is my reading of MOR's garbled "1/(log_2 k)", consistent with their statement that Rankin gives γ < 1/2 exactly for k ≥ 5]** — [MOR](https://arxiv.org/abs/2607.17746).
- **Supermultiplicativity of r_A** (MOR Lemma 5.1) is used for the all-n bound and gives much weaker control than the Lemma 4.2 smoothness **[PROVEN]** — [MOR](https://arxiv.org/abs/2607.17746).
- **Splitting** sz(n_1+n_2) ≤ sz(n_1) + sz(n_2) is used for elementary upper bounds; the "thirds method" (a recursive 1/3-split heuristic) found optimal sets for all m ≤ 186 **[PROVEN-comp]** — [GGK 2025](https://arxiv.org/abs/2501.01634).
- **Cap set capacity:** lim r_3(F_3^n)^{1/n} exists, by supermultiplicativity. A tracking table gives the bounds 2.2180 (Tyrrell) ≤ · ≤ 2.756 (Ellenberg–Gijswijt) **[PROVEN]** — [Tao's optimization-constants table](https://teorth.github.io/optimizationproblems/constants/4a.html). Over F_p^n, EHPS give (cp)^n with c > 1/2 — [EHPS](https://arxiv.org/abs/2406.12290).
- **Own data from A003002** **[PROVEN-comp]** — [A003002 b-file](https://oeis.org/A003002/b003002.txt):
  - r_3(3m) ≥ 2r_3(m) holds for all m ≤ 70, with **equality** for m ∈ {1, 2, 4, 5, 6, 13, 14, 15, 16, 26, 27, 30, 32, 33, 36, 40, 41, 42, 43, 44, 45, 54, 63, 64}.
  - r_3(3m−1) = 2r_3(m) for m ∈ {1–6, 13–17, 26, 27, 30, 32, 33, 36, 37, 40–45, 54, 63, 64}.
  - r_3(2m)/r_3(m) takes the values 1.80 (m=10), 1.667 (20), 1.583 (30), 1.438 (41), 1.688 (50), 1.684 (61), 1.65 (70), 1.636 (80), 1.667 (90), 1.519 (100), 1.536 (105).
  - Densities r_3(N)/N: 0.32 (N=50), 0.27 (100), 0.2333 (150), 0.205 (200), 0.2038 (211).

### Inferences
- **Digit/product construction (classical; sketch written here) [PROVEN].** Let A ⊆ [m] be k-AP-free and write integers in base b = 2m−1 with all digits in A − 1. Consecutive terms of a k-AP satisfy x_j + x_{j+2} = 2x_{j+1}. Since 2(m−1) < b, there are no carries, so the relation holds digit by digit. Each digit sequence is then an AP of length k inside A − 1. Some digit sequence is non-constant because d ≠ 0, which contradicts A being k-AP-free.
  - This gives r_k((2m−1)^t) ≥ r_k(m)^t.
  - With an unrestricted top digit, r_k((2m−1)n) ≥ r_k(m)·r_k(n); m = 2 gives r_k(3n) ≥ 2r_k(n).
  - Unions also work (derived here). For A ⊆ [N] and B ⊆ [M], both 3-AP-free, the set A ∪ (B + t) is 3-AP-free when t ≥ max(2N−1, N+M−1):
    - an AP with two terms in A would need a third term ≤ 2N−1;
    - an AP with two terms in B + t would need a term 2b_1 − b_2 + t ≤ N, impossible once t ≥ N+M−1.

    Hence r_3(3m−1) ≥ 2r_3(m) (take t = 2m−1), slightly stronger than the digit bound r_3(3m) ≥ 2r_3(m), and in general r_3(N+M+t) ≥ r_3(N) + r_3(M). The unique maximiser at N = 30 (Q1) shows that even tighter gaps (t = 19 < 2·11 − 1) can work for special A.
- **Upper recursions [PROVEN-elementary].** r_k(m+n) ≤ r_k(m) + r_k(n), and r_k(mn) ≤ n·r_k(m) (split [mn] into n intervals of length m). By Fekete, lim r_k(N)/N = inf r_k(N)/N, which is 0 by Szemerédi.
- **The multiplicative upper bound r_3(mn) ≤ r_3(m)·r_3(n) is false [PROVEN-elementary].** It would give r_3(9^t) ≤ 5^t = N^{log_9 5} ≈ N^{0.732}, contradicting Behrend. It is nonetheless consistent with every value up to 211, e.g. r_3(81) = 22 ≤ 25 and r_3(196) = 41 ≤ 64. It is an "uncanny" inequality: true on all data and provably false eventually.
- **β-blindness [HEURISTIC/derived].** Put f(N) = N·exp(−c(log N)^β) with 0 < β ≤ 1. Concavity gives (log m + log n)^β ≤ (log m)^β + (log n)^β, so f((2m−1)n) ≳ f(m)·f(n) up to the factor about 2 coming from 2m−1 ≈ 2m. Subadditivity holds for decreasing density. So every provable recursion is satisfied for every β ∈ (0,1], and recursions alone cannot single out √(log N) (Behrend) versus (log N)^{1/6} (Raghavan's upper bound) versus anything in between.
- **No exact doubling plateaus at 3-smooth scales (derived here; check) [SPECULATION-level until checked].** Suppose r_3(2M) = r_3(M) = r with 3 | M.
  - Taking m = 2M/3 in r_3(3m) ≥ 2r_3(m) gives r_3(2M/3) ≤ r/2.
  - Subadditivity gives r ≤ r_3(2M/3) + r_3(M/3), so r_3(M/3) ≥ r/2.
  - Monotonicity then forces r_3(M/3) = r_3(2M/3) = r/2. The plateau reproduces at M/3, and r must be even.
  - Iterating with M = 3^j·a gives r_3(M) = 2^j·r_3(a) ≤ 2^j·a = a·(M/a)^{log_3 2}. This is impossible for large M with bounded a, by Behrend.

  So exact doubling plateaus cannot occur at large M with a large power of 3, and a doubling plateau with r_3(M) odd is impossible whenever 3 | M. The general statement r_3(2N)/r_3(N) → 2 (slow variation of r_3(N)/N) is *not* proven by this, and I found no proof of it anywhere.
- **Two regimes [HEURISTIC].** All exact data sit in a "self-similar regime": local exponent log_2(r_3(2m)/r_3(m)) ≈ 0.52–0.85, frequent equality in r_3(3m) ≥ 2r_3(m), and long plateaus right after Szekeres points. The asymptotic regime is "Behrend/EHPS", with exponent → 1. The crossover scale where Cantor-type extremal sets stop being optimal is unknown. It is at least beyond N = 122 (T_5 is the unique maximiser) and may be far beyond 365.
- **Contrast with F_3^n [PROVEN/CONSENSUS].** In F_3^n, supermultiplicativity gives an exact exponential "capacity". Over the integers r_3(N) = N^{1−o(1)}, so the same recursions collapse to a trivial limit. An asymptotic formula for #142 is an *o(1)-level* statement, invisible to all recursion-based (tensor-power) methods.

### Gaps
- Is r_3(2N)/r_3(N) → 2, i.e. is r_3(N)/N slowly varying? Not found proven, and it would be implied by any reasonable asymptotic formula. Is any all-n smoothness statement of MOR Lemma 4.2 type known for k = 3?
- At what scale do non-Cantor sets beat T_k? Equivalently, the least k with r_3((3^k+1)/2) > 2^k: unknown.
- Is there a provable recursion strong enough to determine β (for example an "approximate functional equation" for r_3)? Nothing found.
- The plateau-propagation argument above was derived here and is unrefereed. The general (non-3-smooth) case is unresolved.
- Recursive structure of the EHPS construction (does it have a digit/tensor form like Behrend's?): not read.

---

## Gaps, holes and blindspots

1. **Cameron–Erdős for k = 3, 4** (2^{(1+o(1))r_k}) is open even along subsequences. The MOR method needs a lower-bound exponent γ < 1/2, and Behrend gives exactly 1/2. Their random-sampling supersaturation fails even under an assumed r_3(n) = n·exp(−√log n).
2. **Cameron–Erdős "for all n"** is open for every k. It needs all-n smoothness of r_k across scales n ↔ n·e^{−√log n}.
3. **Smoothness/regular variation of r_k:** whether r_3(2N)/r_3(N) → 2 is not known (not found), although every asymptotic formula would imply it. This is a concrete, possibly more tractable sub-problem of #142.
4. **No stability or inverse theorem** for near-maximum 3-AP-free subsets of [N]. Nothing is known about what (1−ε)-extremal sets look like.
5. **No asymptotic uniqueness or symmetry results.** Whether the number of maximisers is 1 infinitely often is unknown.
6. **The first failure of Szekeres** (least k with r_3((3^k+1)/2) > 2^k) is unknown; the exact range ends at 211, while k = 6 needs N = 365.
7. **Structure of the non-Szekeres unique maximisers** (N = 74, 84, 104, 114) was not examined; the OEIS listing was not parsed.
8. The **"echo" pattern** of maximiser counts after Szekeres points (1, 4, 14, 41, 99 shared) is unexplained and conjectural.
9. **The exact asymptotics of the supersaturation function** s_3(α) are unknown. Only polynomial equivalence with r_3 is available (derived here).
10. **The best proven counting-form exponent** in Kelley–Meka-type lower bounds after Bloom–Sisask and Raghavan was not verified.
11. **Supersaturation just above r_k(n)** (sets of size r_k(n)+t) has no results beyond BLS/MOR at scale C·r_k(n).
12. **The sparse random r_k([n]_p) ~ p·r_k(n)?** is open. The threshold window and the crossover p·r_k(n) ≈ n^{1−1/(k−1)} are unanalysed.
13. **Transfer of Kelley–Meka/Raghavan bounds to random sets** via MOR Thm 1.4: plausible, not stated anywhere found.
14. **Counting in Z_N and F_3^n** (number of caps): nothing found.
15. **Explicit or k-independent constants in 2^{O(r_k(n))}:** open (MOR).
16. **Finite-range variant:** no literature was found. My sandwich shows that an asymptotic formula for it is equivalent to #142 plus slow variation.
17. **r_3(Z_N):** non-monotone; lim r_3(Z_N)/r_3(N) unknown; even-N conventions unsettled. I did not search OEIS by terms.
18. **μ(n), the smallest maximal 3-AP-free subset of [n]:** Θ(√n) is known only along n = 4^t (as reported). A general-n upper bound is open; transfer of Csajbók–Nagy's Z_m construction to [n] is unknown.
19. **Infinite analogue:** the optimal liminf A(N)/r_3(N) over infinite 3-AP-free sets is unknown.
20. **f(3):** no explicit upper bound found; the supremum is unknown (≥ 3.00849).
21. **Stanley sequences:** no sequence is proven to have the "expected" k²/log k growth.
22. **Square differences:** even the exponent of the truth is unknown (between 0.733 and 1).
23. **Quantitative Roth in the primes after Kelley–Meka:** not found.
24. **Popular differences at density ≈ r_3(N)/N** (density tending to 0 with N): not found.
25. **δ_3 exact value** (Graham's $100) is open. Erdős hoped for "an asymptotic formula" for δ_k.
26. **The plateau-propagation lemma derived here** is unrefereed, and the general case is open.
27. **Asymptotic structure of EHPS-type constructions** versus Behrend: not examined (scope 03).
28. **Exact BLS Thm 1.6 polylog exponent placement** and the Croot–Sisask formula exponent: from garbled PDF extraction, not confirmed.
29. **Rankin's exponent form** 1/⌈log_2 k⌉: inferred (ceiling) from MOR text plus the k ≥ 5 remark, not read in Rankin or O'Bryant directly.
30. **Ergezer's r_3(212) = 43:** two subproblems remain unresolved, so it is not a theorem yet.
31. **MOR (Jul 2026), Raghavan (Mar–May 2026), Csajbók–Nagy (Jun 2026), Adajar et al. (2026):** all preprints. Their refereeing status is unknown as of 2026-11-29.
32. **Blindspot (method):** all my structural data come from N ≤ 140 (counts) and N ≤ 211 (values), which the evidence says is pre-asymptotic. Any extrapolation, including the "echo", may be an artefact of the Cantor regime.
33. **Blindspot (search):** negative findings (no stability theorem, no finite-range literature, no all-n smoothness result) reflect my searches, not certainty of absence.

## Contradictions / disputed points

1. **Current best r_3 upper bound.**
   - erdosproblems pages still describe Bloom–Sisask's exponent 1/9 as the "recent progress" (#160) or "further slight improvements" (#139).
   - Raghavan's arXiv abstract (v3, 15 May 2026) states N·exp(−c(log N)^{1/6}/log log N), and MOR (Jul 2026) cite it as the record.
   - One search-engine summary misreported Raghavan as saying 1/9 is the best known.
   - Resolution: the primary source is Raghavan's abstract — [Raghavan](https://arxiv.org/abs/2603.27045); [#160](https://www.erdosproblems.com/160).
2. **How far Szekeres's conjecture is verified.**
   - One secondary source said "true for k ≤ 4". Another said an earlier claimed proof for k = 4 was erroneous.
   - Dybizbański's abstract states k = 5 (r(122) = 32). OEIS A003002 and A262347 (a(122) = 1) are consistent with k = 5 holding, and with T_5 being the unique maximiser.
3. **The answer to Cameron–Erdős.**
   - BLS (2016/2017): "it is not inconceivable that the answer … is no" (Sidon and C_6 analogies).
   - MOR (2026) prove "yes" for k ≥ 5 along a subsequence and "believe" yes in general.
   - Small-n data trend the other way: the ratio is ≈ 1.9 and rising at n = 80.
   - Not a logical contradiction, but a live tension between evidence types.
4. **Green–Sawhney's bound form:** v1 gave e^{−(log N)^c} for c < 1/4; v2 gives e^{−c√log N}. Use v2.
5. **Kelley–Meka counting exponent:** the KM paper has d^{12}, the Bloom–Sisask exposition L(α)^{11}. These are different versions or expositions, not a conflict about truth.
6. **Attribution of the k ≥ 5 popular-difference counterexample:** "Bergelson–Host–Kra" versus "Ruzsa". It is the same construction, Ruzsa's appendix to the BHK paper.
7. **Cap set capacity lower bound:** the tracking table I fetched lists 2.2180 (Tyrrell). My recollection is that FunSearch (Romera-Paredes et al., Nature 2024) reported 2.2202 for a capacity lower bound **[UNVERIFIED; scope 05/06 should resolve]**.
8. **Moser's 1953 bound:** the OCR reads "n^{1−c/√log n}", while Heath-Brown cites "N·exp(−C√log N) for all N". These are equivalent forms; the constant is unverified.
9. **"Maximal" versus "maximum" terminology** (caps; AP-free sets): the AG(6,3) "112" comes from a table of "maximal caps" and should be "maximum". Larsson's μ(n) concerns *maximal* (inclusion-wise), while A262347 counts *maximum* (largest-size) sets. Reports must not conflate them.
10. **The task brief versus the current state.** The brief names BLS 2^{O(r_k(N))} as the state of the art; it is superseded (for all n) by MOR 2026.
11. **OEIS r_3 range versus new claims:** the OEIS b-file ends at 211; Ergezer's 212 claim is unproven.
12. **Larsson's lower bound text:** √(2n/3), versus a garbled refined bound √(420n/401) under a distribution assumption. Exact constants are unverified.

## Weird, opposite and distorted angles in this scope

- **Opposite extremal problem (saturation).** The *smallest* maximal 3-AP-free set is Θ(√m) in Z_m (Csajbók–Nagy 2026). In [n] it is Θ(√n) along n = 4^t, using base-4 digits {0,1} (Larsson 2009). The Szekeres set T_k is simultaneously maximum and maximal in [(3^k+1)/2]. The base-4 set is maximal but tiny: a "minimum of maxima" problem whose answer, √n, is polynomially far from r_3.
- **Uniqueness islands.** Among N ≤ 140 the maximiser is unique exactly at N ∈ {1, 2, 5, 14, 30, 41, 74, 84, 104, 114, 122}. Eleven isolated rigid sets, separated by oceans with up to 177,355 maximisers. Uniqueness is forced to happen only at jump points, where every maximiser must contain both endpoints.
- **Self-similar echo.** The counts after N = 41 and N = 122 agree for five steps (1, 4, 14, 41, 99), as if a renormalisation limit existed at Cantor scales.
- **"Small numbers lie".** All exact data are pre-asymptotic:
  - log_2(count)/r_3 rises to 1.9 although the conjecture says 1;
  - r_3(2m)/r_3(m) is ≈ 1.5–1.7 although regular variation would say 2;
  - submultiplicativity r_3(mn) ≤ r_3(m)·r_3(n) holds on all data although it is provably false;
  - densities follow a Cantor law, not Behrend's.
- **Longer is easier.** Cameron–Erdős is proven (along a subsequence) for k ≥ 5 but not for k = 3, 4, because Rankin's construction is relatively stronger.
- **Progress causing regress.** Kelley–Meka's better upper bound made BLS's all-n counting theorem weaker than trivial (MOR's remark).
- **The Behrend shape on opposite sides.** N·e^{−c√log N} is the best lower bound for 3-AP-free sets and the best upper bound for square-difference-free sets (Green–Sawhney). The 1/2 exponent is also the exact boundary of the MOR counting method: "1/2" is the uncanny constant of this whole scope.
- **Recursions blind to shape.** Every provable recursion is satisfied by N·exp(−c(log N)^β) for every β ∈ (0,1]. Within recursion-world, #142 is invisible.
- **Plateau rigidity (derived here).** An exact doubling plateau r_3(2M) = r_3(M) at M = 3^j·a would self-replicate downward and force r_3(M) ≤ 2^j·a. The function "remembers" base 3.
- **Z_N is non-monotone.** r_3(Z_41) = 9 < r_3(Z_39) = 10, at the very N where [N] has its unique Szekeres maximiser. Cyclic wrap-around destroys the Cantor advantage.
- **The finite-range "local" version** (no 3-AP with d ≤ D) collapses to r_3 up to a factor 3/2. Its asymptotic formula equals #142 plus slow variation: a "localised" problem that is not easier.
- **Arbitrary ground sets (#201).** The interval may not be the worst ground set (G_3(5) < R_3(5)). Is "r_k of the worst N-set" asymptotic to r_k(N)? That is open.
- **Opposite supersaturation (#179).** Sets crammed with 3-APs but no 4-AP: F_3(N,4) = N^{2−o(1)}, polynomially tied to r_4(N)/N.
- **A deterministic greedy rule with conjecturally random-like growth.** Stanley sequences are predicted to grow like k²/log k ("expected" Type 2), but no instance is proven. This is analogous to how r_3 "should" behave in a random-like way that we cannot prove.
- **An Erdős asymptotic-formula request in a colouring sibling** (#1186). Erdős hoped for an asymptotic formula for δ_k; for δ_3 two digits are pinned and in F_p the value is exactly 1/8. The asymptotic-formula ambition works in softened settings and fails in [N].
- **Statistical-mechanics portal.** log R_k(n) is the free energy of a hard-core gas on the k-AP hypergraph at fugacity 1. Cameron–Erdős says the "entropy per extremal particle" tends to 1, so #142 can be recast as computing a free energy to leading order (a speculative reframing).
- **Nothing / null conventions.** a(0) = 1 counts the empty set. Trivial APs (d = 0) and "non-trivial" definitions differ between Z and Z_N (even N), and MOR deliberately use a non-standard trivial-solution notion (their Remark 2.5). Such conventions change small values and can mislead formal statements (scope 08a/10).
- **Recursive self-reference of #142.** Every neighbour function in this dossier is bounded via r_k itself:
  - s_3(α), F_k(N,ℓ), the finite-range density, Z_N, the random version, h(N) in #160, counting R_k;
  - density-increment proofs of r_k bounds call the same problem on sub-progressions.

  The problem is self-similar not only in its extremal sets (Cantor) but in its proof architecture and its web of corollaries. Improving r_k improves all of them; none of them, so far, improves r_k.

## Leads not followed (and why)

- **Uniqueness/structure of the maximum sets at N = 74, 84, 104, 114** (and a check of N = 122 by my own code). Cariboni's 1.9 MB listing is grouped by cardinality and maximum and was not parsed with WebFetch. Exact enumeration at N = 122 was infeasible in Python (N = 70 already timed out after 60 s). Hand to the computation agents (C or SAT), who can also test the "echo" conjecture at k = 5.
- **r_3(365) versus 64** (the first possible Szekeres failure): this is computation scope (05). I found no construction beating 2^6.
- **Exact BLS Thm 1.6 and Croot–Sisask formulas:** the pdftotext output was garbled. A manual reading of the PDFs is needed.
- **Rankin's 1961 paper and O'Bryant 2011** for the exact exponent form: not fetched (scope 04).
- **Raghavan/Bloom–Sisask counting-form exponents:** not fetched (scope 02).
- **The EHPS construction's structure** (what replaces the sphere): only the abstract was read (scope 03).
- **KŁR 1996 primary page numbers; Friedgut–Hàn–Person–Schacht sharp threshold:** not fetched, to stay within the tool budget.
- **Quantitative Roth in primes post-2023** (Helfgott–de Roton, Naslund successors): one search gave nothing relevant, so I stopped.
- **Rudin's question on squares in APs** (Bombieri–Granville–Pintz, Bombieri–Zannier): tangential to r_k; noted only.
- **"Almost-APs" / tolerant APs:** no specific Erdős-style formulation was identified, so it was not searched.
- **Corners and [N]^2 quantitative bounds** (2025 quasi-polynomial work): scope 06.
- **Counting caps in F_3^n:** one search found nothing; not pursued further.
- **Stanley sequences 2023–2026:** one search found nothing newer than 2017; not pursued further.
- **Semchankau's exact theorem and the Komlós–Sulyok–Szemerédi constants:** only abstracts and site text were read.
- **Bhangale–Khot–Minzer restricted 3-APs and the 2026 slice-rank note:** titles only.
- **erdosproblems forum thread for #142** (one comment) and the formalized-statement nuances: scope 01/10.
- **Fox–Pohoata paper** (arXiv 1908.09905, "Sets without k-term progressions can have many shorter progressions"): relied on the erdosproblems #179 summary.
- **An OEIS search by terms for r_3(Z_N)** (odd N): not done. A text search returned no match; a terms search might find an entry for all N.
