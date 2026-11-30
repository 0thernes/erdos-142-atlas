# 12: Conceptual blockbusting and divergent, unorthodox thinking about Erdős Problem #142

**Scope:** researcher 12 of the Opus dossier, covering reframings, inversions, distortions, cross-domain metaphors and "insane but checkable" ideas. **Research date:** 2026-11-29. **Method:** James L. Adams' block taxonomy (perceptual, emotional, cultural/environmental, intellectual, expressive), plus inversion, SCAMPER, morphological analysis, lateral moves and non-anthropic viewpoints. Every idea is either grounded in a source I verified this session or explicitly tagged as my own inference or speculation. I used Adams' book only as a framework and quote nothing from it.

**Conventions (fixed here because sources mix them, see "Contradictions"):**
- ln is the natural log, and log_2 is always written explicitly. L := ln N. δ(N) := r_3(N)/N. F(N) := ln(N/r_3(N)) (the "deficit").
- **Shape exponent β:** F(N) = L^(β+o(1)), if such a β exists. **Cost exponent e = 1/β:** forcing a 3-AP at density δ needs L ≈ (ln 1/δ)^e.
- **Behrend-type constant C (natural normalization):** r_3(N) ≥ N·exp(−(C+o(1))·√L). The same bound written as N·2^(−(C₂+o(1))·√(log_2 N)) has C₂ = C/√(ln 2) (base-2 normalization).
- **Tags:**
  - [PROVEN]: carries a citation. For 2025–2026 arXiv preprints I write [PROVEN, preprint], meaning a claimed proof that I could not confirm as peer-reviewed.
  - [CONSENSUS]: standard background I did not re-fetch this session.
  - [HEURISTIC], [SPECULATION], [UNVERIFIED]: as named.
  - "(own derivation)": a short computation of mine. A report writer should treat these as checkable claims, not literature.

**Problem (paraphrase of erdosproblems.com/142):** r_k(N) is the largest |A| over A ⊆ {1,…,N} with no non-trivial k-term AP. Erdős asked for an asymptotic formula for r_k(N). The site lists a $10000 prize and points to #3 and #139. ([Erdős Problems #142, forum view](https://www.erdosproblems.com/forum/thread/142))

---

## Q1. Which mental blocks plausibly constrain thinking about r_k(N), and what concrete move busts each?

### Takeaway
Several of the "obvious" blocks were already partly broken between 2021 and 2026:
- **Spheres:** Behrend's spheres gave way to EHPS's torus and polygon blocks (2024).
- **Protocols:** NOF communication protocols produced better corner-free sets (2021).
- **Tensors:** algebraic-complexity "combinatorial degenerations" produced new solution-free sets (2022, 2026).
- **TCS methods:** the TCS-born Kelley–Meka method pushed upper bounds to exponent 1/6 (Raghavan 2026).
- **AI search:** AI search found finite cap-set certificates (2023).
- **Non-abelian groups:** bounds now transfer to all finite groups (Sabatini, Nov 2026).

Four blocks are still live:
1. Assuming an "asymptotic formula" must exist and be closed-form. The only forum comment challenges this, and the Lean formalization has a loophole.
2. Treating upper-bound and lower-bound methods as separate crafts. The F_p^n polynomial method silently caps the best integer construction method.
3. Staying with k fixed. For k ≫ log N the problem is trivially solved at first order.
4. Assuming convexity is the only mechanism for 3-AP-freeness.

### Cited Findings

#### Baseline (verified this session; every idea below must respect it)

**The problem page and forum** ([forum thread](https://www.erdosproblems.com/forum/thread/142))
- The site gives the prize as $10000. Erdős called the problem probably unattackable at present. He offered $1000 in [Er97c] and $10000 in [Er81]. The site notes that he elsewhere offered $5000 for essentially showing r_k(N) = o_k(N/log N) (Problem #3), so the prize values look internally inconsistent.
- The site says an asymptotic formula is far out of reach even for k=3. Its stated targets are:
  - the order of magnitude [Er80, Va99];
  - Erdős's remark that nobody knew whether r_k/r_{k+1} → 0 for any k ≥ 3.
- The page was last edited 27 Nov 2026 and links to OEIS A003002–A003005 and to the formal-conjectures Lean file.
- The only forum comment is by user jleng01, dated 09 Aug 2026. It asks whether there is any good reason to expect an asymptotic at all, rather than one only along a subsequence of N. It has one 👍, and posting is now suspended.
- Reactions:
  - "Looks difficult": TerenceTao, msawhney, TFBloom, jleng01, fefemath, RaziqStark, satsun93, Terrez1000, Rafikzeraoulia2025.
  - "Looks tractable": Chadyyyy1234, RaziqStark, satsun93, umpolungfish. Two users clicked both.
  - Proof claims: 0.

**The Lean formalization** ([raw Lean file](https://raw.githubusercontent.com/google-deepmind/formal-conjectures/main/FormalConjectures/ErdosProblems/142.lean))
- r is defined as `Set.IsAPOfLengthFree.maxCard`.
- The main theorem `erdos_142` states r k ~[atTop] `erdos_142.answer k`, where `answer` is a `def … := sorry`.
- The variants are:
  - `isTheta` (order of magnitude);
  - `three` (k = 3);
  - `lower`, which states r_k(N) = o(N/log N) and is the only theorem with a hypothesis (1 < k).
- The file contains a TODO about known upper bounds for small k.

**k = 3 upper bounds (chronological)**
- **Kelley–Meka 2023:** |A| ≤ exp(−c·(log N)^(1/12))·N ([arXiv 2302.05537](https://arxiv.org/abs/2302.05537), exponent as reported in [arXiv 2603.27045](https://arxiv.org/abs/2603.27045)). [PROVEN]
- **Bloom–Sisask exposition:** exponent 1/11 in the v1 abstract ([arXiv 2302.07211](https://arxiv.org/abs/2302.07211)). [PROVEN]
- **Bloom–Sisask note (Sep 2023):**
  - exp(−c·(log N)^(1/9))·N in the integers;
  - q^(n − c·n^(1/7)) in F_q^n.

  The gain comes from changing how almost-periodicity is applied ([arXiv 2309.02353](https://arxiv.org/abs/2309.02353)). [PROVEN]
- **Raghavan (v1 27 Mar 2026, v3 15 May 2026):** |A| ≤ exp(−c·(log N)^(1/6)·(log log N)^(−1))·N. The proof uses an iterated version of Kelley–Meka sifting plus Bloom–Sisask's bootstrapping of Croot–Sisask almost-periodicity. The paper is 24 pages with no journal reference ([arXiv 2603.27045](https://arxiv.org/abs/2603.27045)). [PROVEN, preprint]
- **Sabatini (10 Nov 2026):** every finite group G satisfies r_3(G) ≤ C|G|·exp(−c·(log|G|)^(1/6)/(log log|G|)^(1/3)). The proof combines Raghavan's result with large class-2 subgroups ([arXiv 2611.14464](https://arxiv.org/abs/2611.14464)). [PROVEN, preprint]

**k = 3 lower bounds**
- **Behrend 1946:** r_3(N) ≥ N·2^(−(2√2+o(1))·√(log_2 N)). Elkin improved the lower-order factor from (log_2 N)^(−1/4) to (log_2 N)^(+1/4), and Green–Wolf gave another proof (as described in [EHPS, arXiv 2406.12290](https://arxiv.org/html/2406.12290v1)). [PROVEN]
- **Elsholtz–Hunter–Proske–Sauermann (EHPS, 18 Jun 2024):** r_3(N) ≥ N·2^(−(C₂+o(1))·√(log_2 N)) with C₂ = 2√(log_2(24/7)) ≈ 2.667. This is the first improvement of Behrend's constant ([arXiv 2406.12290](https://arxiv.org/abs/2406.12290); [HTML](https://arxiv.org/html/2406.12290v1)). [PROVEN]
  - Converted (own derivation): C = 2√(ln(24/7)) ≈ 2.2200, against Behrend's 2√(2 ln 2) ≈ 2.3548.
  - In F_p^n the same paper gives (cp)^n for any c < √(7/24) ≈ 0.540, for n large relative to p. The previous barrier was c = 1/2.
  - The paper replaces arXiv 2401.12802 and Hunter's arXiv 2401.16106.

**k ≥ 4**
- **Leng–Sah–Sawhney:** improved Szemerédi bounds for all k, with a companion quasipolynomial inverse theorem for the U^{s+1}[N] norms ([arXiv 2402.17995](https://arxiv.org/abs/2402.17995)). [PROVEN] The exact bound form is not re-verified here; see the Gaps.
- **Green–Tao:** polylogarithmic bounds for r_4 (Mathematika 2017). [CONSENSUS; not fetched]

#### Evidence that particular blocks have already been busted
- **Spheres block:** EHPS replace Behrend's sphere with a randomized embedding into the torus [0,1)^n ([HTML](https://arxiv.org/html/2406.12290v1)). The ingredients are:
  - a set S of measure about (7/24)^(n/2), on which x+z ≡ 2y (mod 1) forces |x_i − z_i| < δ for every i;
  - S is a slice of a product of 2-dimensional blocks T, each a union of polygons of area close to 7/24;
  - each block carries a function f with f(x)+f(z) ≥ 2f(y) + |x−z|².

  The authors call T somewhat ad hoc and think 7/24 can probably be improved. [PROVEN]
- **Protocol-to-construction portal:**
  - Linial–Shraibman built larger corner-free sets from better NOF Exactly-N protocols, the first construction not built on Behrend's set ([arXiv 2102.00421](https://arxiv.org/abs/2102.00421); [Discrete Analysis](https://discreteanalysisjournal.com/article/28933)).
  - Green's combinatorial version improved the constant further ([arXiv 2102.11702](https://arxiv.org/abs/2102.11702)).
  - The reported constants are about 2.402 and about 1.822, against Behrend's 2√2 ([lecture notes](https://www.cs.umd.edu/users/gasarch/COURSES/752/S22/cornerfree.pdf)). [PROVEN]
  - An extension to k > 3 players exists ([arXiv 2309.06554](https://arxiv.org/abs/2309.06554)).
- **Algebraic-complexity portal:**
  - Christandl–Fawzi–Ta–Zuiddam (ITCS 2022) used combinatorial degenerations, a tool from the theory of matrix multiplication. They obtained corner-free subsets of F_2^n × F_2^n of size Ω(3.39^n/poly(n)), up from Ω(2.82^n), against an upper bound of 4^(n−o(n)) ([arXiv 2111.08262](https://arxiv.org/abs/2111.08262)). [PROVEN]
  - Hametner–Solymosi (12 Sep 2026) used the same method for linear equations ([arXiv 2609.13972](https://arxiv.org/abs/2609.13972)). [PROVEN, preprint]
    - For 3x+y−2z−2w = 0 (Green's Problem 16) they get r_L(N) = Ω(N^0.5608687).
    - For a family of 4-variable equations they get Ω(N^(1/2+ε_L)).
    - The greedy bound Ω(N^(1/(s−1))) is never optimal for primitive translation-invariant forms.
- **TCS-to-additive-combinatorics portal:** Jaber–Liu–Lovett–Ostuni–Sawhney (Apr 2025) proved quasipolynomial bounds for corners: a corner-free subset of G×G has size at most |G|²·exp(−(log|G|)^Ω(1)) ([arXiv 2504.07006](https://arxiv.org/abs/2504.07006); [ECCC TR25-047](https://eccc.weizmann.ac.il/report/2025/047)). [PROVEN, preprint]
  - Ingredients: Kelley–Meka, almost-periodicity, and Conlon–Fox–Zhao densification.
  - Consequence: polynomial lower bounds for the nondeterministic NOF complexity of Exactly-N.
- **AI-search portal:** FunSearch found a size-512 cap set in F_3^8 (the previous record was 496) and raised the cap-set capacity lower bound to 2.2202, using admissible sets ([Nature 2024](https://www.nature.com/articles/s41586-023-06924-6); [Wikipedia summary](https://en.wikipedia.org/wiki/FunSearch)). [PROVEN] X-evolve reports 2.2203 ([arXiv 2508.07932](https://arxiv.org/abs/2508.07932)). [PROVEN, preprint]
- **The "it only works for abelian groups" block:** Sabatini 2026 transfers 3-AP-free bounds to all finite groups ([arXiv 2611.14464](https://arxiv.org/abs/2611.14464)). [PROVEN, preprint]

### Inferences
Each block below is labelled with its Adams category. All moves are my own; the pointers refer to the catalogue in Q6.

| # | Block | Why it plausibly binds | Concrete busting move | Ideas |
|---|---|---|---|---|
| B1 | "Density increment is the only route" (intellectual: one strategy) | Every quantitative upper bound from Roth to Raghavan 2026 is increment-based (KM, BS, Raghavan, cited above) | Prove Behrend-shape in a model where a non-increment method works (the polynomial method in the "diagonal" groups Z_p^n with ln p ≍ n); then try entropy, tensor, protocol and SDP routes | I-08, I-20, I-21, I-22, I-23 |
| B2 | "Spheres are the only good constructions" (perceptual: stereotyping) | 78 years without a constant improvement (1946 to 2024) | Already broken by EHPS. Next, optimize the low-dimensional building block numerically; general windows; non-quadratic convexity moduli; degeneration certificates | I-06, I-44, I-45, I-22 |
| B3 | "An asymptotic formula must exist and be closed-form" (intellectual/emotional: intolerance of ambiguity) | the question of the forum user jleng01 (inferred name redacted 2026-11-30); the Lean `answer := sorry` loophole | Precision ladder; aim for a *variational* formula (a geometric "capacity") rather than a closed form; seriously entertain non-existence | I-01, I-02, I-03, I-06 |
| B4 | "Do k=3 first" (cultural: tradition) | The literature is overwhelmingly about fixed small k | For k/ln N → ∞ the first-order asymptotic r_k ~ N is trivial; the square-root scale is almost exact; the threshold k_{1/2}(N) is a clean new question | I-36, I-37, I-38, I-40 |
| B5 | "Integers behave like F_3^n" (perceptual: wrong model) | F_3^n has power savings, but [N] cannot (Behrend) | The right finite model is Z_p^n with ln p ≍ n. There the problem is *provably* of Behrend shape, and optimized constructions reproduce Behrend's and EHPS's integer constants exactly | I-08, I-09, I-10 |
| B6 | "Computation is useless for asymptotics" (cultural) | At accessible N, √L varies by about 0.17 | Computation cannot *tell asymptotic forms apart*, but it is decisive for *finite certificates inside* asymptotic constructions (EHPS's 2D block, FunSearch's admissible sets, Hametner–Solymosi's certificates) | I-06, I-17, I-22, I-50 |
| B7 | "Upper and lower bounds are separate crafts" (cultural: specialization) | Separate literatures | The Ellenberg–Gijswijt *upper* bound in F_p^n caps EHPS-type *constructions* at C ≳ 1.175 (natural); protocols yield constructions | I-07, I-23 |
| B8 | "[N] is just a neutral container" (perceptual: over-delimiting) | The host is rarely varied | Intervals are essentially the worst-case host (KSS/Semchankau). S-units allow positive density. Primes, random sets and Rankin sets are worth comparing | I-31 to I-34 |
| B9 | "Maximum size is the right functional" (intellectual) | Only extremal size is studied | Count, supersaturation, online/greedy size, chromatic number W(3;r) | I-15, I-30, I-41, I-46 |
| B10 | "$10000 and 'unattackable'" (emotional: fear of failure) | Prize and labels deter people | Use falsifiable intermediate targets: beat 7/24 in EHPS; reach e ≤ 5; prove the "diagonal theorem"; prove the method wall | I-06, I-07, I-08 |
| B11 | "We must think as a human or an AI" (cultural; the user asked for neither) | Anthropocentric heuristics | Take the viewpoint of the pattern, of Fourier space, of a SAT solver, of a single integer, of a lattice gas | Q2, I-42, I-43 |
| B12 | "Abelian structure is essential" (perceptual) | Classical setting | Already broken (Sabatini 2026). Ask which group of order M is the worst case | I-48 |
| B13 | "Convexity is the only mechanism" (perceptual) | Behrend, Elkin, Green–Wolf and EHPS all slice convex potentials | A variance (ANOVA) argument suggests any convex-potential construction is stuck at shape √L. Entering the valley requires non-convex, carry-exploiting mechanisms | I-11, I-12, I-13 |
| B14 | "Asymptotic means N → ∞ with everything else fixed" (perceptual) | Habit | Take joint limits (k,N) and (p,n) | I-08, I-36 to I-38 |
| B15 | One normalization, one language (expressive) | The sources disagree (2.667 / 2.218 / 2√2 / 2√(2 ln 2)) | Keep a normalization table; translate into quasicrystal, tensor, protocol and game language | I-44, I-51 |
| B16 | "Self-similarity is good" (intellectual) | Cantor and Stanley sets look natural | Self-similar 3-AP-free sets are polynomially sparse. Behrend sets are "holistic" and scale-specific | I-15, I-19 |

### Gaps
- I could not verify the exact form or constants of Leng–Sah–Sawhney's bound for k ≥ 5, or the exact Green–Tao exponent for k = 4. Those are scope 04.
- I did not read Raghavan's paper body. The per-step costs (Bohr rank and radius) that would pin down the bookkeeping in I-04 and I-05 are therefore unverified.
- I did not open Green's "100 open problems" PDF, so its exact problem numbers for r_3 and Behrend-type questions are unverified, apart from Problem 16 (named in Hametner–Solymosi).

---

## Q2. Reframings: statistical physics, LP/SDP/flag algebras, entropy, continuous and measure-theoretic analogues, p-adic and function fields, hypergraphs and Gowers norms, ergodic theory, and the viewpoints of Fourier space, a SAT solver and a single integer

### Takeaway
Every reframing I examined falls into one of two groups.

**(a) It reproduces the Behrend √L shape.** This covers:
- the diagonal finite-field model;
- torus slices;
- model sets;
- convex potentials;
- multicolour van der Waerden numbers W(3;r).

**(b) It is provably far too weak at this scale.** This covers:
- generic hypergraph bounds and the random-greedy process, which reach about √(N log N);
- finite-window LP/SDP, which can only certify constant density;
- pure L² Fourier arguments, which hit the log barrier.

The reframings with real theorems behind them are communication complexity, tensor degenerations, min-entropy/"spread" (Kelley–Meka's own language), and the polynomial method in the diagonal model.

### Cited Findings
- **Statistical physics / counting.** The number of k-AP-free subsets of [n] is 2^(O(r_k(n))) for infinitely many n. This answers part of a Cameron–Erdős question, whose 2^((1+o(1))·r_k(n)) form stays open. The proof uses supersaturation and hypergraph containers, and the paper includes a density result for primes with no (k+1)-AP ([Balogh–Liu–Sharifzadeh, arXiv 1605.03172](https://arxiv.org/abs/1605.03172)). [PROVEN] Counting k-AP-free sets of small size is studied in [arXiv 2109.02964](https://arxiv.org/abs/2109.02964). [UNVERIFIED content; title only]
- **Entropy.**
  - Kelley–Meka's Simons slides frame their argument with min-entropy, a "near-uniform" condition and an entropy deficit ([KM slides](https://simons.berkeley.edu/sites/default/files/2023-08/3-Progressions-Presentation.pdf)). [PROVEN as a description of their framing]
  - Green's Oxford notes place entropy methods and Marton's conjecture beside Roth's theorem ([notes](https://courses.maths.ox.ac.uk/mod/resource/view.php?id=60921)).
  - My search found no Shannon-entropy (PFR-style) proof of Roth's theorem. That is a negative result of one search, not proof of absence.
- **Continuous and measure-theoretic analogues.**
  - Keleti built compact sets of Hausdorff dimension 1 in ℝ with no 3-APs.
  - Łaba–Pramanik showed that suitable Fourier decay plus mass decay forces 3-APs.
  - Shmerkin built compact Salem sets in ℝ/ℤ of every dimension, including 1, with no 3-APs, using random translates of Behrend-type sets ([arXiv 1510.07596](https://arxiv.org/abs/1510.07596)). [PROVEN] Behrend sets are thus literal ancestors of fractal counterexamples.
  - Sets of full Hausdorff, or even Assouad, dimension contain arbitrarily good approximate APs ([Fraser–Shmerkin–Yavicoli, arXiv 1910.10074](https://arxiv.org/abs/1910.10074)). [PROVEN]
- **Finite-field and function-field analogues.**
  - EHPS: in F_p^n, any c < √(7/24) is achievable, against an Ellenberg–Gijswijt upper-bound constant of about 0.85; the authors stress how large the gap is ([HTML](https://arxiv.org/html/2406.12290v1)). [PROVEN]
  - Kelley–Meka-type method in F_q^n: q^(n − c·n^(1/7)) ([arXiv 2309.02353](https://arxiv.org/abs/2309.02353)). [PROVEN]
  - Bloom–Sisask note that no analogue of the polynomial method is known for the integers ([BS exposition](https://arxiv.org/abs/2302.07211); via search summary). [PROVEN as their remark]
- **Hypergraphs and arbitrary hosts.** Semchankau studies φ_k(n) = min over n-element B ⊂ ℤ of the largest k-AP-free subset of B. He continues Komlós–Sulyok–Szemerédi (1975), who showed that in a suitable sense the interval [1,n] is the case that matters ([arXiv 2010.04490](https://arxiv.org/abs/2010.04490); KSS record: Acta Math. Hungar. 26 (1975) 113–121, [Szemerédi publication list](https://old.renyi.hu/~szemered/pub.html)). [PROVEN; exact constants UNVERIFIED]
- **Ergodic theory and popular differences.**
  - Bergelson–Host–Kra asked for popular differences. Green answered for 3-APs and Green–Tao for 4-APs.
  - The statement fails for k ≥ 5 by Ruzsa's construction in an appendix to BHK. It is a modified Behrend construction, and any polynomial bound fails ([Y. Zhao slides](https://yufeizhao.com/research/slides/popular_difference.pdf)).
  - For 3-APs, Fox–Pham–Zhao show the threshold N_0(δ) is a tower of twos of height Θ(log 1/δ) ([arXiv 2004.13690](https://arxiv.org/abs/2004.13690)). [PROVEN]
  - "Sets of k-recurrence but not (k+1)-recurrence" ([arXiv math/0503367](https://arxiv.org/abs/math/0503367)) is a dynamical analogue of Erdős's r_k/r_{k+1} question. [UNVERIFIED content; title only]
- **SAT and exact computation.**
  - OEIS A003002 has r_3(n) for n = 0..211 in Fausto A. C. Cariboni's b-file (2018), with maximal-span witness sets.
  - Earlier work: Dybizbański 2012 (EJC) gave 120 terms, and Shreevatsa R (2009) used brute force with pruning.
  - The page lists a 2026 arXiv paper by Mehmet Ergezer, "Witness-split + window-cardinality refinement for r_3(N)", but gives no details.
  - The data section shows a(74..77) = 22 ([OEIS A003002](https://oeis.org/A003002)). [PROVEN as listed]
- **AI-driven exploration.** AlphaEvolve was run on 67 problems in analysis, combinatorics, geometry and number theory ([Georgiev, Gómez-Serrano, Tao, Wagner, arXiv 2511.02864](https://arxiv.org/abs/2511.02864)). Whether progression-free sets were among them is UNVERIFIED.
- **Games.** In the Maker–Breaker k-AP game on [n], Beck's threshold is W*(k) = 2^(k(1+o(1))), single-exponential, in contrast with the huge gaps for W(k) ([Wikipedia: Arithmetic progression game](https://en.wikipedia.org/wiki/Arithmetic_progression_game); [arXiv 2309.09145](https://arxiv.org/abs/2309.09145)). In the biased version the threshold bias is Θ(n^(1/(k−1))), and the random strategy is the best known Maker strategy ([arXiv 1711.07251](https://arxiv.org/abs/1711.07251)). [PROVEN; exact constants UNVERIFIED]
- **Greedy and self-similar sets (Stanley sequences).** Odlyzko–Stanley (1978) studied greedy 3-AP-free sequences ([arXiv 1408.1940](https://arxiv.org/abs/1408.1940); [arXiv 1408.4710](https://arxiv.org/abs/1408.4710); [arXiv 1502.06013](https://arxiv.org/abs/1502.06013)).
  - Type 1 is structured: αn^(log_2 3)/2 ≤ a_n ≤ αn^(log_2 3), where α can be any rational ≥ 1 with a power-of-3 denominator.
  - Type 2 is conjecturally chaotic with a_n = Θ(n²/log n). No sequence has been *proven* to be Type 2, but S(0,4) has been checked experimentally by Lindhurst. [PROVEN for Type 1; HEURISTIC for Type 2]

### Inferences
Each reframing below is "own derivation" unless a source is cited.

**Lattice gas (statistical physics).**
- Model a 3-AP-free set as a hard-core lattice gas on ℤ with a non-local 3-body exclusion acting at every scale.
- The ground-state density is δ(N) → 0 (Roth): the gas cannot "crystallize" at positive density. Its maximum-density states (Behrend) are high-dimensional sphere projections, more like quasicrystals than crystals.
- By BLS, the free energy at fugacity 1 equals the ground-state density up to constants, for infinitely many N: counting matches optimization.
- Open physics-style question: does the entropy curve S(m) = ln #{3-AP-free m-subsets of [N]} show a "condensation" kink between the random regime (m ≲ √N) and the structured regime (m near r_3(N))?

**Random threshold and greedy processes.**
- First moment: a random set of density p has about p³N²/4 3-APs. Deletion therefore gives a 3-AP-free set of size about c√N. [CONSENSUS]
- Random greedy independent sets in 3-uniform hypergraphs with degree about N and bounded codegree should have size about √(N log N). The 3-AP hypergraph has codegree at most 3. [HEURISTIC; the Bennett–Bohman-type theorem is UNVERIFIED for this hypergraph]
- Striking coincidence: Odlyzko–Stanley Type-2 growth a_n ~ n²/log n inverts to a counting function of about √(x log x), exactly the random-greedy scale. Chaotic Stanley sequences are what "online, myopic" 3-AP-avoidance looks like. The gap to offline is N^(1/2−o(1)).

**LP / SDP / flag algebras.**
- Subadditivity gives r_3(N) ≤ ⌈N/m⌉·r_3(m), so any certificate of fixed window size certifies only δ ≤ r_3(m)/m + O(m/N), a constant.
- Hence no fixed-size LP/SDP/flag-algebra relaxation can prove o(N). An asymptotic upper bound needs a *scale-free* certificate, such as a recursive inequality.
- Schrijver-style triple SDPs, which work for codes, are natural for 3-term relations, but would only refine small-N values. [HEURISTIC]

**Entropy.**
- Kelley–Meka's L^p norms with p ≈ log(1/δ) are Rényi entropies in disguise. The min-entropy framing on their slides suggests a full Rényi or Shannon rewrite of "sifting" and "Hölder lifting".
- PFR-style Shannon submodularity is the untried tool. [SPECULATION about payoff]

**Continuous analogue: a precise "continuous Erdős #142".**
- Question: for which gauge functions h(r) = r·exp(−ψ(ln 1/r)) is there a compact 3-AP-free E ⊂ ℝ with H^h(E) > 0?
- Keleti and Shmerkin give full dimension, i.e. ψ = o(ln 1/r). Discretizing an exactly 3-AP-free E at scale r does *not* give a 3-AP-free set of intervals, so integer upper bounds do not transfer directly. The continuous critical gauge could therefore exceed the integer deficit. [SPECULATION]

**p-adic, profinite and adelic analogues.**
- A set of positive Haar measure in ℤ_p or ℤ-hat contains 3-APs, by density points. [CONSENSUS]
- Behrend is a hybrid: non-archimedean digits with an archimedean sphere on the digit vector. EHPS is purely archimedean (a torus). Mixed multi-base constructions are unexplored as far as I can tell. [SPECULATION]

**Function fields.**
- Polynomials of degree < n over F_q form the additive group F_q^n, so the function-field analogue of [N] is exactly the cap-set world, with power savings.
- Even there no asymptotic formula is known: the cap-set capacity lies in [2.2202 (or 2.2203), 2.756], per the sources above. The "easy" analogue is unsolved at the exponential-constant level. [own synthesis]

**Hypergraph benchmark.**
- Generic bounds for hypergraphs with degree D ≈ N and bounded codegree give about √(N log N).
- Cap sets (F_3^n affine lines) give N^0.72 to N^0.92.
- The ℤ_N 3-AP hypergraph gives N^(1−o(1)).
- So the 3-AP hypergraph of the integers is the *most independent* of these near-Steiner triple systems. All the difficulty, and all the Behrend room, comes from arithmetic order and convexity, not from the incidence structure. [HEURISTIC; the STS comparisons are UNVERIFIED]

**Gowers norms.**
- A 3-AP-free set has large U² deviation. The *extremal* examples are U³-type objects (level sets of a quadratic form): a degree-2 object kills a degree-1 pattern.
- The same "degree jump" appears in Rankin's ℓ = ⌈log_2 k⌉ and in Ruzsa's popular-difference counterexample starting exactly at k = 5 (see I-24). [SPECULATION about a common cause]

**Viewpoint of Fourier space.**
- For odd N, with the unnormalized transform Â(r) = Σ_x 1_A(x)·e(−rx/N), the number of solutions of x+z ≡ 2y in A³ is (1/N)·Σ_r Â(r)²·Â(−2r). So A is 3-AP-free in ℤ_N iff Σ_r Â(r)²·Â(−2r) = N·|A|, i.e. only the |A| trivial solutions. (Own derivation; sign conventions vary.) The spectrum must cancel a cubic sum, like a frustrated spin system in frequency space.
- Pure L² arguments stall near the log barrier (Sanders: N/log^(1−o(1)) N; Bloom: N(log log N)^4/log N; see [Sanders, Annals 2011](https://annals.math.princeton.edu/2011/174-1/p20) and [Bloom, arXiv 1405.5800](https://arxiv.org/abs/1405.5800)). Kelley–Meka escaped by working in *physical space* with high L^p norms.

**Viewpoint of a SAT solver.**
- The instance has N variables and about N²/4 3-clauses plus a cardinality constraint. Its natural "learned lemmas" are subadditivity and dilation invariance.
- The solver can certify the 211 known values (via branch and bound), but it sees only local structure. Behrend structure is global (one sphere across all digits), so local reasoning is blind to it.

**Viewpoint of a single integer.**
- For x ∈ A, the forbidden set is {2x−a, (x+a)/2, 2a−x : a ∈ A}, of size at most 3|A|.
- In a near-extremal set these forbidden sets overlap enormously. Equivalently, (A+A) meets 2·A only on the diagonal, so 3-AP-free sets of density δ have doubling of order 1/δ. Behrend sets have |A+A|/|A| ≈ exp(C√L).

**Viewpoint of the pattern {0,1,2}.**
- Its symmetry group is the affine group, and any two points determine the third in at most 3 ways.
- Among such "2-determined" patterns, those coming from convex-combination equations ax + by = (a+b)z with a,b > 0 all admit Behrend-type constructions (strict convexity of |·|²). This is the structural reason the √L shape appears. [CONSENSUS for 3-variable invariant equations; Ruzsa's genus theory not re-fetched]

### Gaps
- I found no literature on "3-AP-free model sets" (quasicrystal language), on SDP bounds for r_3(ℤ_N), on gauge-function versions of Keleti/Shmerkin, or on entropy-curve phase transitions. Each looks novel, but my search was not exhaustive.
- The random-greedy-in-3-AP-hypergraph scaling and the STS independence numbers are from memory and unverified.

---

## Q3. Inversions, opposites and distortions: maximizing APs; replacing [N] by primes, smooth numbers, random sets or Behrend sets; varying "non-trivial"; letting k grow with N; nonsensical k

### Takeaway
The difficulty is concentrated in a narrow "phase": k fixed and at least 3, an additively rich host (intervals are essentially the worst case), and unrestricted differences. Moving off that phase either collapses the problem or lands on an equally hard cousin.

**Collapses:**
- multiplicative hosts (S-units) allow positive density;
- for k ≫ ln N, r_k ~ N trivially;
- large-gap "non-trivial" gives positive density.

**Equally hard cousins:**
- supersaturation;
- W(3;r);
- the cap-set capacity;
- relative r_3 inside 4-AP-free sets, which is Erdős's ratio question again.

### Cited Findings
- **Three colours (Fox–Hunter, 1 Jun 2026):** for large k there is a 3-colouring of the first 2^(k·log* k/4) positive integers with no monochromatic k-AP. So w(k;3) grows faster than any exponential. The paper also resolves an Erdős–Graham problem on canonical van der Waerden numbers ([arXiv 2606.02541](https://arxiv.org/abs/2606.02541)). [PROVEN, preprint]
  - A search snippet from the same paper describes an "interval lemma": a set of size ≤ εN containing at least a δ-fraction of every k-AP in [N], for k ≥ e^(36/ε) and N ≤ 2.5^k. [UNVERIFIED detail; snippet only]
- **Hitting sets at the square-root scale (Korsky, v1 1 Jun 2026, v2 8 Oct 2026):** let f(N,k) be the minimum size of a subset of {0,…,N−1} meeting every k-AP with positive difference. Then:
  - f(n², n) ≥ n + n^(1−o(1)), improving Truss;
  - f(p², p) ≤ 2p − (√2 − o(1))·√(p/log p) for primes p, improving Xu.

  ([arXiv 2606.01780](https://arxiv.org/abs/2606.01780)). [PROVEN, preprint] By definition f(N,k) = N − r_k(N).
- **Relative problem inside 4-AP-free hosts:** "Four-term progression free sets with three-term progressions in all large subsets" ([arXiv 1905.08457](https://arxiv.org/abs/1905.08457)). [UNVERIFIED: authors and exact statement not checked]
- **Restricted differences:** polynomial-Szemerédi bounds continue in "Further bounds in the polynomial Szemerédi theorem" ([arXiv 2610.12032](https://arxiv.org/abs/2610.12032)). [UNVERIFIED content]
- **Arbitrary hosts:** Semchankau and Komlós–Sulyok–Szemerédi, as in Q2 ([arXiv 2010.04490](https://arxiv.org/abs/2010.04490)).
- **Other linear equations:** Hametner–Solymosi, as in Q1 ([arXiv 2609.13972](https://arxiv.org/abs/2609.13972)).
- **"Complex k" as corners:** quasipolynomial corner bounds ([arXiv 2504.07006](https://arxiv.org/abs/2504.07006)).
- **Degenerate k in the Lean statement:** the main theorem quantifies over every natural k with no hypothesis k ≥ 3; only the `lower` variant assumes 1 < k ([raw Lean file](https://raw.githubusercontent.com/google-deepmind/formal-conjectures/main/FormalConjectures/ErdosProblems/142.lean)).
- **Older survey:** gives n/2^(√(8 log n)) < r_3(n) < c·n·(log log n)^4/log n, i.e. Behrend's base-2 form (√8 = 2√2) and Bloom's 2014 upper bound ([arXiv 2206.10037](https://arxiv.org/abs/2206.10037)). [PROVEN, superseded]

### Inferences
**Maximizing APs instead.**
- In ℤ the inverted problem is trivial: an m-term AP maximizes the number of 3-APs, about m²/4, because each same-parity pair (a,c) has at most one midpoint. (own derivation)
- The interesting opposite is *minimizing* 3-AP density at fixed density α (supersaturation), m(α).
  - Behrend-type blow-ups give m(α) ≤ α^(c·ln(1/α)). [CONSENSUS]
  - Varnavides plus Raghavan give m(α) ≥ exp(−C·(ln 1/α)^(6+o(1))). (own derivation from the cited bounds)
  - So m(α) has the same valley (cost exponent in [2, ≈6]).

**Primes and sparse random hosts.** For a random S_p ⊂ [N] with p ≫ N^(−1/2), the largest 3-AP-free subset is o(pN) (Kohayakawa–Łuczak–Rödl, Conlon–Gowers, Schacht). [CONSENSUS; not fetched] A sharp transference r_3(S_p) = (1+o(1))·p·r_3(N) for p above some threshold would "export" Erdős #142 to sparse hosts. I do not know whether it is known. [SPECULATION]

**S-units and smooth numbers (own derivation).**
- If a, b, c are S-units with a + c = 2b, then (a/b, c/b) solves the S-unit equation x + y = 2. That equation has finitely many solutions (Evertse's theorem). [CONSENSUS]
- So every element lies in boundedly many 3-APs inside the S-units, and a positive proportion of {S-units ≤ N} can be kept 3-AP-free: Roth fails in multiplicative hosts.
- Examples for S = {2,3}, all checked by arithmetic: (1,2,3), (2,3,4) and (2,9,16), since 2 + 16 = 18 = 2·9.
- Growing the smoothness bound y interpolates between "positive density" and "Roth".

**Behrend sets as hosts.**
- A 3-AP-free host is trivially its own answer for k = 3.
- The meaningful self-referential version is r_3 *inside a 4-AP-free host*. Large 4-AP-free sets whose large subsets all contain 3-APs bear directly on whether r_3/r_4 → 0 (cross-link 04).

**Varying "non-trivial".**
- (a) Forbid only differences d ≥ εN: an interval of length 2εN has no such 3-AP, so positive density survives. (own derivation)
- (b) Restricting d to squares or shifted primes gives polynomial Roth/Szemerédi.
- (c) Landmine in ℤ_N with N even: x, x+N/2, x satisfies x + x ≡ 2(x+N/2). This is a "fake" 3-AP with a repeated element. Definitions of r_3(ℤ_N) must exclude it, which is why papers often take N odd. (own derivation)
- (d) "At most K 3-APs allowed" is a temperature knob between r_3(N) and N.

**k growing with N (own derivations except where noted).**
- Trivial bounds: ⌊N/k⌋ ≤ N − r_k(N), since the complement must meet each of ⌊N/k⌋ disjoint blocks. And N − r_k(N) ≤ (2+o(1))·N·ln N/k, by a random hitting set of density 2 ln N/k and a first-moment count over at most N²/k k-APs.
- Hence for k/ln N → ∞, r_k(N) ~ N. **Erdős's asymptotic formula holds trivially in this regime.** The second-order term N − r_k(N) ∈ [N/k, 2N·ln N/k] is the dense-end valley, and Korsky's result shows the log factor disappears at k = √N.
- Two-colourings: the Lovász Local Lemma and Berlekamp give W(k;2) > 2^k/(ek), so r_k(N) ≥ N/2 once k ≥ (1+o(1))·log_2 N. [CONSENSUS; not fetched]
- Three-colourings: from Fox–Hunter (take the largest colour class), r_k(N) ≥ N/3 already for k ≥ (4+o(1))·log_2 N/log* N, i.e. density 1/3 with k = o(log N).
- Upper bounds stay weak: Gowers and LSS give r_k(N) = o(N) only for k up to very slowly growing iterated logarithms.

**Nonsensical k made sensible.**
- (i) k ≤ 2: r_2 = 1 and r_1 = 0. The Lean main theorem includes these degenerate k.
- (ii) "Negative k": N − r_k(N) is the hitting-set function (Korsky's f).
- (iii) "Fractional k": Rankin/O'Bryant lower bounds depend on k only through ℓ = ⌈log_2 k⌉ (exponent 1/ℓ), a step function. One can ask whether the truth is also stepwise ([O'Bryant, arXiv 0811.3057](https://arxiv.org/abs/0811.3057); formula recalled, constants UNVERIFIED).
- (iv) "Complex k": a 3-AP in ℤ[i] with complex difference, {x, x+d, x+id}, is an isosceles right triangle. Corners are the axis-parallel cousin, and they now have quasipolynomial bounds.
- (v) "k = ∞": countably many infinite APs can be hit by a sparse set, so density-1 sets avoiding all of them exist. [CONSENSUS] The problem collapses.

### Gaps
- I have not verified whether sharp transference r_3(S_p) ~ p·r_3(N) is known (sparse random sets, primes).
- I did not search for post-Kelley–Meka bounds for Roth in the primes.
- I do not know whether the dense-end second-order question (log N ≪ k ≪ √N) has literature beyond Truss, Xu and Korsky.
- The S-unit argument rests on Evertse's theorem, which I did not re-fetch.

---

## Q4. The uncanny valley between exp(−c·(log N)^{1/9}) (now 1/6) and exp(−C·√log N): what sets would have to exist if the truth lies strictly inside, and what would a counterexample to Behrend-sharpness need?

### Takeaway
As of 2026-11-29 the valley for k = 3 has two dimensions.
- **Shape:** β ∈ [1/6 (Raghavan 2026, losing a log log factor), 1/2], i.e. cost exponent e ∈ [2, ≈6]. The task's "1/9" is out of date.
- **Constant at shape 1/2:** C ∈ (0, 2.2200] in natural normalization. A heuristic wall at C ≈ 1.175 applies to every torus-slice construction, because the Ellenberg–Gijswijt bound in F_p^n caps them.
- **Diagonal model is solved at the shape level:** in the family ℤ_p^n with ln p ≍ n (own derivation), r_3 is *provably* exp(−Θ(√ln|G|)). Optimized constructions there reproduce Behrend's 2√(2 ln 2) and EHPS's 2√(ln(24/7)) exactly.
- **Consequence:** any inhabitant of the integer valley (β < 1/2) must exploit carries, must not transfer to vector spaces, and, heuristically, must not be a level set of a strongly convex potential.

### Cited Findings
- **Valley endpoints:**
  - Raghavan: exp(−c·L^(1/6)/ln L) ([arXiv 2603.27045](https://arxiv.org/abs/2603.27045)) [PROVEN, preprint];
  - Bloom–Sisask: exp(−c·L^(1/9)) ([arXiv 2309.02353](https://arxiv.org/abs/2309.02353)) [PROVEN];
  - EHPS: exp(−(2.2200+o(1))·√L) ([arXiv 2406.12290](https://arxiv.org/abs/2406.12290)) [PROVEN];
  - Behrend: exp(−(2.3548+o(1))·√L) [PROVEN].
- **What EHPS say about sharpness:** they note one cannot hope for r_3(N) ≤ N^(1−γ). They do not claim Behrend-type bounds are sharp ([HTML](https://arxiv.org/html/2406.12290v1)).
- **EHPS finite-field data:** in F_p^n, (cp)^n is achievable for c < √(7/24) ≈ 0.540 when n is large relative to p, against an Ellenberg–Gijswijt upper-bound constant of about 0.85. The general abelian-group version is (7/24)^(n/2)/(10^6·m²·n³)·m_1⋯m_n ([HTML](https://arxiv.org/html/2406.12290v1)). [PROVEN]
- **Kelley–Meka bounds for corners are quasipolynomial**, so the valley phenomenon is shared by corners ([arXiv 2504.07006](https://arxiv.org/abs/2504.07006)). [PROVEN, preprint]

### Inferences
**1. Normalization table (own derivation).** Natural constant C; base-2 constant C₂ = C/√(ln 2).

| | C (natural) | C₂ (base 2) |
|---|---|---|
| Behrend | 2√(2 ln 2) ≈ 2.3548 | 2√2 ≈ 2.8284 |
| EHPS | 2√(ln(24/7)) ≈ 2.2200 | 2√(log_2(24/7)) ≈ 2.6665 |
| Heuristic torus-slice wall (I-07) | ≈ 1.14 to 1.18 | ≈ 1.37 to 1.41 |

**2. Per-coordinate efficiency c and the slice exponent θ (own derivation).** Write a digit-box or torus construction in d coordinates with base b, so N ≈ b^d.
- A per-coordinate retained fraction c gives density c^d.
- Choosing a level set of a potential costs a factor of about b^θ·poly(d).
- The deficit is then F ≈ d·ln(1/c) + θ·L/d, and optimizing over d gives F ≈ 2√(θ·ln(1/c)·L).
- Behrend is (c, θ) = (1/2, 2), giving 2√(2 ln 2). EHPS is (√(7/24), 2), giving 2√(ln(24/7)). Both match the published constants exactly.

**3. θ = 2 is rigid for power-type potentials (own derivation) [HEURISTIC].**
- For F(x) = Σ|x_i|^p on digits up to b, the midpoint defect for |x−z| ≥ 1 is about b^(p−2), while the range is about d·b^p.
- Slices must be narrower than the defect, so the number of slices is about d·b^p/b^(p−2) = d·b², whatever p is.
- An ANOVA (Hoeffding) argument extends this to *any* potential with Hessian ≥ I on a box of side m. The conditional means E[F | u_i] are 1-dimensional functions with second derivative ≥ 1, so Var(F) ≥ Σ_i Var(E[F | u_i]) ≥ c·d·m⁴, and the value spread is at least about √d·m².
- So convex-potential level-set constructions cannot change the √L shape. They can only improve c.

**4. The torus-slice wall (I-07; own derivation) [HEURISTIC].**
- EHPS's building block gives the integer constant and the F_p^n exponent (cp)^n at the same time, for every prime p and n large relative to p.
- If every admissible block transfers the same way (to be checked against their Theorem 1.3), then Ellenberg–Gijswijt forces c ≤ lim J(p) ≈ 0.841. EHPS round this to about 0.85, and the precise 0.8414 is from memory.
- Hence C ≥ 2√(2·ln(1/0.8414)) ≈ 1.175 (or ≈ 1.140 with c = 0.85) for all such constructions. Polynomial-method upper bounds in vector spaces thus constrain integer *lower-bound* methods.

**5. The diagonal model is solved at the shape level (I-08; own derivation, combining the classical construction, EHPS Theorem 1.3 and Ellenberg–Gijswijt).** Take G = ℤ_p^n with ln p = α·n, so ln|G| = α·n².
- **Lower bound (classical):** keep digits < p/2 and intersect with a sphere. This is 3-AP-free in F_p^n because there are no carries. Its density is about 2^(−n)·4/(n·p²), so F ≈ (ln 2 + 2α)·n, i.e. F/√(ln|G|) ≈ (ln 2 + 2α)/√α. This is minimized at α = (ln 2)/2, giving exactly **2√(2 ln 2) = Behrend's constant**.
- **Lower bound with EHPS's block:** (ln(1/0.540) + 2α)/√α ≈ (0.616 + 2α)/√α, minimized at α ≈ 0.308, giving exactly **2√(ln(24/7)) ≈ 2.2200 = EHPS's integer constant**.
- **Upper bound (Ellenberg–Gijswijt), valid for all n:** F ≥ n·ln(1/J(p)) − O(1) ≥ 0.17n for large p, i.e. F/√(ln|G|) ≥ 0.17/√α, which is ≈ 0.29 at the optimal α.
- **Conclusion:** r_3(G)/|G| = exp(−Θ(√ln|G|)) for this family. At the shape level, the problem is solved for diagonal vector spaces.
- **Heuristic (and a restatement):** "the integers behave like diagonal vector spaces" would mean Behrend-sharpness. The obstruction is exactly that no Ellenberg–Gijswijt-type bound exists for cyclic groups, which have carries. [The F_p^n statement: PROVEN by combination, modulo the multiplicative constant in Ellenberg–Gijswijt and the regime of validity of EHPS Theorem 1.3; the transfer to ℤ: HEURISTIC]

**6. Profile of a counterexample to Behrend-sharpness, a "super-Behrend" set with F(N) = o(√L) [SPECULATION].** It must:
- (P1) not transfer to diagonal vector spaces, so it must use cyclic carries constructively;
- (P2) not be a level set of a strongly convex potential on a digit box or torus (point 3);
- (P3) not be a model set whose window is a convex-potential slice (I-44);
- (P4) be spread with respect to low-rank Bohr sets at many scales, with Kelley–Meka/Raghavan increments that are extremely inefficient. If the truth is L^β, the per-doubling cost must grow like (ln 1/δ)^(1/β − 2) (I-05 bookkeeping);
- (P5) be shape-incompatible with Behrend's own dimension trade-off. A set of "effective dimension" d ≈ L^β would need b = exp(L^(1−β)), and any level-set loss b^θ would dominate. So a super-Behrend set must be non-slice, non-potential and "dimension-free";
- (P6) force at least 2^(N·exp(−o(√L))) 3-AP-free subsets, which bears on containers (BLS).

No known structure in additive combinatorics has these properties. This is the strongest available argument that the valley is "uncanny", i.e. empty. [HEURISTIC]

**7. Proof-side profile (I-05 bookkeeping; own derivation) [HEURISTIC].**
- Model a density-increment proof as s ≈ log_2(1/δ) doublings. Each doubling adds Δr to the Bohr rank and multiplies the radius by ρ.
- The final Bohr set is non-trivial only if L ≳ s²·Δr·ln(1/ρ) = (ln 1/δ)²·Δr·ln(1/ρ).
- So e = 2 needs Δr·ln(1/ρ) = O(1) per doubling. Behrend sets themselves have this profile: rank about √L and radius about e^(−√L) over about √L doublings.
- Raghavan's e ≈ 6 corresponds, in this crude model, to Δr·ln(1/ρ) ≈ (ln 1/δ)^4. The real proofs use (1+c)-factor increments and finer Bohr-set size estimates, so this is bookkeeping, not a theorem.

**8. Numerical vacuity of the valley at "physical" N (own derivation; c unspecified, so illustrative).**
- At N = 10^100 (L ≈ 230.3), Behrend's main term is ≈ 3·10^(−16) and EHPS's is ≈ 2·10^(−15).
- Raghavan's bound is exp(−c·2.476/5.44) = exp(−0.455c). With c ≤ 1 that is ≥ 0.63, i.e. no information at all.
- At every N humans can write down, the valley spans essentially all densities between about 10^(−15) and 1.

### Gaps
- I did not check whether EHPS Theorem 1.3 holds for arbitrary admissible blocks with the same c. If it does not, the wall in point 4 is weaker.
- The precise lim J(p) ≈ 0.8414 is recalled, not fetched. EHPS only say about 0.85.
- I did not check whether the diagonal-model observation (point 5) is already in the literature.
- The KM, BS and Raghavan per-step costs are not extracted from the papers, so point 7 is a toy model.

---

## Q5. Self-reference and recursion: self-similar constructions, recursive inequalities, the problem as a fixed point of its own methods, and metacognition about how humans and AIs approach it

### Takeaway
The problem is self-referential in a *one-sided* way.
- **Lower bounds tensorize:** r_3(2MN) ≥ r_3(M)·r_3(N).
- **Upper bounds do not:** density-increment proofs are fixed-point iterations of "find structure, restrict, repeat", and their per-step cost sets the exponent (1/12 → 1/11 → 1/9 → 1/6, Feb 2023 to Mar 2026).

Self-similar constructions (Cantor and Stanley sets) are polynomially sparse. The optimal known constructions are holistic: one sphere or torus slice spans all scales. Metacognitively:
- the 78-year plateau in Behrend's constant was broken by a 2-dimensional geometric optimization that a systematic computer sweep plausibly could have found;
- normalization and version drift are the dominant failure modes for AI agents on this topic, including in this session.

### Cited Findings
- **Iteration as the engine of the last improvement:** Raghavan's exponent 1/6 comes from *iterating* Kelley–Meka's sifting step ([arXiv 2603.27045](https://arxiv.org/abs/2603.27045)). Bloom–Sisask's 1/9 came from changing how almost-periodicity is applied ([arXiv 2309.02353](https://arxiv.org/abs/2309.02353)). [PROVEN]
- **Self-similar greedy sets:** Stanley sequences have Type 1, self-similar growth n^(log_2 3), or conjecturally chaotic Type 2 growth n²/log n; neither type has been proven for the "chaotic" examples ([arXiv 1408.4710](https://arxiv.org/abs/1408.4710)). [PROVEN/HEURISTIC as stated in Q2]
- **The 1946 → 2024 constant plateau:** EHPS describe their result as the first improvement beyond lower-order factors and call their 2D block somewhat ad hoc ([arXiv 2406.12290](https://arxiv.org/abs/2406.12290)). Kalai's blog headline welcomed Kelley–Meka as giving Behrend-type bounds ([Combinatorics and more, via tagteam](https://tagteam.harvard.edu/hub_feeds/3915/feed_items/7060493/content)). The blog post "Pushing Behrend Around II" reports the 2.667 constant ([tagteam](https://tagteam.harvard.edu/hub_feeds/3915/feed_items/12085989/content)).
- **Expert self-assessment:** forum reactions marking the problem "Looks difficult" include TerenceTao, msawhney, TFBloom and jleng01 ([forum](https://www.erdosproblems.com/forum/thread/142)).
- **The formal object has no "explicitness" predicate:** `answer` is a free `sorry` def ([raw Lean file](https://raw.githubusercontent.com/google-deepmind/formal-conjectures/main/FormalConjectures/ErdosProblems/142.lean)).

### Inferences
**Product construction (own derivation, standard trick).**
- Let A ⊆ [0,M) and B ⊆ [0,N) be 3-AP-free, and set C = {a + 2M·b}.
- If two sums of C agree, the "low digits" a₁ + a₃ − 2a₂ lie in (−2M, 2M) and are divisible by 2M, so they vanish. So C is 3-AP-free in [0, 2MN).
- This gives r_3(2MN) ≥ r_3(M)·r_3(N), i.e. F(2MN) ≤ F(M) + F(N) + ln 2: the deficit is subadditive on the log scale.
- That is consistent with F ≈ C√L, since √(a+b) ≤ √a + √b. The reverse inequality, F(N²) ≥ (√2 − o(1))·F(N) (a "renormalization lower bound"), would be *equivalent* to Behrend-sharpness: a scale-free recursive certificate of the kind Q2 says LP/SDP cannot provide.

**Behrend sets are scale-specific (own derivation).** Restricting an optimal Behrend set for N to a sub-block of √N (half the digits) gives deficit ≈ (3/√2)·√(L·ln 2) ≈ 2.121·√(L·ln 2). The optimum at that scale is 2·√(L·ln 2), so extremal sets are not self-similar across scales. That fits the one-sidedness above: you can glue small extremal sets into large good ones, but large extremal sets do not decompose into small extremal ones.

**The problem as a fixed point of its own methods.** Define the method map M: (Δr, ρ) ↦ e (Q4 point 7).
- Each paper so far improved the per-step costs, giving e = 12 → 11 → 9 → ≈6.
- Behrend's structure is the fixed point e = 2 (cost O(1) per doubling).
- So "solve Erdős #142 at the shape level" becomes "find an increment lemma whose per-doubling cost is bounded". That is a statement about the method, testable on Behrend sets themselves (I-05).

**Recursion inside the definition.** r_k is defined through k-APs. Szemerédi-type proofs induct on k, or on the degree in the Gowers hierarchy, and Rankin's constructions recurse on ℓ = ⌈log_2 k⌉ (k-AP-freeness via 3-AP-free sets of quadratic-form values, iterated). The r_k/r_{k+1} ratio question is the recursion's "step" question. Under Rankin-sharpness the exponent changes only when ℓ jumps, at k = 2^ℓ → 2^ℓ + 1 (I-40). [HEURISTIC]

**Metacognition about humans.**
- (a) Anchoring: the sphere was treated as canonical for 78 years.
- (b) Prestige of the asymptotic: the $10000 label pushes effort toward exponents rather than the formula; the rational strategy is intermediate falsifiable targets.
- (c) Specialization: upper-bound and lower-bound experts rarely export constraints to each other, as I-07 shows.

**Metacognition about AIs, observed in this very session.**
- Exponent-version drift: KM's exponent appears as 1/12 and as 1/11, and Raghavan's v1 text reportedly mentions 1/9 while the abstract says 1/6.
- Constant-normalization drift: 2.667 (base 2), ≈ 2.218/2.220 (natural), 2√2 versus 2√(2 ln 2), and a garbled "2/√log(24/7)" in a search summary.
- Recency blindness: the task brief still says "1/9" although 1/6 dates from March 2026.
- Mitigations: a mandatory normalization table, version-pinned citations, and a falsifier attached to every "insight".

**Recursive self-awareness of this dossier.**
- This catalogue is itself a divergent search with an LLM prior. Its failure mode is plausible but empty reformulations (several ideas below are explicitly *restatements*, e.g. I-19).
- I flagged each, because a restatement is only valuable if it suggests a testable lemma.

**Corecursive deduplication.** The 52 ideas collapse into six attractors:
- **(A) Geometry of constructions:** I-06, I-07, I-11, I-12, I-13, I-44, I-45, I-49, I-50.
- **(B) Group-model transfer and carries:** I-08, I-09, I-10, I-28, I-48.
- **(C) Method fixed points:** I-04, I-05, I-18, I-19, I-20.
- **(D) Regime change:** I-35 to I-39.
- **(E) Alternative functionals:** I-14, I-15, I-30, I-41, I-46.
- **(F) Portals:** I-21 to I-27, I-29.

Meta-ideas (I-01 to I-03, I-16, I-17, I-50 to I-52) stand apart. Ideas in the same attractor share their tests; run one test per attractor first.

### Gaps
- I did not trace the exact recursion in Raghavan's "iterated sifting" (paper body not read).
- I found no literature on renormalization-group or reverse-subadditivity formulations of r_3.

---

## Q6. Catalogue of 52 distinct ideas (idea / block busted / grounding / literature status / plausibility / concrete next test)

### Takeaway
The highest-value cheap tests are:
1. A numerical optimization of the EHPS 2D or 3D building block (I-06). The authors say 7/24 is probably improvable, and a gain improves the record constant for r_3 *and*, via inheritance, for r_4.
2. A one-page proof of Behrend-shape in diagonal vector spaces (I-08 and I-09).
3. A proof-inspection check of the torus-slice wall (I-07).
4. A random-greedy simulation linking Stanley Type 2 growth to √(N log N) (I-15).
5. A check that k ≫ log N gives r_k ~ N (I-36), essentially done in Q3.

"Plausibility" below means the probability that the idea yields a correct and useful result, not a proof of Erdős #142.

### Cited Findings
Grounding sources for the catalogue are cited inline in Q1 to Q5. No new sources are introduced here, and each entry points back to them.

### Inferences
Each entry gives: **Idea**. *Block / method.* Grounding. *Status.* *Plausibility.* **Test / falsifier.**

**I-01. Does an asymptotic exist at all? (the question of the forum user jleng01; inferred name redacted 2026-11-30)**
- *Block:* perceptual/intellectual (assumes regular variation). *Method:* inversion.
- *Grounding:* forum comment of 09 Aug 2026; subadditivity and the product construction (Q5).
- *Status:* posed and unanswered; framing novel as far as I can tell. *Plausibility:* medium that the strict r_3 ~ G(N) version is unreachable; low that non-existence can be proved.
- **Test:** compute optimized Behrend/EHPS densities with integral (d, b) and actual lattice-point counts on spheres. Check whether "construction density/exp(−C√L)" oscillates (log-periodically) beyond o(1) in the exponent.

**I-02. Precision ladder**
- Four levels of "asymptotic formula":
  1. ratio r_3 ~ G, which requires knowing F(N) to an *additive o(1)*: absurd precision for a quantity ≈ 2.2·√ln N;
  2. ln r_3 ~ ln N, which is *already known and trivial* (r_3 = N^(1−o(1)));
  3. F ~ G, the deficit asymptotic, open;
  4. ln F ~ β ln L (shape), open with β ∈ [1/6, 1/2].
- *Block:* intellectual (vague goal).
- *Status:* own synthesis; levels 2 to 4 are standard. *Plausibility:* high as clarification.
- **Test:** write each level as a Lean statement with an explicit target function (cross-link 08a and 10).

**I-03. The Lean loophole**
- `erdos_142` asserts r k ~ answer k with `answer := sorry`. Replacing the sorry with r k proves it by reflexivity; "explicit" is not formalized.
- The main theorem quantifies over all k, including the degenerate k ≤ 2, and the variant named `lower` states an *upper* bound.
- *Block:* expressive. *Status:* observation from the file; possibly known as a generic issue for open "question" problems in the repo. *Plausibility:* high (it is a real hole).
- **Test:** propose an explicitness discipline (e.g. elementary closed forms, or a stated rate) to the repo maintainers. Scope 10 should report it; no edits from here.

**I-04. Cost exponent as a fixed point**
- Restate #142 at the shape level as finding e*, with e* ∈ [2, ≈6] in 2026. The method sequence 12 → 11 → 9 → 6 is a convergence process.
- *Block:* intellectual. *Status:* exponent tracking is standard; the fixed-point framing is novel as far as I can tell. *Plausibility:* high as bookkeeping; low that pure iteration reaches 2.
- **Test:** tabulate per-step rank and radius costs in KM, BS and Raghavan and fit the toy model in Q4 point 7.

**I-05. A Behrend-sharp increment lemma**
- e = 2 needs every density doubling to cost O(1) Bohr rank and O(1) in ln(1/radius).
- *Block:* intellectual. *Status:* novel framing as far as I can tell. *Plausibility:* low (the lemma may be false).
- **Falsifier:** for explicit Behrend and EHPS sets with N from 10^6 to 10^9, compute the best density increment on Bohr sets of rank r. If doubling the density needs rank growing with ln(1/δ) *for the extremal sets themselves*, the lemma is false.

**I-06. The "EHPS capacity"**
- Maximize μ(T)^(1/d) over T ⊂ 𝕋^d carrying f with f(x)+f(z) ≥ 2f(y) + |x−z|² whenever x+z ≡ 2y. Then c_∞ = sup_d c_d and C = 2√(2 ln(1/c_∞)).
- *Block:* perceptual (spheres), cultural (computation is useless). *Grounding:* EHPS (7/24 ad hoc, probably improvable).
- *Status:* partially known; a systematic search is novel as far as I can tell. *Plausibility:* high for small constant gains.
- **Test:**
  - discretize T on a grid in 𝕋² and 𝕋³, with f piecewise quadratic;
  - turn the constraints into an LP/QP on candidate triples;
  - alternatively use evolutionary or LLM-guided program search (FunSearch/AlphaEvolve style).
- **Falsifier:** a dual certificate proving c_2 = √(7/24).

**I-07. The torus-slice wall**
- If the same block gives (cp)^n in F_p^n, Ellenberg–Gijswijt forces c ≤ ≈ 0.841, hence C ≥ ≈ 1.175 (natural) for this whole method family.
- *Block:* cultural (separate crafts). *Status:* novel inference as far as I can tell. *Plausibility:* high that a wall exists; medium for its exact value.
- **Test:** check that EHPS Theorem 1.3's proof accepts arbitrary admissible (T, f) and uniform c across p; recompute with the exact lim J(p).

**I-08. Behrend shape is provable in diagonal vector spaces**
- In ℤ_p^n with ln p ≍ n, r_3/|G| = exp(−Θ(√ln|G|)) (Q4 point 5).
- *Block:* perceptual (wrong finite model). *Status:* the combination is mine; it may be folklore, and I did not search for it. *Plausibility:* high for the vector-space statement; medium to low as an integer heuristic.
- **Test:** write the proof carefully, with the Ellenberg–Gijswijt multiplicative constant and the uniformity of J(p) ≤ 0.85 for p ≥ p₀. Then compare with what is provable for cyclic ℤ_{p^n} in the same regime.

**I-09. Integer constants equal diagonal constants**
- Optimizing ln p/n reproduces Behrend's 2√(2 ln 2) and EHPS's 2√(ln(24/7)) exactly (Q4 point 5). Integer constructions are diagonal-group constructions in disguise.
- *Block:* perceptual. *Status:* novel observation as far as I can tell. *Plausibility:* high (it is a computation).
- **Test:** check Elkin's and Green–Wolf's lower-order terms against the diagonal family's lower-order terms.

**I-10. Carries are the crux**
- Interpolate between vector spaces and cyclic groups through ℤ_{p^k}^n. The polynomial method reaches ℤ_4^n (Croot–Lev–Pach [CONSENSUS]).
- Behrend-sharpness amounts to a "polynomial method with carries" at the diagonal scale. [HEURISTIC restatement]
- *Block:* perceptual. *Status:* partially known. *Plausibility:* medium as a research direction.
- **Test:** find the bounds in the literature for r_3(ℤ_{p^k}^n), and how the power saving degrades with k. Numerically, compare r_3(ℤ_{p²}) with r_3(F_p²) by ILP for p ≤ 50, to see whether carries help 3-AP-free sets.

**I-11. The convexity wall**
- θ = 2 is rigid: by the power-type and ANOVA arguments, a level set of any strongly convex potential cannot beat the √L shape.
- *Block:* perceptual (convexity is the only mechanism). *Status:* novel heuristic with a partial proof. *Plausibility:* medium.
- **Test:** formalize "convex-slice constructions" and prove a barrier theorem: every such set has density ≤ exp(−c√L). This would be the construction-side analogue of a "natural proofs" barrier.

**I-12. Profile of a super-Behrend set**
- The properties P1 to P6 in Q4 point 6.
- *Block:* emotional (fear of considering a counterexample). *Status:* novel. *Plausibility:* low that such sets exist [SPECULATION].
- **Test:** evolutionary or ILP search in ℤ_N for N from 10^4 to 10^6 for 3-AP-free sets whose growth across decades beats fitted Behrend-type growth. Then check P2 and P3 on the winners. Caveat: finite-N comparisons are weak (I-17).

**I-13. Non-convex mechanisms to try**
- Candidates:
  - potentials with plateaus;
  - "parity-twisted" potentials, i.e. digit-dependent sign changes compatible with midpoint equations modulo carries;
  - intersections of slices of *different* tori with *different* random embeddings.
- *Block:* perceptual. *Status:* novel. *Plausibility:* low.
- **Test:** small-N exhaustive comparison against OEIS optimal sets for N ≤ 211. Does any optimal set fail to be a "convex slice" in some embedding?

**I-14. Lattice-gas entropy curve**
- Estimate S(m) = ln #{3-AP-free m-subsets of [N]} by Wang–Landau or parallel-tempering Monte Carlo for N from 500 to 5000, and look for a condensation kink between m ≈ √N and m ≈ r_3(N).
- *Block:* expressive (no physics language). *Grounding:* BLS. *Status:* counting partially known; the physics framing is novel as far as I can tell. *Plausibility:* medium for qualitative insight.
- **Test:** compare with exact counts for N ≤ 60 obtained by backtracking.

**I-15. The price of being online**
- The random-greedy 3-AP-free set has size about √(N log N), while offline reaches N^(1−o(1)). This matches Stanley Type-2 growth a_n ~ n²/log n.
- *Block:* intellectual (max as the only functional). *Status:* partially known (Odlyzko–Stanley heuristic); the explicit link is plausibly folklore. *Plausibility:* high for numerics.
- **Test:** simulate random greedy up to N = 10^7 and fit |A|/√(N ln N). Compare the trajectory of S(0,4).

**I-16. Proof complexity of the exact values**
- Generate DRAT/LRAT UNSAT proofs for "a 3-AP-free set of size r_3(N)+1 exists" and track proof-size growth.
- *Block:* cultural. *Grounding:* OEIS b-file up to 211; the 2026 Ergezer method is listed but unverified. *Status:* SAT on van der Waerden numbers is known; this exact use is novel as far as I can tell. *Plausibility:* medium for extending the table, low for asymptotic insight.
- **Test:** CaDiCaL or Kissat with symmetry breaking for N from 212 to 230.

**I-17. The computational illusion, quantified**
- At N = 77, r_3 = 22 (density 0.286). Behrend's main term predicts 0.0074 (a factor of about 39 too small) and EHPS's 0.0098.
- For N from 100 to 211, √L only moves from 2.146 to 2.313. No dataset can separate √L, ln L and L^(1/6) forms.
- *Block:* cultural (overtrusting data). *Status:* own computation. *Plausibility:* high.
- **Test:** fit the three models to the b-file and compare AIC. I expect them to be indistinguishable.

**I-18. Finite windows cannot prove o(N)**
- Subadditivity gives δ(N) ≤ r_3(m)/m + O(m/N), so asymptotic proofs need scale-free (recursive) certificates.
- *Block:* intellectual. *Status:* folklore. *Plausibility:* high.
- **Test:** use the b-file to give the best explicit upper bounds for N ≤ 10^5. That is a useful table for other agents.

**I-19. Renormalization view**
- F(2MN) ≤ F(M) + F(N) + ln 2 is proved. A reverse inequality F(N²) ≥ (√2 − o(1))·F(N) would be equivalent to Behrend-sharpness.
- *Block:* expressive. *Status:* a restatement (flagged). *Plausibility:* low as a route, unless it yields a "dimension-doubling lemma".
- **Test:** check that the inequality holds in the diagonal model (where the truth is known) and look for its proof mechanism there.

**I-20. Kelley–Meka in Rényi-entropy language**
- Rewrite sifting and Hölder lifting as inequalities between Rényi entropies of order about ln(1/δ), then try Shannon-entropy submodularity in the PFR style.
- *Block:* intellectual (method monoculture). *Grounding:* KM slides use min-entropy; no Shannon-entropy Roth proof was found. *Status:* partially known. *Plausibility:* medium for a new proof, low for better bounds.
- **Test:** rewrite one KM lemma entropically and check whether the losses shrink.

**I-21. SDPs over triples**
- A Schrijver-style triple SDP or hypergraph theta function for ℤ_N.
- *Block:* cultural (codes and additive combinatorics kept apart). *Status:* novel for r_3(ℤ_N) as far as I can tell. *Plausibility:* low for asymptotics; medium for sharp small-N bounds.
- **Test:** compute the bound for N ≤ 60 and compare with exact values.

**I-22. Combinatorial degenerations for 3-APs**
- Search for finite degeneration certificates for x+z = 2y in ℤ_m^n or F_p^n that beat EHPS's c = 0.54.
- *Block:* cultural. *Grounding:* Christandl–Fawzi–Ta–Zuiddam (corners in F_2^n, 3.39^n); Hametner–Solymosi (equations in [N], Sep 2026). *Status:* the method is known; its application to 3-APs is novel as far as I can tell. *Plausibility:* medium to low.
- **Falsifier:** the asymptotic-spectrum (quantum functional) upper bounds for the 3-AP tensor would cap any degeneration gain. Compute them for F_p^n.

**I-23. A protocol portal for 3-APs**
- Find a 3-player NOF "midpoint" problem whose one-message classes are 3-AP-free, the analogue of Linial–Shraibman's corner lemma, and design better protocols to get bigger 3-AP-free sets.
- *Block:* cultural. *Grounding:* LS 2021 and Green 2021 (corners constants ≈ 2.402 and ≈ 1.822, base-2 normalization, versus 2√2). *Status:* novel for 3-APs as far as I can tell. *Plausibility:* medium (EHPS already got 2.667; corners are easier).
- **Test:** formulate the problem; check whether known protocols give Behrend or EHPS constants.

**I-24. The popular-difference boundary sits at the Rankin step**
- Popular differences hold for k = 3, 4 and fail for k ≥ 5 (Ruzsa's modified Behrend). Rankin's ℓ = ⌈log_2 k⌉ jumps from 2 to 3 exactly at k = 5.
- *Block:* perceptual (treating the facts as unrelated). *Status:* the coincidence is mine; any causal link is SPECULATION. *Plausibility:* medium.
- **Test:** check whether Ruzsa's construction is "quadratic-form values in a 3-AP-free set" (Rankin's recursion), and whether anything changes again at k = 9 (ℓ = 4).

**I-25. Gowers profile of extremal sets**
- Measure ‖1_A − δ‖_{U²} and ‖·‖_{U³} for Behrend, EHPS and OEIS-optimal sets.
- *Block:* expressive. *Status:* folklore that Behrend sets are quadratically structured. *Plausibility:* medium.
- **Test:** numerics on ℤ_N for N from 10^5 to 10^6.

**I-26. A continuous Erdős #142 (critical gauge)**
- Find the largest gauge h such that a compact 3-AP-free E ⊂ ℝ has H^h(E) > 0.
- *Block:* perceptual (discrete only). *Grounding:* Keleti; Shmerkin (Behrend-translate Salem sets); Fraser–Shmerkin–Yavicoli. *Status:* novel as far as I can tell. *Plausibility:* medium.
- **Test:** compute the gauge achieved by Shmerkin's construction with EHPS sets as seeds, and check whether any integer upper bound transfers. I expect it does not directly.

**I-27. Adelic hybrids**
- Impose sphere or slice conditions on digit vectors in two or more bases at once.
- *Block:* perceptual. *Status:* novel. *Plausibility:* low.
- **Test:** numerics up to N = 10^7 against single-base Behrend.

**I-28. Even the function-field analogue lacks a formula**
- F_q[t] at degree < n is F_q^n, and the cap-set capacity is in [2.2202, 2.756].
- *Block:* emotional (expecting the analogue to be easy). *Status:* known. *Plausibility:* n/a.
- **Test:** verify X-evolve's 2.2203 claim independently (scope 05 or 06).

**I-29. The most independent near-Steiner system**
- The ℤ_N 3-AP hypergraph has α = N^(1−o(1)), against about √(N log N) for generic hypergraphs and N^0.72 to N^0.92 for F_3^n lines.
- *Block:* intellectual (generic tools). *Status:* partially known (the STS figure is UNVERIFIED). *Plausibility:* high as a diagnostic.
- **Test:** ILP α for random hypergraphs with ℤ_N's degree and codegree profile, N ≤ 150.

**I-30. Supersaturation lives in the same valley**
- m(α) ∈ [exp(−C(ln 1/α)^(6+o(1))), α^(c·ln 1/α)].
- *Block:* intellectual. *Status:* the Behrend side is consensus; the KM side is my derivation. *Plausibility:* high.
- **Test:** derive explicit Varnavides constants from Raghavan's theorem.

**I-31. The interval is the worst host**
- Komlós–Sulyok–Szemerédi and Semchankau: every n-set contains a k-AP-free subset comparable to r_k(n). The most structured host is the hardest.
- *Block:* perceptual. *Status:* known; constants UNVERIFIED. *Plausibility:* n/a.
- **Test:** read KSS 1975 and Semchankau for the exact inequality; run ILP over random 50-element hosts against r_3(50).

**I-32. Sharp transference to sparse hosts**
- Is r_3(S_p) ~ p·r_3(N) for random S_p, and its analogue for the primes?
- *Block:* perceptual. *Status:* o(pN) is known [CONSENSUS]; the sharp form is UNVERIFIED and possibly open. *Plausibility:* medium.
- **Test:** literature check (containers, Schacht); numerics with N = 10^4 and p = N^(−0.4).

**I-33. Multiplicative hosts defeat Roth**
- S-units have positive-density 3-AP-free subsets (S-unit equation x + y = 2). Example 3-APs for S = {2,3}: (1,2,3), (2,3,4), (2,9,16).
- *Block:* perceptual. *Status:* my inference from Evertse's theorem [CONSENSUS]; probably folklore. *Plausibility:* high.
- **Test:** exact ILP for {2^a·3^b ≤ 10^12} (about 500 elements); track relative density as the smoothness bound y grows, to locate where Roth takes over.

**I-34. r_3 inside 4-AP-free hosts**
- This connects to r_3/r_4 → 0.
- *Block:* intellectual. *Grounding:* arXiv 1905.08457 (UNVERIFIED content). *Status:* partially known. *Plausibility:* medium.
- **Test:** read that paper; numerically compute relative r_3 inside Rankin-type 4-AP-free sets.

**I-35. Vary "non-trivial"**
- Large gaps give positive density (trivial collapse); the ℤ_N even-N "fake 3-AP" landmine; a "≤ K APs" knob; restricted differences.
- *Block:* expressive. *Status:* mostly known; the even-N landmine is elementary. *Plausibility:* high for definitional hygiene.
- **Test:** check how the OEIS sequences for ℤ_n and the Lean `IsAPOfLengthFree` treat d = 0 and even moduli (scope 10).

**I-36. For k ≫ ln N the asymptotic formula is solved**
- r_k(N) ~ N, with N − r_k ∈ [N/k, (2+o(1))·N·ln N/k].
- *Block:* cultural (k = 3 first). *Status:* first order trivial (own derivation); second order partially known. *Plausibility:* high.
- **Test:** ILP of f(N,k) for N ≤ 200 and k from 5 to 20, to see whether f·k/N grows like ln N or stays bounded.

**I-37. The threshold k_{1/2}(N) = min{k : r_k(N) ≥ N/2}**
- Upper bound (1+o(1))·log_2 N from 2-colourings. From Fox–Hunter, density 1/3 already holds at (4+o(1))·log_2 N/log* N. The lower bound is only iterated-log.
- Is k_{1/2} ≍ log N, or o(log N)?
- *Block:* perceptual. *Status:* the question is novel as far as I can tell; the pieces are known. *Plausibility:* medium.
- **Test:** local search for density-1/2 sets in [10^5] that minimize the longest AP, compared with log_2 N.

**I-38. Square-root scale is almost exact**
- f(n², n) ≥ n + n^(1−o(1)) and f(p², p) ≤ 2p − (√2 − o(1))·√(p/log p): r_k(N) = N − Θ(N/k) there.
- *Block:* cultural. *Grounding:* Korsky 2026. *Status:* known (preprint). *Plausibility:* n/a.
- **Test:** close the factor-2 gap at k = √N, a natural "asymptotic formula" sub-problem: is f(p², p) ~ 2p or ~ p?

**I-39. Nonsense k made sensible**
- k ≤ 2 trivial; negative k as hitting sets; fractional k via Rankin's step ℓ = ⌈log_2 k⌉; complex k as Gaussian/corner patterns {x, x+d, x+id}; k = ∞ collapses.
- *Block:* expressive. *Status:* mixed. *Plausibility:* medium for the fractional-k question ("is the truth stepwise in ⌈log_2 k⌉?").
- **Test:** compare the best-known lower-bound constants across k = 3, …, 8.

**I-40. Rankin steps and Erdős's ratio question; r_4 inherits EHPS**
- If Rankin shapes are sharp, r_k/r_{k+1} → 0 follows "easily" at k = 2^ℓ but is constant-level elsewhere. For example, k = 3 and k = 4 share exponent 1/2.
- Weird corollary: since r_4 ≥ r_3 and Rankin/O'Bryant's k = 4 constant equals Behrend's (recalled, UNVERIFIED), the *best known 4-AP-free sets are now EHPS's 3-AP-free sets*.
- *Block:* intellectual. *Status:* heuristic (scope 04 to verify). *Plausibility:* medium.
- **Test:** check O'Bryant's k = 4 constant; try an EHPS-type block for 4-APs.

**I-41. The W(3;r) portal**
- N/r_3(N) ≤ χ_3(N) ≤ O((N/r_3(N))·ln N), by random translates. Hence ln W(3;r) ∈ [c(ln r)², C(ln r)^(6+o(1))].
- *Block:* cultural. *Status:* the relation is consensus; the exponents come from my derivation using the cited bounds. *Plausibility:* high.
- **Test:** state the precise equivalence so that colouring results (e.g. Fox–Hunter-type) feed back into r_3.

**I-42. A single integer's view: doubling of extremal sets**
- Are near-extremal 3-AP-free sets forced to have near-maximal doubling (about 1/δ)?
- *Block:* expressive. *Status:* partially known (small doubling forces many 3-APs [CONSENSUS]). *Plausibility:* medium.
- **Test:** compute |A+A|/|A| for Cariboni's optimal sets (N ≤ 211) against 1/δ.

**I-43. Fourier space as a frustrated spin system**
- Treat Â as spins with a cubic cancellation constraint.
- *Block:* expressive. *Status:* language novel, content known (log-barrier history). *Plausibility:* low to medium.
- **Test:** check spectral sparsity of optimal sets. Few large coefficients would mean Bohr-set correlation.

**I-44. 3-AP-free model sets (quasicrystal windows)**
- EHPS is a cut-and-project set with a torus window, and Behrend is a digit lattice with a shell window. Optimize general windows W ⊂ 𝕋^n (not product slices) by Monte Carlo.
- *Block:* expressive and perceptual. *Status:* the Bohr-set view is standard; the quasicrystal language is novel as far as I can tell. *Plausibility:* medium.
- **Test:** as I-06, but with non-product windows for n from 4 to 8.

**I-45. Change the convexity modulus**
- Replace |x−z|² in EHPS's inequality with a modulus φ(x−z), e.g. |x−z|^α, which allows wider slices. This could change the effective θ.
- *Block:* perceptual. *Status:* novel; a SPECULATION that it helps (the power-type argument in Q4 point 3 suggests θ = 2 is rigid). *Plausibility:* low to medium.
- **Test:** redo EHPS's slicing computation with a general φ, and check whether θ < 2 is possible in the torus where the mod-1 wrap changes the geometry.

**I-46. Counting asymptotic as the target**
- Is log_2 #{3-AP-free ⊂ [N]} ~ r_3(N)? (Cameron–Erdős; BLS give 2^(O(r_3)).)
- *Block:* intellectual. *Status:* open. *Plausibility:* medium (containers may give 1+o(1)).
- **Test:** exact counts for N ≤ 60 by backtracking, plotting log_2 # / r_3.

**I-47. 3-AP-removal dynamics**
- Iteratively delete elements by local rules (middle terms, random terms) and classify which rules reach Behrend-scale versus Cantor-scale outcomes.
- *Block:* expressive. *Status:* novel. *Plausibility:* low.
- **Test:** simulation up to N = 10^6.

**I-48. The worst group for universal methods**
- Methods valid for all finite groups (now including non-abelian ones, Sabatini 2026) are limited by the worst group of order M. That is at least as large as the diagonal-model or cyclic Behrend densities.
- *Block:* perceptual. *Status:* inference. *Plausibility:* medium.
- **Test:** identify which order-M groups maximize r_3/M; by Q4 point 5, the diagonal ℤ_p^n are candidates.

**I-49. Universality across convex-combination patterns**
- For ax + by = (a+b)z, Behrend and EHPS constants should depend on (a, b) through a simple function.
- *Block:* intellectual. *Status:* partially known. *Plausibility:* medium.
- **Test:** compute the EHPS-type constant for x + 2y = 3z.

**I-50. Retrospective sweep benchmark**
- Could a 2D grid search have found a block with area > 1/4 under EHPS's conditions decades ago? Build it as a benchmark for AI-assisted discovery.
- *Block:* emotional and cultural (anchoring). *Status:* own idea. *Plausibility:* high that the search is feasible.
- **Test:** implement the 2D feasibility check (it overlaps with I-06).

**I-51. Normalization discipline for the multi-model swarm**
- Require every model's notes to carry (base, constant, version), using the table in Q4 point 1.
- *Block:* expressive. *Status:* observed failures this session. *Plausibility:* high.
- **Test:** audit the other dossiers for 1/9 versus 1/6 and 2.667 versus 2.22 (scope 13 and the audit agents).

**I-52. The prize and attention game**
- Because a $10000 prize for an unreachable "formula" is effectively unclaimable, the rational allocation is toward intermediate results. The site notes that Erdős's own valuations ($1000, $5000, $10000) are inconsistent.
- *Block:* emotional. *Status:* observation. *Plausibility:* n/a.
- **Test:** none (cross-link 08b for game theory).

### Gaps
- None of the tests were run in this scope; the computation agents should pick them up.
- Several "novel as far as I can tell" labels rest on a limited search budget (about 30 tool calls).
- The idea count is 52, with duplicates mapped in Q5. If the six attractors are counted as single ideas, there are roughly 25 independent directions.

---

## Gaps, holes and blindspots
- **Verification limits, k ≥ 4:** I did not re-verify the exact Leng–Sah–Sawhney bound for k ≥ 5 or the exact Green–Tao exponent for k = 4 (scope 04).
- **Raghavan 2026:** v3 is a preprint not confirmed as peer-reviewed, and its body was not read. The version discrepancy is unresolved: a search summary says the v1 text states 1/9 in one place while the abstract says 1/6.
- **Raghavan's finite-field claim:** a search summary credits him with a "1/5-type" bound for prime-power fields described as "not new", but Bloom–Sisask's note gives q^(n − c·n^(1/7)). Who first had 1/5 in F_q^n is unknown to me.
- **Unverified exact statements from older papers:** KSS 1975 (Semchankau only reports that KSS proved an inequality of this type); Beck's exact bounds for W*(k); O'Bryant's k ≥ 4 constants (recalled); lim J(p) ≈ 0.8414 in Ellenberg–Gijswijt (recalled; EHPS say about 0.85).
- **Claims recalled from memory, all UNVERIFIED:** Parrilo–Robertson–Saracino SDP work on monochromatic 3-APs; Phelps–Rödl STS independence; Bennett–Bohman random greedy; Davis–Entringer–Graham–Simmons on permutations avoiding monotone APs; Evertse's S-unit theorem; Croot–Lev–Pach for ℤ_4^n; Kohayakawa–Łuczak–Rödl; Conlon–Gowers; Schacht; Berlekamp; the LLL lower bound for W(k;2).
- **Novelty claims rest on short searches:** whether the diagonal-model theorem (I-08), the constant coincidence (I-09) or the torus-slice wall (I-07) are already known; the continuous gauge problem (I-26); 3-AP-free model sets (I-44); and the entropy-curve phase transition (I-14).
- **The I-07 wall assumes a transfer** I did not check: that any admissible EHPS block gives (cp)^n in F_p^n uniformly in p. If the transfer fails, the wall fails.
- **The convexity-wall argument (I-11) is incomplete.** Variance lower bounds on the potential do not by themselves bound the *largest* level set, which could have an atom. Turning it into a theorem needs a definition of "convex-slice construction" that excludes circular cases.
- **The density-increment bookkeeping (Q4 point 7) is a toy model.** Real Bohr-set size estimates ((ρ/d)^d-type) and (1+c)-factor increments could change the implied exponents.
- **No finite-N experiment can test Behrend-sharpness.** I-17 shows lower-order terms dominate for every computable N. Every "test" of the valley is indirect: model groups, structure of constructions, method bookkeeping.
- **Sparse and prime hosts:** the post-Kelley–Meka state of Roth in the primes and sharp transference to random hosts were not searched.
- **Unread new leads:** arXiv 2109.02964 (small k-AP-free subsets), 1905.08457 (4-AP-free hosts), 2610.12032 (polynomial Szemerédi), 2501.01634 (empirical survey II), 2507.05231 (improved triangle-removal construction, probably Behrend/EHPS-related), 2603.09281, 2512.08455 and math/0503367.
- **AI activity:** I did not check whether AlphaEvolve (arXiv 2511.02864) attempted progression-free sets, or whether any 2026 AI system claims results on r_3 (scopes 05 and 10).
- **Lean semantics:** I did not inspect `Set.IsAPOfLengthFree` itself, so how "non-trivial" (d ≠ 0), negative d and k ≤ 2 are encoded is unverified (scope 10).
- **Blindspot of this scope:** divergent ideas favour "reframing" over "hard estimates". A real advance on #142 will almost certainly be a hard estimate (as Raghavan's was). Most ideas here are diagnostics, barriers or side problems, not routes to the $10000.
- **Blindspot of multi-model work:** other models may produce the same "novel" observations independently; nothing here has been cross-checked against their files, and I did not read other models' outputs.
- **Tool limits:** the forum page returned HTTP 403 to WebFetch and was read with Firecrawl. Abstract fetches were limited to short quotes, so all paraphrases of abstracts are mine.

## Contradictions / disputed points
- **Kelley–Meka's original exponent:** 1/12 (KM, as reported by Raghavan 2026 and search summaries) against 1/11 (the v1 abstract of Bloom–Sisask's exposition, arXiv 2302.07211). Most likely resolution: KM 1/12, Bloom–Sisask exposition 1/11, Bloom–Sisask note 1/9. [resolved by version attribution, UNVERIFIED in full text]
- **Raghavan's own versions:** per a search summary, the v1 text shows 1/9 in a theorem statement while the abstract (v3) shows 1/6·(log log N)^(−1). Treat 1/6 as current.
- **EHPS constant:**
  - 2.667 in the base-2 normalization (paper; "Pushing Behrend Around II");
  - ≈ 2.218 in Green's 2026 "100 open problems", as rendered by a search summary that gives the expression as "2/√log(24/7)", which is numerically ≈ 1.80 and cannot be right;
  - my computation in natural normalization: 2√(ln(24/7)) ≈ 2.2200.

  Most likely the survey writes 2√log(24/7) with natural log, ≈ 2.220. The ≈ 2.218 versus 2.2200 difference is either rounding or rendering. [UNVERIFIED; the survey was not opened]
- **Quasipolynomial corners exponent:** 1/178 (a corollary in arXiv 2504.07006) against 1/1200 (as cited by a later paper, per search summary).
- **Cap-set capacity baseline before FunSearch:** 2.2180 (X-evolve paper) against about 2.217 (Edel 2002, on a FunSearch talk slide). These are probably different historical baselines, not a real conflict.
- **Reaction lists:** the task brief names four "Looks difficult" reactors (Tao, Sawhney, Bloom, [name] for the forum user jleng01; inferred name redacted 2026-11-30). The live page lists nine, and two users marked both "Looks difficult" and "Looks tractable".
- **Prize amounts:** $1000 [Er97c], $10000 [Er81] and $5000 for the weaker #3. The site itself calls the $1000 odd.
- **Lean naming:** the variant called `lower` states an upper bound (o(N/log N)), and the main theorem includes the degenerate k ≤ 2.
- **"Uncanny valley" in the task brief:** the brief places the valley between L^(1/9) and L^(1/2). Since March 2026 the upper end is L^(1/6)/ln L (Raghavan, preprint).

## Weird, opposite and distorted angles in this scope
- **The trivial log-asymptotic:** ln r_3(N) ~ ln N is already a true asymptotic formula, by Behrend (I-02).
- **Erdős's strict formula is absurdly precise:** it needs F(N) to within an additive o(1), for a quantity about 2.2·√ln N (I-02).
- **The Lean statement can be "proved" by reflexivity** (I-03).
- **For k ≫ ln N the asymptotic formula is r_k ~ N, essentially for free** (I-36).
- **Dense k-AP-free sets with sub-logarithmic k:** density 1/3 with k = O(log N/log* N) (Fox–Hunter 2026, I-37).
- **The best known 4-AP-free sets are (probably) EHPS's 3-AP-free sets** (I-40; unverified constant).
- **Roth fails in multiplicative hosts:** S-units have positive-density 3-AP-free subsets, e.g. {2,3}-smooth numbers contain the 3-AP (2,9,16) (I-33).
- **The 3-AP hypergraph of the integers is the most independent near-Steiner system;** the difficulty is arithmetic, not combinatorial (I-29).
- **Chaotic Stanley sequences grow exactly at the random-greedy scale √(x log x)** (I-15).
- **The Behrend shape is a theorem in diagonal vector spaces,** and Behrend's and EHPS's integer constants fall out of optimizing ln p/n (I-08, I-09).
- **A polynomial-method upper bound in F_p^n caps integer lower-bound constructions** (I-07).
- **At N = 10^100 the proven upper bound on density is essentially 1** (for c ≤ 1) while the lower bound is about 10^(−15). The valley spans almost every density at every N humans can write (Q4 point 8).
- **Behrend sets are ancestors of fractal counterexamples:** Shmerkin's full-dimensional Salem sets come from Behrend translates (I-26).
- **Fake 3-APs in ℤ_N for even N:** x, x+N/2, x (I-35).
- **Popular differences fail at exactly the k where Rankin's exponent first jumps** (k = 5) (I-24).
- **"Complex k" is a corner or isosceles right triangle; "negative k" is a hitting set; "k = ∞" collapses** (I-39).
- **The only forum comment questions whether the problem is well-posed** (I-01).

## Leads not followed (and why)
- **Raghavan 2026 full text:** needed to extract per-step costs for I-04 and I-05. Not done because of the tool-call budget.
- **EHPS full proof of Theorem 1.3:** needed to confirm the transfer assumption in I-07. Same budget reason.
- **Green's "100 open problems" (2026 PDF):** would give exact problem numbers and the EHPS constant rendering. A PDF fetch was not attempted, for budget reasons.
- **Hametner–Solymosi body:** whether combinatorial degenerations can say anything about x+z = 2y (I-22). Same budget reason.
- **arXiv 2507.05231** ("An improved construction for the triangle removal lemma", 2025): likely transfers EHPS-type ideas to removal lemmas, which bears on I-30. Seen only as a title.
- **arXiv 1905.08457, 2109.02964, 2610.12032, 2501.01634, math/0503367, 1711.05624, 1711.04183** (titles seen in search results): relevant to I-34, I-14/I-46, I-35, I-16, I-24 and I-32. Not read, for budget reasons.
- **OEIS-listed 2026 Ergezer paper on r_3(N):** not located (scope 05).
- **Kelley–Lovett–Meka NOF separations (2023/24):** a TCS origin story relevant to I-23. Not fetched.
- **Fourier-dimension 3-AP results in F_q^∞** ([Ann. Fenn. Math.](https://afm.journal.fi/article/download/110939/65195/205086)): relevant to I-26. Not read.
- **Green's superpolynomial W(3,k) lower bounds** ([Forum Math. Pi](https://resolve.cambridge.org/core/services/aop-cambridge-core/content/view/F246CDC97F244D9F996C1887CA0ECDA6/S2050508622000129a.pdf/new-lower-bounds-for-van-der-waerden-numbers.pdf)): random quadric constructions, another case where "spheres" were replaced. Not read in detail; it belongs to scopes 03 and 07.
- **Bloom–Sisask 2020 log-barrier paper and Sanders 2011 details:** treated as background (scope 02).
- **Exact small-N experiments:** all tests in Q6 are left to the computation agents, since I have no remit to run them here. The Python note (use py -3.12) is relevant to them.
