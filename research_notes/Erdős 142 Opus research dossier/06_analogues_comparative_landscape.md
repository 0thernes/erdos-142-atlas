# 06 — Analogues and the comparative landscape for r_k(N) (Erdős #142)

Scope: analogues of r_k(N) and the problems they are compared with: cap sets and F_p^n, Z/NZ, Z_4^n and general finite abelian groups, function fields F_q[t], corners and multidimensional Szemerédi, polynomial Szemerédi, Sárközy–Furstenberg, and a contrast class that does have asymptotic formulas (Sidon, Golomb, B_h, sum-free). The goal is a map of where the analogous extremal function's asymptotics are known and which structural features explain the differences: product structure with Fekete-type supermultiplicativity, the polynomial method, and archimedean order with strictly convex spheres. Each feature is contrasted with r_k(N) on [N] = {1,…,N}.

Notes written 2026-11-29. Epistemic tags: [PROVEN] (with citation), [CONSENSUS], [HEURISTIC], [SPECULATION], [UNVERIFIED]. "Derived here" marks an elementary argument written out in these notes, with no external source. Read the proof before relying on it.

How the sources were checked, and caveats:
- arXiv abstract pages were read through WebFetch.
- PDFs (Peluse's survey, Ben Green's open-problem list) were read through Firecrawl's PDF parser in query mode, so I saw targeted extractions, not full text.
- Terence Tao's crowd-sourced "optimization constants" repository was cloned from GitHub (main branch, 2026-11-29) and read directly.
- For the OpenAI "Quasipolynomial Bounds for Arithmetic Progressions" manuscript I read its LaTeX source (main.tex, the introduction, the bibliography) on GitHub.
- No local PDF tool was available (no pdftoppm, pypdf or fitz). Some details below therefore come from tool-generated summaries, which can be wrong. These are flagged.
- Strong warning: September–November 2026 brought a flood of AI-generated or AI-assisted claims. These include an OpenAI release of 730 manuscripts and AI-agent "certificates" for constants. Unless stated otherwise they are unrefereed, and they are tagged [UNVERIFIED] here even when a Lean formalization is advertised.

---

## 1. Cap sets in F_3^n: Meshulam, Bateman–Katz, Ellenberg–Gijswijt; lower bounds; existence and value of the capacity limit

### Takeaway
Let r(n) = r_3(F_3^n). The growth constant C = lim r(n)^{1/n} provably exists, via Cartesian products and Fekete's lemma, but its value is unknown. As of 2026-11-29 the bounds are 2.2292064… ≤ C ≤ 2.7551046…:
- The lower bound is an arXiv preprint from 23 Nov 2026. An unrefereed AI-assisted certificate claims 2.2296357….
- The upper bound is Ellenberg–Gijswijt 2016/2017 and has not been improved.

So for cap sets the open question sits at the first-order (exponential) scale. For [N] that scale is trivial: the exponent is 1. The multicolored relaxation, tri-colored sum-free sets, is solved exactly at the exponential scale.

### Cited Findings
- [PROVEN] Tao's repository defines C_4 as the least constant with r(n) ≤ C_4^{(1+o(1))n}. It notes that any cap set A ⊂ F_3^n gives C_4 ≥ |A|^{1/n} by taking Cartesian powers, and that for the same reason lim r(n)^{1/n} exists and equals C_4 (product construction plus Fekete). — [Tao, optimization constants 4a "The cap set constant"](https://teorth.github.io/optimizationproblems/constants/4a.html) (source file constants/4a.md in [teorth/optimizationproblems](https://github.com/teorth/optimizationproblems), read 2026-11-29).
- Upper-bound chronology:
  - [PROVEN] Meshulam (1995): |S| < c_p p^n/n in F_p^n. — [Croot–Lev–Pach survey "Past and future of the cap set problem", arXiv:2408.02328 (5 Aug 2024)](https://arxiv.org/abs/2408.02328)
  - [PROVEN] Bateman–Katz (2012): |S| ≪ 3^n/n^{1+ε} for some ε > 0. — [CLP survey](https://arxiv.org/abs/2408.02328); also named as the previous record in the [Ellenberg–Gijswijt abstract](https://arxiv.org/abs/1605.09223)
  - [PROVEN] Ellenberg–Gijswijt (arXiv:1605.09223, 30 May 2016; Ann. of Math. 185 (2017) 339–343 per Tao's table): the Croot–Lev–Pach polynomial method bounds 3-AP-free subsets of F_q^n by c^n with c < q. For q = 3 the base is 2.756. — [EG abstract](https://arxiv.org/abs/1605.09223); [Tao 4a](https://teorth.github.io/optimizationproblems/constants/4a.html)
  - [PROVEN] Exact form of the base for q = 3: (3/8)(207+33√33)^{1/3} ≈ 2.7551046. This appeared in a search snippet citing a survey. I also checked it numerically (derived here): minimizing (1−t³)/((1−t)t^{2/3}) over 0 < t < 1 gives 2.755104613…, which agrees to 15 digits. Formula source: [Blasiak et al. arXiv:1605.06702](https://arxiv.org/abs/1605.06702).
  - [PROVEN] OEIS A090245 records a(n) = o(2.756^n) (note dated May 30 2016). — [OEIS A090245](https://oeis.org/A090245)
  - [CONSENSUS as of the sources] Neither Tao's table nor the CLP survey (Aug 2024) records any improvement of the exponential base 2.756 since EG. — [Tao 4a](https://teorth.github.io/optimizationproblems/constants/4a.html); [CLP survey](https://arxiv.org/abs/2408.02328)
- Lower-bound chronology, with log_3 of each constant (derived here) in brackets:
  - Trivial: 2 [0.631].
  - Pellegrino 1970: 2.1146 [0.6816].
  - Calderbank–Fishburn 1994 (Des. Codes Cryptogr. 4): 2.2101 [0.7219].
  - Edel 2004 (Des. Codes Cryptogr. 33): 2.217389 [0.72485]. Tao's table prints 2.2173.
  - Tyrrell (arXiv:2209.10045, 2022; Discrete Analysis 2023:20): 2.218021 [0.72511].
  - FunSearch, Romera-Paredes et al. (Nature 625, 468–475): 2.2202 [0.72600].
  - X-evolve, Zhai et al. (arXiv:2508.07932, 11 Aug 2025): 2.2203 [0.72605].
  - Z. Lu (arXiv:2611.30110, 23 Nov 2026): Λ > 2.22920646813 [0.72969].
  - A. LaVerdi (GitHub certificates, 25 Nov 2026; starred, unrefereed, "prepared with AI assistance (Claude, Anthropic; OpenCode)"): Λ > 2.2296357841 [0.72987].
  - Sources: [Tao 4a](https://teorth.github.io/optimizationproblems/constants/4a.html); [Tyrrell](https://arxiv.org/abs/2209.10045); [FunSearch, Nature](https://doi.org/10.1038/s41586-023-06924-6); [X-evolve](https://arxiv.org/abs/2508.07932); [Lu](https://arxiv.org/abs/2611.30110); [LaVerdi certificates](https://github.com/alexanderlvdi/capset-lower-bound-/tree/aa3817c)
- Status of the individual lower-bound records:
  - [PROVEN for refereed entries; UNVERIFIED for X-evolve, Lu, LaVerdi] The table above. Lu's abstract claims Λ > 2.22920646813, "certified by finite enumeration and exact integer comparisons". The construction is a two-colour recursive synchronization with a seven-dimensional local alphabet, closed walks on a 2-state digraph and 2×2 transfer matrices. Tao's table says it starts from a reflection-symmetric 512-cap in F_3^8. — [Lu abstract](https://arxiv.org/abs/2611.30110); [Tao 4a](https://teorth.github.io/optimizationproblems/constants/4a.html)
  - [PROVEN] FunSearch found a 512-element cap in F_3^8. The previous best was 496. — [FunSearch paper, PMC copy](https://pmc.ncbi.nlm.nih.gov/articles/PMC10794145/)
  - [UNVERIFIED] The CLP survey (Aug 2024) cites a lower bound (2.2208)^n from a 2024 Naslund manuscript. Neither Tao's table nor any search found it. See Contradictions. — [CLP survey](https://arxiv.org/abs/2408.02328)
- Exact small values:
  - [PROVEN] a(n) = 1, 2, 4, 9, 20, 45, 112 for n = 0..6.
  - [PROVEN] a(5) = 45 is from the classification of Edel–Ferret–Landjev–Storme (JCTA 99, 2002).
  - [PROVEN] a(6) = 112 is from Potechin (Des. Codes Cryptogr. 46, 2008).
  - [PROVEN] No exact value is listed for n ≥ 7.
  - Source: [OEIS A090245](https://oeis.org/A090245)
- [PROVEN] Tri-colored sum-free sets. Kleinberg–Sawin–Speyer raised constructions from 2.519^n to 2.755^n and showed this is tight, subject to a conjecture. Pebody (and Norin) proved the conjecture. So the EG exponent is the exact growth rate of tri-colored sum-free sets. Peluse's survey (Theorem 1.10, credited to KSS, Norin, Pebody) states that tri-colored sum-free sets of size p^{(1−c_p)n−o(1)} exist in F_p^n. — [KSS arXiv:1607.00047](https://arxiv.org/abs/1607.00047); [Pebody arXiv:1608.05740](https://arxiv.org/abs/1608.05740); [Peluse survey arXiv:2312.08100](https://arxiv.org/abs/2312.08100)
- [PROVEN] Peluse (Dec 2023) says the largest known cap sets have size about 2.218^n. She contrasts this with the tri-colored problem: for cap sets an exponential gap between the bounds remains. — [Peluse survey](https://arxiv.org/abs/2312.08100)
- [PROVEN] The integer-style method is weak in F_p^n. Kelley–Meka, transplanted to F_p^n, gives only |S| ≪ 2^{−κ_p n^{1/9}} p^n. — [CLP survey](https://arxiv.org/abs/2408.02328). Green's open-problems list (December 2025 version, comments to Problem 9) makes the same point: Kelley–Meka gives only r_3(F_3^n) ≪ 3^n e^{−n^c}, while CLP/EG give (3−ε)^n. — [Green, 100 open problems](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf)
- [PROVEN] Sister capacity: the Erdős–Szemerédi 3-sunflower-free capacity μ_3^S = lim f(n)^{1/n} exists by a tensor-power/Fekete argument.
  - Upper bound: Naslund–Sawin, 3/2^{2/3} ≈ 1.8898816, by the polynomial method (Forum Math. Sigma 5 (2017) e15).
  - Lower bound: 1.567868436… [R2026e], after a 2026 race of mostly AI-agent certificates, including one credited to "Claude (Anthropic, Claude Opus 5.5)". The DEGKM 1997 baseline was 1.551.
  - Source: [Tao 49a](https://teorth.github.io/optimizationproblems/constants/49a.html); [Naslund–Sawin arXiv:1606.09575](https://arxiv.org/abs/1606.09575)
- [UNVERIFIED — unrefereed AI preprint] OpenAI (24 Nov 2026) claims the fixed-petal Erdős–Rado sunflower conjecture. For every r ≥ 3, more than B_r^k distinct sets of size at most k contain r sets with all pairwise intersections equal, with log B_r = O((log r)^4 (log log 2r)^{5/2}). The proof is said to use a new "Euclidean geometry in the asymptotic spectrum of tensors", the same tensor framework the cap-set upper bound lives in. — [OpenAI sunflower preprint folder](https://github.com/openai/math/tree/main/preprints/An-exponential-bound-for-sunflowers-November-24-2026); [OpenAI CONTENTS, family 379](https://github.com/openai/math/blob/main/CONTENTS.md)

### Inferences
- Normalize by the "deficiency" δ(G) = log(|G|/r(G)). For cap sets, δ/log|G| = 1 − log_3 C. The EG upper bound forces at least 0.07751 and the Lu lower bound allows at most 0.27031 (derived here). So the cap set problem is solved to within a constant factor about 3.5 in the deficiency exponent, and the remaining question is the constant. Section 7 contrasts this with [N], where the exponent of log N in the deficiency is itself unknown.
- [PROVEN consequence] There is a barrier. Any upper-bound method that also bounds tri-colored sum-free sets (slice rank, partition rank, and probably all "support functional" bounds in the asymptotic spectrum) cannot go below 2.7551, because tri-colored sets of that size exist. Beating EG for cap sets needs an argument that uses the diagonal (single-set) structure. Sources as in the tri-colored bullet.
- [HEURISTIC] The progress is lopsided. Every move from 2022 to 2026 (Tyrrell, FunSearch, X-evolve, Lu, LaVerdi) is on the lower side. The capacity is a supremum over finite witnesses (Fekete), so a lower bound is a checkable finite object, a natural target for computer and AI search. An upper bound needs a new idea. The same pattern appears for the sunflower and Sidon constants (Sections 5–6). r_k(N) on [N] has no such finite-witness scale.
- [HEURISTIC] The 2026 jump from 2.2203 to 2.2292 (Δlog_3 ≈ 0.0036) is about four times the combined 2004–2025 gain (≈0.0012). That is either a real structural advance (two-colour recursion) or a fragile computation. Independent checking of Lu's and LaVerdi's certificates is the obvious task.
- [PROVEN, derived here] The product construction gives r(m+n) ≥ r(m) r(n). In [N] the analogue is r_3(2MN) ≥ r_3(M) r_3(N) (Section 6), which only pins the exponent of N, trivially 1. This is the clearest single structural reason the analogue has a meaningful "capacity" and [N] does not.

### Gaps
- Lu's and LaVerdi's certificates were not checked. X-evolve's 2.2203 and the "Naslund 2.2208" figure are unverified.
- No source states whether C is strictly smaller than the tri-colored exponent 2.7551. Exponential separation between the cap set and tri-colored problems is open, as is any upper bound below 2.7551.
- The best known lower bounds for n = 7, 8, 9 (e.g. the 512-cap in dimension 8) were not cross-checked against Edel's tables.
- I could not tell whether any 2024–2026 work improved the EG bound by lower-order (polynomial in n) factors. I have an unverified memory of a √n-factor improvement.
- The FunSearch "2.2202 via human (Ellenberg) refinement" attribution comes from a low-quality secondary source and is unverified.

---

## 2. Longer progressions in F_p^n, Z_4^n, general finite abelian groups; r_3(Z/NZ) versus r_3([N])

### Takeaway
Exponential (power) savings are known only for three-term patterns in groups of bounded exponent: F_p^n (EG) and Z_4^n (Croot–Lev–Pach, about 3.61^n). For 4-APs in F_5^n the best upper bound is still about 5^n/n^c (Green–Tao), and even r_4(F_5^n) ≪ N^{1−c} is an open problem (Green's Problem 9(iii)). For k ≥ 5 only iterated-logarithm savings are known.

In cyclic groups, r_3(Z/NZ) equals r_3([N]) up to a factor 2. So the group's exponent and rank, not its size, decide which side of the power-saving divide it falls on. Z/3^nZ and F_3^n have the same order and opposite behaviour.

### Cited Findings
- 4-APs in F_p^n:
  - [PROVEN] Green–Tao (arXiv:math/0509560): a subset of F_5^n with no nontrivial 4-AP has size ≪ p^n/n^c for a very small absolute c > 0. This is Theorem 1.6 in Peluse's survey. — [Peluse survey](https://arxiv.org/abs/2312.08100); [Green–Tao arXiv:math/0509560](https://arxiv.org/abs/math/0509560)
  - [PROVEN] Green–Tao "Ia" (arXiv:1205.1330): r_4(F_p^n) ≪ N(log N)^{−2^{−22}} for p ≥ 5, N = p^n. This paper exists because an earlier claimed (log N)^{−c_F} argument had a gap. — [arXiv:1205.1330](https://arxiv.org/abs/1205.1330), per search snippets of the PDF.
  - [PROVEN as status statement] Green's list (Dec 2025) still asks, in Problem 9(iii), whether r_4(F_5^n) ≪ N^{1−c} with N = 5^n. — [Green, 100 open problems](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf)
  - [PROVEN as status statement] Peluse says slice rank is not known to give power-saving bounds for 4-APs in F_5^n. CLP list as open whether algebraic methods can bound k-AP-free sets in F_p^n for k ≥ 4. — [Peluse survey](https://arxiv.org/abs/2312.08100); [CLP survey](https://arxiv.org/abs/2408.02328)
- [PROVEN] k ≥ 5 in F_p^n: the Gowers–Milićević inverse theorem for U^s (s ≥ 4) has the shape: if ‖f‖_{U^s} ≥ δ, then f correlates with a degree-(s−1) phase up to ≫_{s,p} 1/exp^{(m)}(cδ^{−1}) (iterated exponential; Peluse Thm 2.9). This gives only iterated-log savings. Peluse's Problems 2.10 and 2.11 ask for reasonable bounds for s > 6 and for better bounds in Thm 2.9. — [Peluse survey](https://arxiv.org/abs/2312.08100)
- [PROVEN] Z_4^n:
  - Lev (2004): 2·4^n/n, from his general-group result.
  - Sanders (2009): o(4^n/n).
  - Croot–Lev–Pach (Ann. of Math. 2017): |S| < 4^{cn} with c ≈ 0.926, i.e. 4^{0.926} ≈ 3.610 (derived here).
  - Source: [CLP survey](https://arxiv.org/abs/2408.02328)
- [PROVEN] General finite abelian G: Lev (2004), |S| < 2|G|/rank(2G). — [CLP survey](https://arxiv.org/abs/2408.02328)
- [PROVEN — preprint] For fixed p and large n, Elsholtz–Hunter–Proske–Sauermann (arXiv:2406.12290, 18 Jun 2024) prove r_3(F_p^n) > (cp)^n for an absolute c > 1/2, for all primes p ≥ 3. They note that c = 1/2 follows from 1940s constructions and that improving it was a well-known open problem. The abstract gives no explicit c. The same paper claims "the first quasipolynomial improvement" of Behrend's construction in [N]. Zach Hunter, a coauthor, is thanked on the #142 page. — [EHPS abstract](https://arxiv.org/abs/2406.12290)
- [PROVEN] Integer comparison points:
  - Kelley–Meka (FOCS 2023, 933–973): r_3(N) ≪ N exp(−c(log N)^{1/12}). The exponent is 1/12 in the OpenAI manuscript's bibliography and 1/11 in the CLP survey; see Contradictions.
  - Bloom–Sisask (arXiv:2309.02353): exponent 1/9.
  - Green–Tao (Mathematika 63 (2017)): r_4(N) ≪ N/(log N)^c.
  - Leng–Sah–Sawhney (arXiv:2402.17995): r_k(N) ≪ N exp(−(log log N)^{c_k}) for k ≥ 5.
  - Sources: [OpenAI manuscript introduction, LaTeX source](https://raw.githubusercontent.com/openai/math/main/preprints/Quasipolynomial-Bounds-for-Arithmetic-Progressions-September-23-2026/build/sections/00-introduction.tex); [Bloom–Sisask](https://arxiv.org/abs/2309.02353); [LSS](https://arxiv.org/abs/2402.17995); [CLP survey](https://arxiv.org/abs/2408.02328)
- [UNVERIFIED — cited secondhand] Raghavan, "Improved Bounds for 3-Progressions" (arXiv:2603.27045v3, 15 May 2026), is cited as proving r_3(N) ≤ N exp(−(log N)^{1/6−o(1)}). Scope 02 should verify it. — [OpenAI bibliography (references.tex)](https://raw.githubusercontent.com/openai/math/main/preprints/Quasipolynomial-Bounds-for-Arithmetic-Progressions-September-23-2026/build/references.tex); [arXiv:2603.27045](https://arxiv.org/abs/2603.27045v3)
- [UNVERIFIED — unrefereed AI preprint, 23 Sep 2026] OpenAI claims, for every fixed k ≥ 3, r_k(N) ≤ C_k N exp(−c_k(log N)^{ε_k}) (Theorem 1, "exponent not optimized"). This would imply Erdős's reciprocal-sum conjecture (#3) for all k. The paper explicitly does not claim to improve the three-term exponent.
  - erdosproblems.com/3 (last edited 16 Oct 2026) now links a formalized proof of the original #3 conjecture (Lean file ErdosReciprocal.lean in OpenAI's ComparatorChallenges) and the companion PDF.
  - The page still lists 2 comments, 0 proof claims and $5000.
  - Sources: [OpenAI main.tex](https://raw.githubusercontent.com/openai/math/main/preprints/Quasipolynomial-Bounds-for-Arithmetic-Progressions-September-23-2026/build/main.tex); [erdosproblems.com/3](https://www.erdosproblems.com/3). Scope 04 owns this.

### Inferences
- [PROVEN, derived here] r_3(Z/NZ) and r_3([N]) are within a factor 2 of each other:
  - Integer 3-APs inside {0,…,N−1} have |2d| < N, so they stay nondegenerate mod N. Hence r_3(Z/NZ) ≤ r_3([N]).
  - If M ≥ 2N−1 and x, y, z ∈ {0,…,N−1}, then x+z−2y ∈ [−(2N−2), 2N−2]. So x+z ≡ 2y (mod M) forces x+z = 2y, and r_3([N]) ≤ r_3(Z/MZ).
  - Subadditivity, r_3(2N) ≤ 2r_3(N), then gives r_3([N]) ≤ r_3(Z/(2N−1)Z) ≤ r_3([2N−1]) ≤ 2r_3([N]).
  - For k-APs use M ≥ (k−1)(N−1)+1.
  - Conclusion: an asymptotic formula for r_3([N]) does not automatically transfer to Z/NZ (constant factors and the arithmetic of N could matter), but orders of magnitude agree.
- [PROVEN, derived here] Same order, opposite fate. Z/3^nZ contains the interval {0,…,⌈3^n/2⌉−1} with no wraparound, so r_3(Z/3^nZ) ≥ r_3([⌈3^n/2⌉]) ≥ 3^n exp(−C√n) by Behrend. Meanwhile r_3(F_3^n) ≤ 2.7552^n. Groups of identical order |G| = 3^n behave in qualitatively different ways (N^{1−o(1)} versus N^{1−c}), so the deciding invariant is the exponent, or equivalently the dimension or rank.
- [PROVEN, derived here from the EG/Blasiak formula] The EG constant for F_p^n is J(p)·p with J(p) = (1/p)·min_{0<t<1} (1−t^p)/((1−t)t^{(p−1)/3}).
  - Numerically: J(3) = 0.91837, J(5) = 0.89232, J(7) = 0.87946, J(11) = 0.86670, J(13) = 0.86307, J(101) = 0.84439, J(1009) = 0.84173.
  - The limit is min_{s>0} (e^{s/3} − e^{−2s/3})/s = 0.8414344 at s ≈ 2.149.
  - So for large p: (c_EHPS·p)^n < r_3(F_p^n) ≤ ((0.8414+o_p(1))·p)^n, with c_EHPS > 1/2 unspecified.
  - In deficiency terms, δ/log|G| → 0 like 0.1727/log p as p → ∞: the finite-field saving per unit of log|G| fades as the field grows.
- [HEURISTIC] The (p, n) "phase diagram" is a blind zone:
  - n = 1, p → ∞ is the cyclic/Behrend world: r_3(Z/pZ) = p^{1−o(1)}.
  - p fixed, n → ∞ is the EG world.
  - Nobody seems to have mapped r_3(F_p^n) when n and log p grow together, for example n ≈ (log p)^α. That regime is where the two mechanisms would have to "hand over". EHPS's motivation (large fixed p) touches its edge.
- [HEURISTIC] 4-APs in F_5^n have the widest relative uncertainty in the map.
  - Lower bounds are at least r_3(F_5^n) > (5c)^n with c > 1/2, i.e. deficiency O(n).
  - Upper bounds give deficiency only ≥ c·log n.
  - So δ is somewhere between log log|G| and log|G|, a far larger window than for r_3([N]).
- [HEURISTIC] If OpenAI's quasipolynomial theorem holds, every integer k has the same qualitative shape: N exp(−Θ((log N)^θ)) with θ between ε_k and the Rankin/O'Bryant lower-bound exponent 1/⌈log₂k⌉ (lower bound shape from scope 03/04, not re-verified here). F_p^n for k ≥ 4 would then be less understood than the integers, the reverse of the k = 3 situation.

### Gaps
- No lower bound for r_3(Z_4^n) beyond trivial or product constructions was found.
- No statement was found covering exponential bounds for Z_m^n with general m. Blasiak et al. (arXiv:1605.06702) is relevant but was not read.
- Meshulam's exact constant and the Bateman–Katz ε were not extracted.
- I do not know whether any 2024–2026 work improved r_4(F_5^n) beyond p^n/n^c. Candidates: quasi-polynomial U^3/U^4 inverse theorems in F_p^n from Marton/PFR (Gowers–Green–Manners–Tao), or Milićević.
- Explicit lower-bound constructions specific to 4-APs in F_5^n, beyond r_3 ≤ r_4, were not found.
- Whether r_3(Z/NZ)/r_3([N]) converges is open as far as I can tell, and no source discusses it.
- Raghavan 2026 and all OpenAI claims are unverified.

---

## 3. Function fields F_q[t]: power savings for polynomials, and why the integers differ (archimedean order, spheres)

### Takeaway
In F_q[t] the analogue of {1,…,N} is the set of polynomials of degree < n. Additively it is a subgroup isomorphic to F_q^n. So the 3-AP problem there is literally the finite-field problem, and EG gives |A| ≤ (q^n)^{1−c_q} for odd q. The integers differ for three reasons:
1. [N] is not a subgroup: carries and boundary effects exist.
2. Behrend's construction uses the freedom to choose base and dimension as functions of N, together with the strict convexity of Euclidean spheres. Neither survives in a fixed-base, fixed-dimension, non-archimedean (ultrametric) world.
3. The cyclic-group 3-AP tensor has full slice rank.

For Sárközy-type difference problems the function-field model has had power savings since 2016, and (claimed, Sept 2026) so do the integers. For 3-APs the model "lies"; for squares it apparently told the truth.

### Cited Findings
- [PROVEN] Peluse gives two advantages of high-dimensional vector spaces over {1,…,N}: the tools of linear algebra, and a huge number of subgroups. Many technical obstacles of the integer setting become trivial or much easier there. — [Peluse survey](https://arxiv.org/abs/2312.08100), paraphrased.
- [PROVEN] Peluse also notes that every known cap-set construction is exponentially small, in contrast to the integer setting. — [Peluse survey](https://arxiv.org/abs/2312.08100)
- [PROVEN — preprint] In F_p^n the classical constructions (1940s) give c = 1/2 in (cp)^n; EHPS push c above 1/2. — [EHPS](https://arxiv.org/abs/2406.12290)
- Sárközy-type results in function fields:
  - [PROVEN] Green, "Sárközy's theorem in function fields" (arXiv:1605.07263): sets of polynomials in F_q[t] with no two elements differing by a k-th power have power-saving density, roughly q^{(N+1)(1−c)}. — [arXiv:1605.07263](https://arxiv.org/abs/1605.07263) (bound shape from a search snippet citing it)
  - [PROVEN] Li–Sauermann generalized this to any P with zero constant term: A ⊂ F_q[t]_{<n} with no nontrivial f, f+P(g) has |A| ≪_{q,deg P} (q^n)^{1−γ} for some 0 < γ = γ_{q,deg P} < 1 (Peluse Thm 1.14). Corollary 1.15 is the analogue inside the field F_{p^n}. — [Li–Sauermann arXiv:2212.12754](https://arxiv.org/abs/2212.12754); [Peluse survey](https://arxiv.org/abs/2312.08100)
  - [PROVEN as status] Green's list (Problem 65 comments, Dec 2025): in the function-field setting his polynomial-method argument gives polynomially effective bounds for square differences but fails for primes. It poses an open problem: if A is a set of (1.999)^n polynomials over F_2 of degree ≤ n, must some a_1 − a_2 − 1 be irreducible? An update says Kowalska (2025) proved this for |A| ≥ 2^{(7/8+o(1))n}. — [Green, 100 open problems](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf)
  - [PROVEN — preprint] Fan–Lott (arXiv:2510.27581) treat differences P−1 with P irreducible in F_q[t] using the van der Corput property, with exponent 11/12+o(1), improving Lê–Spencer. — [arXiv:2510.27581](https://arxiv.org/abs/2510.27581)
  - [PROVEN — preprint] Naslund (arXiv:2203.01293) gives a lower bound for the function-field Sárközy problem via Paley graphs, adapting Ruzsa. — [arXiv:2203.01293](https://arxiv.org/abs/2203.01293)
  - [PROVEN — preprint] Bienvenu–Lê–Wathodkar (arXiv:2609.12499, 2026) extend Green's argument to more variables. — [arXiv:2609.12499](https://arxiv.org/abs/2609.12499)
- [PROVEN as status] Open function-field problems in Peluse's survey:
  - Problem 3.14: reasonable bounds in the polynomial Szemerédi theorem in function fields.
  - Problem 4.7: the question of Bergelson–Leibman–Lesigne in function fields.
  - Problem 4.9: Kuca's conjecture in function fields.
  - Source: [Peluse survey](https://arxiv.org/abs/2312.08100)
- [PROVEN as status] CLP list "can these methods be extended to questions about the integers?" as open. They contrast Roth's increment on subprogressions of length about N^{1/2−o(1)} with Meshulam's increment on codimension-1 subspaces of size p^{n−1}. — [CLP survey](https://arxiv.org/abs/2408.02328)

### Inferences
Mechanisms, derived here and tagged individually:
- [PROVEN, derived here] Subgroup versus interval. In F_q[t] the degree valuation is non-archimedean: |x+y| ≤ max(|x|,|y|). Hence balls {|x| < q^n} are additive subgroups. The analogue of [N] is closed under addition, and 3-APs with two terms of degree < n have the third of degree < n (q odd). In Z, [N] is not closed under addition, and the boundary is where Behrend's no-carry trick lives.
- [PROVEN, derived here; mechanism CONSENSUS] Behrend needs freedom of base and dimension:
  - Write integers < N in base m with d digits, each digit < m/2. Then x+z = 2y has no carries and becomes a coordinate-wise identity in Z^d.
  - Restrict to the most popular sphere Σx_i² = const, which contains no nontrivial 3-AP because Euclidean spheres are strictly convex.
  - Cost: the box loses 2^{−d}, the sphere pigeonhole loses about (d m²)^{−1}.
  - Choosing d ≈ √(log N) balances them and gives N exp(−C√(log N)).
  - In F_p^n, base p and dimension n are fixed by the group. The no-wrap box {0,…,(p−1)/2}^n costs (1/2)^n = |G|^{−log 2/log p}, a power of |G|. This is exactly EHPS's "c = 1/2 from the 1940s".
  - The integers' ability to re-base (choose m and d as functions of N) is the archimedean freedom the finite-field model lacks.
- [CONSENSUS — classical fact, not fetched] Over a finite field there are no strictly convex spheres. Any nondegenerate quadratic form in ≥ 3 variables is isotropic (Chevalley–Warning), and quadrics contain affine lines, hence 3-APs. In the ultrametric F_q((1/t)), "spheres" are unions of cosets of balls, and every triangle is isosceles. So the sphere trick has no analogue.
- [PROVEN, derived here — standard linear algebra] Why the polynomial method is blind on Z/NZ:
  - The 3-AP (or x+y+z = 0) tensor of a cyclic group, viewed over C, is diagonalized by the characters into the unit diagonal tensor of size N. Slice rank is invariant under invertible maps on each factor, and a diagonal tensor with nonzero diagonal has full slice rank, so the slice rank is N and the bound is trivial.
  - The same Fourier argument over C also gives full rank for F_3^n.
  - The EG gain comes from working over the field F_3 itself, where x³ = x caps degrees and 1[x+y+z=0] = ∏_i (1−(x_i+y_i+z_i)²) has low degree. This requires bounded exponent: many coordinates, each with a small alphabet.
  - A cyclic group has one coordinate with a huge alphabet.
- [PROVEN, derived here] Characteristic 2 degeneracy: in F_{2^m}[t] or F_2^n, x+2d = x, so "3-APs" collapse to pairs. With the usual nontriviality convention r_3 = |G|, a nonsense value. EG's "F_q^n" statement therefore implicitly needs q odd, and the char-2 analogues of r_3 are other patterns: corners, Schur triples, x+y+z = 0 with distinct elements.
- [HEURISTIC/SPECULATION] An "honesty test" for finite-field models. The model predicted the integers correctly for Sárközy (power savings in F_q[t] in 2016; claimed power saving in Z in 2026) and failed for 3-APs (power savings in F_3^n; impossible in Z by Behrend). In the honest case the integer extremal constructions are non-archimedean: Ruzsa's base-m digit constructions transfer to F_q[t] (cf. Naslund's function-field lower bound). In the dishonest case they are archimedean: Behrend's spheres do not transfer. Conjecture-level heuristic: a finite-field model gives the right order of magnitude when the best integer constructions are arithmetic or modular, and the wrong one when they rely on archimedean convexity.

### Gaps
- No primary source was found that systematically explains why the integers differ, beyond the Peluse and CLP remarks. The mechanism analysis above is my own synthesis.
- No source was fetched for the isotropy/Chevalley–Warning claim.
- Function-field r_3 lower bounds, i.e. the best constructions in F_q[t]_{<n} = F_q^n, are the EHPS-type ones. The explicit c was not extracted.
- The Green–Tao theorem in function fields (Lê, irreducible polynomials) and Roth-in-primes analogues were not followed (see Leads).
- A search snippet said Green's published function-field Sárközy paper states its assumptions incorrectly and that the corrected arXiv version should be cited. This was not checked.

---

## 4. Corners, multidimensional Szemerédi, polynomial Szemerédi (Peluse–Prendiville, Peluse), Sárközy–Furstenberg

### Takeaway
None of these has an asymptotic formula, and most lack even the order of magnitude. The 2024–2026 picture:
- (a) Corners now have quasipolynomial upper bounds in every finite abelian group (Jaber–Liu–Lovett–Ostuni–Sawhney 2025), against Behrend-type lower bounds. This is the closest two-dimensional twin of r_3.
- (b) For square differences the long-standing gap, N exp(−c√log N) above versus N^{0.733} below, has become "power versus power" via a claimed OpenAI power saving (Sept 2026, unrefereed). Meanwhile 2026 lower-bound exponents jumped past 3/4 (to about 0.7581, largely unrefereed). Even existence of the exponent is open (Ruzsa's conjecture).
- (c) Shifted-prime differences have had a power saving since 2022 (Green).
- (d) Polynomial progressions: polylogarithmic bounds for three-term distinct-degree patterns (Peluse–Prendiville). Power savings hold in F_p for linearly independent polynomials (Peluse), whereas linear 3-APs in F_p only have Behrend-type bounds.
- (e) Three-dimensional corners and axis-aligned squares still lack reasonable bounds.

### Cited Findings
**Corners**
- [PROVEN — preprint by established authors; refereeing status unverified] JLLOS, "Quasipolynomial bounds for the corners theorem" (arXiv:2504.07006, v1 9 Apr 2025, v2 14 Jul 2025, 73 pp; also ECCC TR25-047): for any finite abelian G, a corner-free A ⊂ G×G (no (x,y), (x+d,y), (x,y+d) with d ≠ 0) has |A| ≤ |G|² exp(−(log|G|)^{Ω(1)}). Consequences: polynomial lower bounds on nondeterministic NOF communication of Exactly-N (3 and 4 players), and the first reasonable bounds for the colouring version of 3-dimensional corners. This is a doubly-exponential improvement over Shkredov's previous bound. — [arXiv:2504.07006](https://arxiv.org/abs/2504.07006); [ECCC TR25-047](https://eccc.weizmann.ac.il/report/2025/047)
- [PROVEN — as restated by third party] For [n]², a follow-up (arXiv:2507.05231) restates the JLLOS result as r_∠(n) ≪ exp(−Ω(log^{1/1200} n))·n². — [arXiv:2507.05231](https://arxiv.org/abs/2507.05231)
- [PROVEN] Earlier step: Jaber–Lovett–Ostuni (ECCC TR24-170) improved corner-free densities over quasirandom groups from inverse-polylogarithmic to quasi-polynomial. — [ECCC TR24-170](https://eccc.weizmann.ac.il/report/2024/170)
- Lower bounds in [N]²:
  - [PROVEN] Linial–Shraibman (arXiv:2102.00421; Discrete Analysis 2021:19): N²/2^{(2√(log₂ e)+o(1))√(log₂N)}, constant about 2.402, from better NOF Exactly-N protocols. They call it the first substantial improvement over the Behrend-based bound in decades. — [Discrete Analysis](https://discreteanalysisjournal.com/article/28933); [arXiv:2102.00421](https://arxiv.org/abs/2102.00421)
  - [PROVEN] Green (arXiv:2102.11702; NZ J. Math. 2021): N²·2^{−(c+o(1))√(log₂N)} with c = 2√(2log₂(4/3)) ≈ 1.822, a purely combinatorial construction. — [arXiv:2102.11702](https://arxiv.org/abs/2102.11702)
- Corners in F_2^n × F_2^n:
  - [PROVEN] Lacey–McClain: |A| ≪ 4^n log log n/log n (Peluse Thm 1.17). Peluse's Problem 1.18 (2023) asks for 4^n/n^{c'}. JLLOS (G = F_2^n) now gives 4^n exp(−n^{Ω(1)}), which answers it more strongly (derived here). — [Peluse survey](https://arxiv.org/abs/2312.08100); [JLLOS](https://arxiv.org/abs/2504.07006)
  - [PROVEN] Lower bound: Christandl–Fawzi–Ta–Zuiddam (arXiv:2111.08262; ITCS 2022): corner-free subsets of F_2^n×F_2^n of size Ω(3.39^n/poly(n)), via combinatorial degenerations and Shannon capacity of directed hypergraphs. The previous bound was Ω(2.82^n) (Linial–Pitassi–Shraibman, ITCS 2019). They cite 4^{n−o(n)} as the best upper bound at the time. — [CFTZ](https://arxiv.org/abs/2111.08262)
- [PROVEN] L-shapes. Peluse (arXiv:2205.01295; v3 Dec 2023), for p ≥ 11 and N = p^n: subsets of F_p^n × F_p^n with no nontrivial (x,y), (x,y+z), (x,y+2z), (x+z,y) have size ≪ N²/log_{(m)} N (iterated logarithm). — [arXiv:2205.01295](https://arxiv.org/abs/2205.01295); [Peluse survey Thm 4.3](https://arxiv.org/abs/2312.08100)

**Multidimensional Szemerédi**
- [PROVEN as status] Peluse's survey lists as open:
  - Problem 3.3: quantitative multidimensional and polynomial Szemerédi with reasonable bounds.
  - Problem 4.4: axis-aligned squares in (F_p^n)².
  - Problem 4.6: three-dimensional corners in (F_p^n)³.
  - Problem 3.17: multidimensional-polynomial configurations (x,y), (x,y+z^d), (x+z^d,y) in F_p and [N].
  - Source: [Peluse survey](https://arxiv.org/abs/2312.08100)
- [CONSENSUS, not fetched] Qualitative results: Furstenberg–Katznelson (1978). Hypergraph-removal proofs give only Ackermann/tower-type quantitative bounds.

**Polynomial Szemerédi**
- [PROVEN] Peluse–Prendiville, "A polylogarithmic bound in the nonlinear Roth theorem" (arXiv:2003.04122; IMRN 2022): sets lacking x, x+y, x+y² have at most polylogarithmic density. The previous bound was N/(log log N)^c. Combined with Peluse's degree-lowering, the argument extends to all three-term polynomial progressions with distinct degrees and zero constant term. — [arXiv:2003.04122](https://arxiv.org/abs/2003.04122)
- [CONSENSUS, bibliographic details not re-fetched] Peluse, "Bounds for sets with no polynomial progressions" (Forum Math. Pi 2020): N/(log log N)^c for x, x+P_1(y), …, x+P_m(y) with distinct degrees.
- [PROVEN] In finite fields (Peluse, Thm 3.6 in the survey): for linearly independent P_1, …, P_m ∈ Z[y] with P_i(0) = 0, r_{P_1..P_m}(F_p) ≪ p^{1−γ}. That is a power saving in the prime field F_p itself, where linear 3-APs are of Behrend size. — [Peluse survey](https://arxiv.org/abs/2312.08100)
- [PROVEN as status] Green's list, Problem 11:
  - 3-APs with common difference "square minus one" were resolved by Peluse–Sah–Sawhney (2023) with N(log_m N)^{−1}, m ≈ 200, improved via Leng's 2025 nilsequence results.
  - 3-APs with difference "prime minus one": Tao–Teräväinen (2021), N e^{−(log log log N)^c}.
  - Sources: [Green, 100 open problems](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf); [PSS arXiv:2309.08359](https://arxiv.org/abs/2309.08359)

**Sárközy–Furstenberg: square differences**
- [PROVEN] Upper bounds: trivial 1 (exponent). Furstenberg (1977), Sárközy (1978), Pintz–Steiger–Szemerédi (1988), Bloom–Maynard (arXiv:2011.13266), Green–Sawhney (arXiv:2411.17448) and Fan–Lott (arXiv:2610.07765) did not beat exponent 1. — [Tao 4b](https://teorth.github.io/optimizationproblems/constants/4b.html)
- [PROVEN — preprint] Green–Sawhney (v1 26 Nov 2024; v2 10 Jan 2025, "New bounds for the Furstenberg–Sárközy theorem"): if A ⊂ {1,…,N} has no two elements differing by a square, then |A| ≪ N e^{−c√(log N)}. v2 improves v1's (log N)^{1/4−o(1)} to 1/2. — [arXiv:2411.17448](https://arxiv.org/abs/2411.17448)
- [UNVERIFIED — unrefereed AI preprint with advertised Lean formalization] OpenAI, "A power saving for square-difference-free sets" (24 Sep 2026, released 6 Oct 2026 per Tao's page): |A| ≤ C N^{1−c} for absolute c > 0, C < ∞. It claims to answer the fixed-power question of Green and Sawhney. Tao's page says an explicit c extracted by Naslund satisfies log₁₀log₁₀(1/c) ≈ 5.8×10^5782. OpenAI also claims, on 5 Oct 2026:
  - for intersective h of degree k ≥ 2, |A| = O_h(N^{1−c_k}) with c_k depending only on the degree;
  - power savings for polynomial differences at prime arguments.
  - Sources: [OpenAI CONTENTS, family 182](https://github.com/openai/math/blob/main/CONTENTS.md); [OpenAI preprint folder](https://github.com/openai/math/tree/main/preprints/A-power-saving-for-square-difference-free-sets-September-24-2026); [Tao 4b](https://teorth.github.io/optimizationproblems/constants/4b.html). Already cited by arXiv:2611.05267 ("On the van der Corput property for cubes"). — [arXiv:2611.05267](https://arxiv.org/abs/2611.05267)
- Lower-bound exponents:
  - [PROVEN] Folklore 1/2.
  - [PROVEN] Ruzsa (1984): ½(1+log 7/log 65) ≈ 0.733077 (base-65 digits).
  - [PROVEN] Beigel–Gasarch (arXiv:0804.4892, 2008) and Lewko (EJC 22(1) P1.32, 2015): ≈ 0.733412 (modulus 205).
  - [UNVERIFIED — 2026, mostly unrefereed or forum/GitHub/"Hexagon"/"Palomar" venues]:
    - Krachun (arXiv:2608.01325): ≈ 0.752796, the first past 3/4, from ten Paley chains glued by CRT.
    - Jones: ≈ 0.753742.
    - Naslund: ≈ 0.75806746.
    - Jones: ≈ 0.75806770413.
    - Naslund (hexagon:2610.00151v1): ≈ 0.7580758, said to be near the limit of the interval-moment approach.
    - "nütz": candidate ≈ 0.7580758319355759.
  - Sources: [Tao 4b](https://teorth.github.io/optimizationproblems/constants/4b.html); [Lewko DOI](https://doi.org/10.37236/4656); [Beigel–Gasarch](https://arxiv.org/abs/0804.4892); [Krachun](https://arxiv.org/abs/2608.01325)
- [PROVEN as status] Ruzsa conjectured that the limit lim log r(N)/log N exists. It is still open. — [Tao 4b](https://teorth.github.io/optimizationproblems/constants/4b.html)
- [PROVEN as status] Green's Problem 65 asks whether there is c > 0 such that |A| = N^{1−c} forces a square, or a prime minus one, in A−A. His notes say "Ruzsa showed c > 0.267 impossible" (written before the 2026 constructions). — [Green, 100 open problems](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf)

**Sárközy: shifted primes**
- [PROVEN] Green (arXiv:2206.08001, 2022): if A ⊂ {1,…,N} has no two elements differing by p−1 with p prime, then |A| ≪ N^{1−c}. The constant is ineffective. — [Oxford ORA record](https://ora.ox.ac.uk/objects/uuid:5b1c45fa-ca48-4c46-8149-c3f2bf0870f0); [arXiv:2206.08001](https://arxiv.org/abs/2206.08001)
- [PROVEN] Thorner–Zaman (arXiv:2208.11123): explicit |A| ≪ N^{1−10^{−18}}. — [arXiv:2208.11123](https://arxiv.org/abs/2208.11123)
- [PROVEN as reported] Green, conditionally on GRH: c = 1/12 − o(1) (Green's list; Gu–Nguyên describe this as unpublished, exponent 11/12+o(1)). — [Green, 100 open problems](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf); [Gu–Nguyên arXiv:2609.14471](https://arxiv.org/abs/2609.14471)
- [PROVEN — preprint] Gu–Nguyên (arXiv:2609.14471): for the p+1 shift, under GRH, N^{89/90+o(1)}. — [arXiv:2609.14471](https://arxiv.org/abs/2609.14471)
- [PROVEN as status] Older bounds before Green: Ruzsa–Sanders, N exp(−c(log N)^{1/4}); R. Wang improved the exponent to 1/3. — [Green, 100 open problems](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf)

### Inferences
- [HEURISTIC] Corners in [N]² are the closest structural twin of r_3([N]). The lower bounds are Behrend-shaped, 2^{−Θ(√log N)} with constants 1.822–2.402. The upper bound is now quasi-polynomial with exponent 1/1200 versus the Behrend 1/2. An asymptotic formula for corners would be at least as hard as for r_3. Corners also lack r_3's "Fourier on one variable" structure, and their density-increment cost is far worse (1/1200 versus 1/9).
- [HEURISTIC] Corners in F_2^n × F_2^n look like the integers. The upper deficiency is only n^{Ω(1)} (JLLOS) and the lower deficiency is ≤ 0.1194·n (CFTZ, derived here). Unlike cap sets, it is apparently unknown whether the "corner capacity" equals 4. This is a missing-link problem: a polynomial-method breakthrough for corners in F_2^n would make it cap-set-like, while a Behrend-type construction in F_2^n×F_2^n would make it integer-like.
- [HEURISTIC] If OpenAI's power saving holds, the square-difference problem is the integer analogue most like cap sets: both bounds are power-type and the open quantity is a single exponent C_4b ∈ [0.733412 (refereed) or 0.7580758 (2026 claims), 1−c]. Two differences from cap sets:
  - There is no exact product structure, so no Fekete lemma, and existence of the exponent is open.
  - Ruzsa's lower bound is a supremum over moduli m of ½(1 + log s(m)/log m), with s(m) the largest square-difference-free set mod m. Check: s(65) = 7 gives 0.733077. That is a capacity-like quantity, so integer-side "capacities" exist only on the lower-bound side.
- [HEURISTIC] Shifted primes give a strange asymmetry. The upper bound is a power saving, but (unverified) the best known lower constructions are only N^{o(1)}-type, e.g. exp(c log N/log log N) (Ruzsa, unverified). So the exponent itself, whether 0 or positive, may be unknown, the opposite situation to r_3.
- [PROVEN in survey; interpretive HEURISTIC] Nonlinearity helps: polynomial patterns with linearly independent polynomials get power savings even in F_p (n = 1), while linear 3-APs in F_p are Behrend-sized. More complicated patterns can be easier because they lack the dilation and translation invariance that Behrend's sphere exploits.

### Gaps
- JLLOS's refereed status, its explicit exponent in its own words, and whether exponential saving for corners in F_2^n×F_2^n is still open after 2025 (no 2025–2026 statement found).
- Shkredov's exact bound (N²/(log log N)^c is folklore) was not fetched.
- Best lower bounds for shifted-prime-difference-free sets were not verified.
- None of the 2026 lower-bound claims for C_4b were checked (Krachun is on arXiv; the rest are on GitHub, forums or Hexagon).
- The OpenAI square-difference, intersective and prime-argument papers were not read beyond abstracts or catalogue entries.
- Quantitative bounds for polynomial progressions of length ≥ 4 with distinct degrees beyond N/(log log N)^c were not checked (Peluse–Prendiville mention an "additional idea" is needed).
- arXiv:2608.19525 ("Quantitative bounds for sets lacking polynomial progressions with shifted prime difference") was seen by title only.

---

## 5. The contrast class that IS formula-friendly: Sidon sets, Golomb rulers, B_h sets, sum-free sets

### Takeaway
"Formula-friendly" problems share two features:
1. The extremal function is either polynomial-size (Sidon, about √N) or of positive density (sum-free, N/2).
2. A simple counting bound is matched to first order by rigid algebraic or interval-type extremizers (Singer difference sets; the odd numbers or the top half).

Even so, only the leading term is known:
- For Sidon sets, the N^{1/4} coefficient C_5a lies in [0, 0.94304] (Carter–O'Bryant–Tao, Oct 2026), with unrefereed certificates near the smoothing-method barrier 2√2/3.
- For B_h with h ≥ 3, not even the leading constant is known.
- Sum-free sets in [N] are exact (⌈N/2⌉). In groups they depend on arithmetic.
- Erdős's sum-free-subset problem was only settled at n/3 + c log log n in 2025.

r_k(N) sits in the worst regime: its density → 0 but r_k(N) is N^{1−o(1)}, so its leading behaviour is the subtle part.

### Cited Findings
**Sidon sets**
- [PROVEN] Tao's entry 5a defines C_5a as the smallest constant with h(N) ≤ N^{1/2} + (C_5a+o(1))N^{1/4} for Sidon sets in {1,…,N}. — [Tao 5a](https://teorth.github.io/optimizationproblems/constants/5a.html)
- [PROVEN] Refereed or arXiv upper bounds on C_5a:
  - 1: Erdős–Turán 1941; Lindström 1969.
  - 0.998: Balogh–Füredi–Roy, arXiv:2103.15850.
  - 0.99703: O'Bryant, arXiv:2207.07800.
  - 0.98183: Carter–Hunter–O'Bryant, Acta Math. Hungar. 2025.
  - 0.9435: Hou–Zhao, arXiv:2607.01169, 1 Jul 2026, vector-valued smoothing.
  - 0.94304: Carter–O'Bryant–Tao, arXiv:2610.36207, 26 Oct 2026. Corollary 1.2: a Sidon set with k ≥ 483 elements has k ≤ N^{1/2} + 0.94304 N^{1/4} + 0.44466. The explicit bound for all k is |A| ≤ N^{1/2} + 0.945 N^{1/4} + 0.447.
  - Source: [Tao 5a](https://teorth.github.io/optimizationproblems/constants/5a.html)
- [UNVERIFIED] Other claimed values:
  - 0.97633, AlphaEvolve (Carter, Georgiev, Gómez-Serrano, Hunter, O'Bryant, Tao, Wagner; unpublished 2025).
  - Unrefereed AI- or computer-assisted certificates in the Hou–Zhao framework down to 0.942809048611 (Madeiros, Akwei, Varlamov, "nütz"), with Lean checks of the covering inequalities only.
  - A claimed barrier: the smoothing method cannot go below 2√2/3 = 0.9428090416 (Akwei, unrefereed). This is a barrier for the method, not a lower bound on C_5a.
  - Source: [Tao 5a](https://teorth.github.io/optimizationproblems/constants/5a.html)
- [PROVEN] The lower bound is C_5a ≥ 0 (Singer 1938). Tao's page links the constant to Erdős problem #30. — [Tao 5a](https://teorth.github.io/optimizationproblems/constants/5a.html)

**Golomb rulers**
- [PROVEN] Golomb rulers are Sidon sets read as rulers. The 28-mark optimal ruler (length 585) was proven optimal on 23 Nov 2022 by distributed.net. MathWorld reports about 8.5 years of search, more than 65,000 volunteers and 524,091,443 stubs, each checked at least twice. — [Wikipedia: Golomb ruler](https://en.wikipedia.org/wiki/Golomb_ruler); [MathWorld](https://mathworld.wolfram.com/GolombRuler.html)

**B_h sets**
- [PROVEN] The largest B_h-set in [1,n] has size at least (1−o(1))n^{1/h} and at most c_h n^{1/h}. The best known upper constants are Green's (Acta Arith., "The number of squares and B_h[g] sets", 2001): c_3 < 1.519, c_4 < 1.627. — [J. Math. Soc. ... (Springer s40590-024-00676-7)](https://link.springer.com/article/10.1007/s40590-024-00676-7)
- For comparison (derived here), the naive counting bounds are (3!)^{1/3} ≈ 1.817 and (4!)^{1/4} ≈ 2.213.
- [PROVEN] Timmons (arXiv 2016): a B_3[g]-set in {1,…,N} has at most (14.3gN)^{1/3} elements, improving Cilleruelo–Ruzsa–Trujillo's (16gN)^{1/3}. — [search result for arXiv:1604.00661](https://arxiv.org/abs/1604.00661v1)
- [PROVEN] Cilleruelo–Ruzsa–Vinuesa, "Generalized Sidon sets" (arXiv:0909.5024): asymptotically sharp estimates for residue sets with bounded representation function, and an analogous integer result answering an old question of Sidon. Per search snippets this is tied to a continuous autoconvolution problem; I did not confirm exactly how. — [arXiv:0909.5024](https://arxiv.org/abs/0909.5024)
- Related: the "autocorrelation constant related to Sidon sets" (Tao 1a) saw a 2025–2026 race of AI-optimizer records, 1.5098 → 1.50266…. One record was printed incorrectly (not an actual upper bound) and was corrected. — [Tao 1a](https://teorth.github.io/optimizationproblems/constants/1a.html)

**Sum-free sets**
- [PROVEN] Green–Ruzsa (arXiv:math/0307142, v4 18 Nov 2004): the largest sum-free subset of a finite abelian G has size c(G)|G|, with c(G) ∈ [2/7, 1/2] depending on G. The number of sum-free subsets is 2^{(c(G)+o(1))|G|}, with an asymptotic formula for groups whose order has a small prime factor of the form 3k+2. — [Green–Ruzsa abstract](https://arxiv.org/abs/math/0307142)
- [PROVEN — preprint] Bedert (arXiv:2502.08624, Feb 2025): every set of n integers has a sum-free subset of size ≥ n/3 + c log log n, answering a longstanding Erdős problem. The context: Erdős 1965 gave n/3; Alon–Kleitman (N+1)/3; Eberhard–Green–Manners proved the upper bound N/3 + o(N). — [Bedert arXiv:2502.08624](https://arxiv.org/abs/2502.08624); [Quanta, 22 May 2025](https://www.quantamagazine.org/graduate-student-solves-classic-problem-about-the-limits-of-addition-20250522/)

### Inferences
- [CONSENSUS — classical; not fetched] For sum-free subsets of [N], max = ⌈N/2⌉, attained by the odd numbers or by (N/2, N]. By Green (2004) and Sapozhenko (2003) the number of sum-free subsets is (C_parity+o(1))·2^{N/2} (Cameron–Erdős conjecture).
- [HEURISTIC, with CONSENSUS underpinning] Structural features that make a problem formula-friendly:
  - (i) A first-moment counting bound that is tight. For Sidon sets, k(k−1)/2 distinct positive differences must fit in [1, N−1], giving k ≲ √(2N); the sharper Erdős–Turán/Lindström argument gives √N. Algebraic "perfect" objects reach it: Singer difference sets from PG(2,q), Bose, Ruzsa. Finite fields supply the extremizers here: the polynomial-method world is the solution, not a model.
  - (ii) Non-invariant equations. x+y = z has coefficient sum ≠ 0, so translation-invariant structures (intervals, residue classes) avoid it, the extremal density is positive, and extremizers are structured.
  - (iii) Contrast with invariant equations (coefficient sum 0, like x+z = 2y). Every long interval contains solutions, the density is 0 (Roth), and Behrend-type pseudo-random extremizers appear. This invariant/non-invariant dichotomy is Ruzsa's classical framework (CONSENSUS, not fetched).
  - (iv) Formula-friendliness can fail even at polynomial size. For B_h with h ≥ 3 the counting bound is not matched by known constructions (c_3 ∈ [1, 1.519]). The ingredient that matters is a near-perfect algebraic object, which exists for h = 2 (perfect difference sets) and is unknown for h ≥ 3.
- [HEURISTIC] Why r_k(N) is in the worst regime:
  - Its density tends to 0, so no positive-density structured extremizer exists.
  - Its size is N^{1−o(1)}, so no counting or power-type bound can be tight.
  - The extremizers (Behrend-type) are believed to be "pseudo-random inside a sphere" with no rigid algebraic model.
  - Upper-bound methods (density increment) lose quasi-polynomially.
  - An "asymptotic formula" r_k(N) ~ F(N) asks for the size up to a factor 1+o(1). For Sidon sets this is the classical result h(N) ~ √N. For r_k it would require knowing log(N/r_k(N)) to within o(1), whereas currently even its order (the exponent of log N, between 1/9 or 1/6 and 1/2 for k = 3) is unknown.
- [PROVEN, derived here from the cited bounds] Second-order terms are hard everywhere. Sidon's N^{1/4} coefficient (Erdős #30), the log log n term for sum-free subsets (Bedert) and B_h's leading constant are all open or freshly resolved. "Formula-friendly" means "first-order friendly".

### Gaps
- The exact CRV theorem (which limit exists, its relation to an autoconvolution constant, numerical bounds) was not extracted.
- Johnston–Tait–Timmons-type B_h refinements were not found.
- Sidon sets in Z/NZ for general N (is the maximum ~ √N for all N?) were not checked.
- The Cameron–Erdős counting results and Ruzsa's invariant-equation theory were not fetched.
- The Sidon 2026 certificates are unrefereed. The load-bearing Hou–Zhao Lemma 2.1 is flagged as unreviewed on Tao's page.

---

## 6. Analogues known NOT to have a nice asymptotic formula, that oscillate, or whose growth limit is not known to exist

### Takeaway
Yes, such analogues exist:
- Sum-free sets in Z/NZ: the extremal density depends on the prime factorization of N modulo 3 and oscillates between 1/3 and 1/2, a proven non-convergence of μ(Z/NZ)/N.
- Square-difference-free sets in [N]: even the existence of the exponent lim log r(N)/log N is open (Ruzsa's conjecture).
- Diagonal Ramsey numbers, for cross-domain comparison: existence of lim R(k)^{1/k} is open.
- Capacity-type quantities (cap sets, corners in F_2^n×F_2^n, sunflower-free families): Fekete forces existence, but the values are unknown, with no conjectured closed form.

For [N]-type problems I found no theorem showing leading-order oscillation. r_k(N) is monotone, 1-Lipschitz, subadditive and supermultiplicative, which rules out wild first-order behaviour but says nothing at the Behrend scale, where an asymptotic formula would have to live.

### Cited Findings
- [PROVEN] Green–Ruzsa: c(G) ∈ [2/7, 1/2] depends on G. — [Green–Ruzsa](https://arxiv.org/abs/math/0307142)
- [CONSENSUS — recalled formula, not re-verified] Diananda–Yap, completed by Green–Ruzsa:
  - If |G| has a prime factor ≡ 2 (mod 3), and p is the least such, the maximum is (1/3 + 1/(3p))|G|.
  - Otherwise, if 3 divides |G|, the maximum is |G|/3.
  - Otherwise (all prime factors ≡ 1 mod 3) it is (1/3 − 1/(3m))|G|, with m the exponent of G.
  - For cyclic G = Z/NZ: N/2 for even N, (N−1)/3 for N prime ≡ 1 (mod 3).
  - Small checks (derived here): Z/7Z gives 2 ({3,4}), Z/5Z gives 2 ({2,3}), Z/9Z gives 3 (residues ≡ 1 mod 3).
- [PROVEN as status] For square-difference-free sets, Ruzsa conjectured that lim log r(N)/log N exists; this is open. — [Tao 4b](https://teorth.github.io/optimizationproblems/constants/4b.html)
- [PROVEN as status] For diagonal Ramsey numbers, the existence of lim R(k)^{1/k} is open. Upper bounds: 4 − 2^{−7} (Campos–Griffiths–Morris–Sahasrabudhe 2023), then 3.7992 (2024), 3.792 (2026). Lower bound √2 (Erdős 1947). — [Tao 17a](https://teorth.github.io/optimizationproblems/constants/17a.html)
- [PROVEN] Existence-by-Fekete examples: the cap set capacity (Tao 4a) and the sunflower-free capacity (Tao 49a), both with unknown values. — [Tao 4a](https://teorth.github.io/optimizationproblems/constants/4a.html); [Tao 49a](https://teorth.github.io/optimizationproblems/constants/49a.html)
- [PROVEN] Exact cap set values are known only up to n = 6 (1, 2, 4, 9, 20, 45, 112), with no formula. — [OEIS A090245](https://oeis.org/A090245)

### Inferences
- [PROVEN, derived here] Structural constraints on r_k(N) on [N]:
  - (a) r_k(N) ≤ r_k(N+1) ≤ r_k(N)+1.
  - (b) Subadditivity: r_k(M+N) ≤ r_k(M)+r_k(N), so r_k(N)/N converges (to 0, by Szemerédi).
  - (c) Supermultiplicativity: r_k(2MN) ≥ r_k(M)·r_k(N). Proof: for A ⊂ {0..M−1} and B ⊂ {0..N−1} k-AP-free, take C = {a + 2M·b}. Each relation x_j + x_{j+2} = 2x_{j+1} splits digitwise, because |a_j + a_{j+2} − 2a_{j+1}| < 2M. So any k-AP in C forces k-APs in both A and B, which are trivial.
  - Hence u(N) := log(2N/r_k(N)) satisfies u(2MN) ≤ u(M) + u(N). Fekete gives lim u/log N = 0, which is consistent with Behrend: the "integer capacity" is exactly 1.
  - No Fekete-type lemma exists at the √(log N) scale, so the second-order constant (e.g. lim log(N/r_3(N))/√(log N), if Behrend is sharp) has no structural reason to exist. This is a precise sense in which an asymptotic formula for r_k(N) has no built-in existence mechanism, unlike the cap set capacity.
- [HEURISTIC] Erdős's "asymptotic formula" request would be ill-posed for Z/NZ-type versions of sum-free problems, because the answer depends on N's arithmetic. For r_3(Z/NZ) the factor-2 equivalence with [N] (Section 2) means at most bounded oscillation could arise, and whether it does is unknown.
- [SPECULATION] r_3(N)/F(N) might fail to converge for every "nice" F, i.e. second-order oscillation, perhaps driven by how log N interacts with the optimal Behrend dimension d ≈ √(log N). No theorem excludes this, and none of the sources discusses it.

### Gaps
- I found no published example of an extremal function on intervals [N] (for a translation-invariant pattern) proven to oscillate at leading order or to lack an asymptotic.
- No discussion was found of whether lim log(N/r_3(N))/√(log N) should exist (scope 08a/08b).
- The Diananda–Yap formula was recalled, not re-fetched.
- Whether Sidon maxima in Z/NZ are ~ √N for all N was not checked.
- Motzkin-type density problems (sets avoiding a fixed difference set; Cantor–Gordon), where the answer depends on arithmetic, were not followed.

---

## 7. The comparative map: which structural features explain the differences, contrasted with r_k(N) on [N]

### Takeaway
Four mechanisms explain the landscape:
- (A) Exact product structure plus Fekete. It turns finite witnesses into growth constants: capacities exist for F_3^n, corners in G^n and sunflowers. On [N] it pins only the trivial exponent 1.
- (B) The polynomial method (slice or partition rank, the asymptotic spectrum of tensors). It needs bounded exponent and a characteristic-p polynomial identity for the pattern. It gives power savings for three-variable patterns (cap sets, Z_4^n, tri-colored sets, sunflowers, Sárközy in F_q[t]). It is unknown for 4-APs and corners in F_2^n, and provably useless for cyclic groups (full slice rank).
- (C) Archimedean order with strictly convex spheres plus free choice of base and dimension. This is what powers Behrend/Rankin/EHPS-type lower bounds in [N] and [N]², and it is absent in F_p^n and F_q[t].
- (D) Density increment and higher-order Fourier analysis. It works in every setting but loses quasi-polynomially; it is the only tool for [N], and it is weak in F_p^n.

Translation-invariance of the pattern (coefficient sum 0) decides whether the extremal density is zero at all. "Formula-friendly" problems combine positive density or polynomial size with tight counting bounds and rigid algebraic extremizers. r_k(N) has none of these, so its asymptotic formula sits behind every barrier at once.

### Cited Findings
- [PROVEN] Fekete/product mechanism: Tao 4a (cap sets) and Tao 49a (sunflowers, including the explicit product-family proof). — [Tao 4a](https://teorth.github.io/optimizationproblems/constants/4a.html); [Tao 49a](https://teorth.github.io/optimizationproblems/constants/49a.html)
- [PROVEN] Polynomial method:
  - EG bound: [EG](https://arxiv.org/abs/1605.09223).
  - Its tightness for tri-colored sets: [KSS](https://arxiv.org/abs/1607.00047), [Pebody](https://arxiv.org/abs/1608.05740), [Peluse survey](https://arxiv.org/abs/2312.08100).
  - Its failure, so far, for 4-APs: [Peluse survey](https://arxiv.org/abs/2312.08100); [Green Problem 9](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf).
  - Its function-field success for Sárközy: [Li–Sauermann](https://arxiv.org/abs/2212.12754); [Green's list, Problem 65](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf).
  - Its failure for primes in function fields: [Green's list](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf).
- [PROVEN] Archimedean constructions:
  - Behrend with the improved constant reported by CLP: [CLP survey](https://arxiv.org/abs/2408.02328).
  - Corners: [Linial–Shraibman](https://arxiv.org/abs/2102.00421); [Green](https://arxiv.org/abs/2102.11702).
  - Their finite-field shadow, c = 1/2 classical and c > 1/2 for EHPS: [EHPS](https://arxiv.org/abs/2406.12290).
- [PROVEN] Density-increment weakness in F_p^n (Kelley–Meka gives 3^n e^{−n^c} versus EG's (3−ε)^n): [Green's list](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf); [CLP survey](https://arxiv.org/abs/2408.02328)

Comparative table. δ = log(|G|/r(G)) is the deficiency and "δ/log|G|" its normalized size; "derived" means computed here from the cited bounds.

| Setting / pattern | Best upper bound (who, when) | Best lower bound | δ window | Growth constant / asymptotic known? | Dominant mechanism |
|---|---|---|---|---|---|
| [N], 3-AP | N exp(−c(log N)^{1/9}) Bloom–Sisask 2023 (claimed 1/6−o(1), Raghavan 2026) | N exp(−C√log N), Behrend 1946, constant improved 2024 (EHPS) | (log N)^{1/9 or 1/6} ≲ δ ≲ (log N)^{1/2} | exponent 1 trivial; second-order unknown; no formula | D vs C |
| [N], k-AP, k≥4 | N/(log N)^c (k=4, Green–Tao 2017); N exp(−(log log N)^{c_k}) (LSS 2024); claimed N exp(−c_k(log N)^{ε_k}) (OpenAI 2026) | Rankin/O'Bryant-type N exp(−c(log N)^{1/⌈log₂k⌉}) (scope 03/04) | wide | no | D vs C |
| Z/NZ, 3-AP | = [N] up to factor 2 (derived) | same | same | same; arithmetic of N may enter constants | as [N] |
| F_3^n cap sets | 2.7551^n (EG 2016/17) | 2.2292^n (Lu 2026), 2.2296^n* (LaVerdi 2026) | 0.0775 ≤ δ/log|G| ≤ 0.2703 | capacity exists (Fekete), value unknown | B vs A (+computer search) |
| F_p^n, p large | ((0.8414+o(1))p)^n (EG, computed) | (cp)^n, c>1/2 (EHPS 2024) | δ/n ∈ [0.1727, <log 2] | no | B vs A |
| F_5^n, 4-AP | 5^n/n^c (Green–Tao); N^{1−c} open (Green P9(iii)) | ≥ r_3(F_5^n) > (5c)^n | c·log n ≲ δ ≲ O(n) | no | D only |
| Z_4^n, 3-AP | 3.61^n (CLP 2017) | not found | unknown | no | B |
| Tri-colored sum-free, F_p^n | EG exponent | same exponent (KSS + Norin/Pebody) | exact exponent | yes, at exponential scale | B (tight) |
| F_q[t]_{<n}, 3-AP | = F_q^n | = F_q^n | as F_q^n | as F_q^n | B |
| F_q[t], P(g)-differences | (q^n)^{1−γ} (Green 2016; Li–Sauermann) | power-type (Naslund 2022) | Θ(n) | exponent unknown | B |
| [N]², corners | N² exp(−Ω((log N)^{1/1200})) (JLLOS 2025) | N²·2^{−(1.822+o(1))√log₂N} (Green 2021) | (log N)^{1/1200} ≲ δ ≲ (log N)^{1/2} | no | D vs C |
| F_2^n×F_2^n, corners | 4^n exp(−n^{Ω(1)}) (JLLOS) | Ω(3.39^n/poly n) (CFTZ 2022) | n^{Ω(1)} ≲ δ ≲ 0.119·n log 4 | capacity exists (product), in [3.39, 4]; exponential saving open? | D vs A |
| (F_p^n)², L-shapes | p^{2n}/log_{(m)} p^n (Peluse) | not extracted | huge window | no | D |
| [N], square differences | N e^{−c√log N} (Green–Sawhney 2025); claimed N^{1−c} (OpenAI 2026) | N^{0.733412} (Beigel–Gasarch/Lewko); claimed N^{0.7580758} (2026) | if OpenAI right: Θ(log N) | exponent existence open (Ruzsa) | D/new vs modular digits |
| [N], shifted-prime differences | N^{1−c} (Green 2022), c=10^{−18} (Thorner–Zaman) | unverified (possibly N^{o(1)}) | ≥ c log N | exponent unknown | D + sieve |
| [N], Sidon | N^{1/2}+0.94304N^{1/4}+O(1) (COT 2026) | N^{1/2}(1−o(1)) (Singer) | δ = ½log N + o(1) | leading asymptotic yes; second term open (#30) | counting + algebraic extremizers |
| [N], B_h, h≥3 | c_h N^{1/h}, c_3<1.519 (Green 2001) | (1−o(1))N^{1/h} | known to O(1) | leading constant unknown | counting not tight |
| [N], sum-free | ⌈N/2⌉ | ⌈N/2⌉ | log 2 | exact | non-invariant equation |
| Z/NZ, sum-free | c(Z/NZ)N, oscillating in [1/3, 1/2] | same | O(1) | exact per N, no limit | arithmetic of N |
| 2^{[n]}, sunflower-free | 1.88988^n (Naslund–Sawin) | 1.5678684^n (2026 certificates) | linear | capacity exists, unknown | B vs A |

### Inferences
- [HEURISTIC] Deficiency gives a common scale for the whole map. Four regimes:
  - (i) δ = O(1), positive density: sum-free. Formula-friendly.
  - (ii) δ ≍ log|G|, power saving: cap sets, F_p^n with p fixed, sunflowers, Sárközy in function fields, (claimed) Sárközy in Z, shifted primes, Sidon (δ = ½ log N exactly). Here the question is a constant: a capacity or exponent.
  - (iii) δ ≍ (log|G|)^θ with 0 < θ < 1, quasi-polynomial: r_3([N]), r_k([N]), corners in [N]². Here even θ is unknown.
  - (iv) Undetermined between log log|G| and log|G|: 4-APs in F_5^n, corners in F_2^n×F_2^n (between n^{Ω(1)} and n), L-shapes.
  - Erdős #142's asymptotic formula requires δ to within o(1) in regime (iii). No member of regime (iii) or (iv) has even its θ determined. Regime (ii) problems lack their constants, and regime (i) problems have formulas. So #142 asks for a resolution two levels finer than anything achieved for any non-trivial-density analogue.
- [HEURISTIC] Methods are blind in each other's worlds:
  - The polynomial method gives nothing on Z/NZ (full slice rank).
  - Density increment gives only 3^n e^{−n^c} in F_3^n, exponentially worse than EG.
  - Behrend-type constructions give only (p/2)^n in F_p^n.
  - Every known technique therefore over-performs in its "home" world and degrades in the other. Any proof of an asymptotic formula for r_k(N) would need a method native to the archimedean, quasi-polynomial regime (iii). None exists for any member of that regime.
- [HEURISTIC/SPECULATION] Game-theoretic or abductive reading of where to attack (scope 08b and 12 may disagree). Corners in F_2^n×F_2^n and 4-APs in F_5^n are the "swing states":
  - Proving an exponential bound there (polynomial-method-style) or a Behrend-type construction there would reveal whether regime (iv) collapses to (ii) or (iii). Either outcome would sharpen the analogy map for r_k(N).
  - Results on r_3(F_p^n) in the intermediate regime n ≈ (log p)^α would show how mechanism (B) hands over to (C), the closest finite model of Behrend's d ≈ √log N trade-off.
- [SPECULATION] Normalized at fixed |G|, the "best possible" asymptotic statement in the cap set world is r(n) = (C+o(1))^n, which is itself unknown. If #142 is ever answered, the integer problem would be better understood than its finite-field model at the relevant scale. Historically that has never happened for this family: every quantitative idea first worked in F_p^n (Meshulam before Roth-type logs; Bateman–Katz before Bloom–Sisask; slice rank has no integer counterpart).

### Gaps
- No refereed source frames this four-regime classification; it is my synthesis.
- The Rankin/O'Bryant lower-bound exponent for k ≥ 4 (1/⌈log₂k⌉) was not re-verified in this scope.
- No source checked whether "corner capacity < 4" is open after JLLOS (2025).
- The (p, n) intermediate regime appears unstudied (no source found).
- The 2026 constants (cap set, Sidon, sunflower, Ruzsa exponent) are largely unrefereed, so several rows of the table carry weaker claims than they appear to.

---

## Gaps, holes and blindspots

- No local PDF tool was available, so the surveys (Peluse 2312.08100; Green's list) were read only through targeted Firecrawl extractions, and arXiv abstracts through WebFetch summaries. Details such as theorem numbers, constants and update notes may contain extraction errors.
- Two cap set lower bounds are unverified:
  - Lu (arXiv:2611.30110, 2.22920646813) and LaVerdi (GitHub, 2.2296357841): certificates not replayed.
  - The "Naslund 2024: 2.2208" figure in the CLP survey was not found anywhere else.
- X-evolve's 2.2203 (arXiv:2508.07932, cs.AI) appears only as an abstract claim; no independent check.
- Whether any improvement of the EG upper bound 2.7551 exists, even by lower-order factors, is unknown. There is no evidence of exponential improvement.
- Whether the cap set capacity C is strictly below the tri-colored exponent 2.7551 is open; no source discusses partial progress.
- Exact cap set sizes for n ≥ 7 are unknown, and the best lower values for n = 7, 8 were not cross-checked.
- For r_4(F_5^n), nothing better than p^n/n^c was found, and post-2023 work (PFR/Marton-based U^3 inverse theorems, Milićević) was not checked for improvements. Green's Problem 9(iii) (N^{1−c}) is still listed as open (Dec 2025).
- Bounds for k ≥ 5 in F_p^n beyond iterated logarithms were not identified.
- No lower bounds for 3-AP-free sets in Z_4^n or general Z_m^n beyond product or trivial constructions were found. Blasiak et al. (arXiv:1605.06702) was not read.
- The explicit constant c > 1/2 in EHPS (F_p^n) was not extracted, and the EHPS integer improvement and its constant (CLP reports C = 2√(log(24/7)·log 2) ≈ 1.848 versus Behrend's 2√(2 log 2) ≈ 2.355) were not verified. These belong to scope 03.
- Kelley–Meka's exponent is 1/12 in some sources and 1/11 in others. Raghavan 2026 (claimed 1/6 − o(1)) is unverified.
- The OpenAI claims (quasipolynomial r_k; power saving for square differences, intersective polynomials, prime arguments; sunflower conjecture; matrix multiplication exponent 9/4) were not checked beyond abstracts, LaTeX introductions and catalogue entries. Their proofs and Lean files were not inspected.
- JLLOS corners: refereeing status, its own statement of the [N]² exponent (1/1200 is from a third-party restatement), and the 2025–2026 status of exponential saving for corners in F_2^n×F_2^n.
- Shkredov's 2006 corner bound was not fetched. The Ajtai–Szemerédi, Furstenberg–Katznelson and hypergraph-removal bounds are stated from consensus.
- The best lower bounds for shifted-prime-difference-free sets are unverified; there may be a huge or unknown exponent gap.
- None of the 2026 constructions for the square-difference exponent (Krachun on arXiv; Jones, Naslund, "nütz" on GitHub, forums or Hexagon) were checked.
- Function fields: the details of Green's 2016 bound, the reported misstatement of assumptions in his published version, Kowalska 2025 and Fan–Lott 2026 were not read in full.
- The precise statement of Cilleruelo–Ruzsa–Vinuesa (the limit, the autoconvolution constant), the Johnston–Tait–Timmons B_h results, and B_2[g] limits for fixed g are not established here.
- The Diananda–Yap formula was recalled, not re-fetched. The isotropy/Chevalley–Warning and Ruzsa invariant-equation frameworks are stated as consensus without fetched sources.
- No source analyses the (p, n) intermediate regime of r_3(F_p^n), or the possible second-order oscillation of r_3(N)/F(N).
- No example on [N] of a proven leading-order non-asymptotic or oscillating extremal function was found. This is a negative search result, not a theorem.
- Blindspot (method): my mechanism explanations (no-carry box cost, ultrametric balls as subgroups, Fourier diagonalization giving full slice rank, supermultiplicativity r_k(2MN) ≥ r_k(M)r_k(N)) are elementary derivations of my own and have not been checked against literature statements. They should be refereed by another agent.
- Blindspot (sources): heavy reliance on Tao's crowd-sourced constants repository for 2025–2026 records. That repository itself marks many entries as unrefereed. I did not check every reference behind its rows.
- Blindspot (selection): Ramsey and sunflower analogies were drawn from Tao's repository, whose coverage favours problems with numeric constants. Analogues without such constants (e.g. structure of extremal sets) are under-represented here (scope 09).

## Contradictions / disputed points

- Cap set lower-bound history. CLP (Aug 2024) cite "Naslund (2024 manuscript): (2.2208)^n". Tao's table (Nov 2026) omits it and lists X-evolve's 2025 value 2.2203 as the next record after FunSearch's 2.2202. Either the Naslund manuscript is unpublished or unverified, or Tao's table is incomplete. A search found no trace of it. ([CLP](https://arxiv.org/abs/2408.02328) vs [Tao 4a](https://teorth.github.io/optimizationproblems/constants/4a.html))
- Kelley–Meka exponent: 1/12 in OpenAI's bibliography and introduction ([LaTeX](https://raw.githubusercontent.com/openai/math/main/preprints/Quasipolynomial-Bounds-for-Arithmetic-Progressions-September-23-2026/build/sections/00-introduction.tex)), 1/11 in the CLP survey ([CLP](https://arxiv.org/abs/2408.02328)). Possibly different versions (arXiv v1 versus FOCS). Unresolved; scope 02.
- FunSearch date: Tao's table and some citations say Nature 625 (2023); OEIS says Nature 625 (2024). The paper appeared online in December 2023 in the January 2024 issue. Harmless, but citation years differ.
- CLP's attribution of the Behrend-type constant C = 2√(log(24/7)·log 2) apparently mixes Behrend 1946 with the 2024 EHPS improvement (a summarization artefact or an ambiguity in the survey). Not resolved here.
- Sidon constant attribution. Carter–O'Bryant–Tao (arXiv:2610.36207) cite CHO25 as giving diam ≥ k² − 1.98183k^{3/2}, i.e. C_5a ≤ 0.990915. Tao's page says CHO25's own abstract gives 0.98183 and calls 1.98183 a slip. ([Tao 5a](https://teorth.github.io/optimizationproblems/constants/5a.html))
- Sidon "barrier" versus the lower bound: unrefereed claims that the Hou–Zhao smoothing method cannot beat 2√2/3 ≈ 0.94281 could be misread as a lower bound on C_5a. The only proven lower bound is 0.
- Square-difference exponent: Green's list (Dec 2025) says power savings with c > 0.267 are impossible (Ruzsa-era constructions). The 2026 constructions, if correct, lower that cap to c ≤ 0.2419, so the list is out of date.
- Green–Sawhney arXiv:2411.17448 has two titles and two strengths. v1 is "Improved bounds…" with exponent 1/4 − o(1); v2 is "New bounds…" with exponent 1/2. Cite v2.
- Green–Tao finite-field 4-APs: the original claimed r_4(F^n) ≪ N(log N)^{−c} had a gap, and the correct published bound ("Ia", arXiv:1205.1330) is N(log N)^{−2^{−22}}. Sources that quote only the earlier claim are wrong.
- Peluse's survey Problem 1.18 (corners in F_2^n, 4^n/n^{c'}) is effectively answered by JLLOS 2025. The survey predates it, so it is outdated, not contradictory.
- The OpenAI catalogue states the square matrix multiplication exponent is 9/4 and that "the upper bound was known". To my (possibly stale) knowledge the best proven upper bound on ω is about 2.37 > 9/4, so this claim either rests on unrefereed 2026 work or is an extraordinary error. Tangential to this scope, but it bears on how much to trust the same catalogue's additive-combinatorics claims. ([OpenAI CONTENTS](https://github.com/openai/math/blob/main/CONTENTS.md))
- Shifted primes under GRH: Green's list says c = 1/12 − o(1); Gu–Nguyên describe Green's unpublished GRH exponent as 11/12 + o(1). These are consistent (1 − 1/12 = 11/12), not contradictory, but the two phrasings are easy to confuse.
- erdosproblems.com/3 (last edited 16 Oct 2026) presents OpenAI's formalized proof of the original #3 conjecture. The page still shows "Proof claims (0)" and no explicit "solved" banner in the scrape. The status is ambiguous to an outside reader. ([erdosproblems.com/3](https://www.erdosproblems.com/3))

## Weird, opposite and distorted angles in this scope

- Same size, opposite fate: Z/3^nZ (Behrend: N^{1−o(1)}) versus F_3^n (EG: N^{0.9225}). The group order is identical. Only the exponent (n versus 3) differs, and it flips the problem between regimes.
- The model is the territory: in F_q[t], "polynomials of degree < n" is literally F_q^n. For function fields, the finite-field model of additive combinatorics is the problem itself, so its "lesson" for Z is entirely about what Z has that F_q[t] lacks: carries, order and convexity.
- Characteristic 2 makes nonsense: 3-APs collapse (x + 2d = x), so "r_3(F_2^n) = 2^n". Statements "for F_q^n" quietly need q odd. The char-2 world must study corners, Schur triples or x+y+z = 0 instead.
- The tri-colored inversion: in F_p^n the colored relaxation is solved exactly at exponential scale while the uncolored cap set problem has an exponential gap. Any method that cannot tell colored from uncolored is provably stuck at 2.7551.
- Each method is blind in the other world: polynomial method → full slice rank on cyclic groups; density increment → only 3^n e^{−n^c} on F_3^n; Behrend → only (p/2)^n on F_p^n.
- Honest versus dishonest models: the finite-field model "lied" for 3-APs (predicted power savings; Behrend says no) and apparently "told the truth" for squares (power saving in F_q[t] in 2016, claimed in Z in 2026). A speculative criterion: archimedean integer extremizers (spheres) mean the model lies; modular or digit extremizers (Ruzsa's bases) mean it tells the truth.
- Nonlinearity makes things easier: polynomial patterns with linearly independent polynomials have power savings even in the prime field F_p, while linear 3-APs there are Behrend-sized.
- Even the existence of a limit is unknown: Ruzsa's exponent for square differences; diagonal Ramsey's lim R(k)^{1/k}. By contrast the cap set and sunflower capacities exist (Fekete) and r_k on [N] has a trivially existing exponent (1). An asymptotic formula for r_k(N) would need a limit at a scale (√log N or (log N)^θ) where no existence mechanism is known.
- The "answer depends on N mod 3" effect: the maximal sum-free subset of Z/NZ depends on whether N has a prime factor ≡ 2 (mod 3), so the extremal ratio oscillates between 1/3 and 1/2. An honest example where an "asymptotic formula" in the naive sense does not exist.
- The 2025–2026 constants race forms an "uncanny valley" of certified but unreviewed mathematics. Cap set capacity (Lu; LaVerdi "prepared with AI assistance (Claude, Anthropic; OpenCode)"), Sidon's C_5a, sunflower capacity (certificates credited to "Claude (Anthropic, Claude Opus 5.5)", GPT-6.x agents, "Institute for Recursive Self Improvement"), the autocorrelation constants and Ruzsa's exponent all moved, often through GitHub certificates, Lean checks of partial steps, forum posts and new venues ("Hexagon", "Palomar"). One Tao-table record turned out not to be an upper bound at all and was corrected. Speed has outrun refereeing.
- Lower bounds are finite certificates; upper bounds and asymptotic formulas are not. AI search excels at the former, so the map is being filled asymmetrically: lower bounds rise, upper bounds stall. r_k(N) on [N] has no finite certificate that could ever establish an asymptotic statement, which makes it naturally resistant to this style of progress.
- The large-p twilight: as p → ∞, EG's base ratio stays at 0.8414·p, so the saving persists per coordinate, but the saving per unit log|G| tends to 0. Somewhere in the (p, n) plane F_p^n must morph into Z/pZ-like Behrend behaviour. That region appears unmapped.
- Corners as the missing link: corners in F_2^n×F_2^n are "integer-like" (quasi-polynomial upper, exponential lower), so they are a finite-field problem that has not yet chosen a side.
- The Erdős-problem neighbourhood moved in 2026: #3 (reciprocal sums, $5000) now carries a formalized AI proof link and quasipolynomial r_k claims; #30 (Sidon) has seen constant-chasing; #142 (asymptotic formula) is, by this map, at least two levels harder than anything achieved for any analogue in its regime.
- A nonsense-but-instructive extreme: if one defines the "capacity" of [N] via supermultiplicativity r_k(2MN) ≥ r_k(M)r_k(N), the answer is exactly 1, so the integers have "full capacity". All the difficulty of #142 sits in a correction term invisible to every product-structure tool.

## Leads not followed (and why)

- Replaying Lu's and LaVerdi's cap set certificates, and the X-evolve admissible sets: out of time and compute budget. Best suited to scope 05 (computation) or an audit agent.
- Reading the OpenAI proofs or Lean files (lean/docs/159.md, 182.md, 379.md; ComparatorChallenges/ErdosReciprocal.lean): out of scope (04/10) and too large. Flagged as essential cross-checks.
- Raghavan (arXiv:2603.27045) "Improved Bounds for 3-Progressions": scope 02.
- EHPS explicit constants and Hunter's "New lower bounds for r_3(N)" (arXiv:2401.16106): scope 03.
- Blasiak–Church–Cohn–Grochow–Naslund–Sawin–Umans (arXiv:1605.06702) on Z_m^n and matrix multiplication, and Christandl–Vrana–Zuiddam asymptotic-spectrum points (arXiv:1709.07851): connections scope (07). Not read.
- Tri-colored sum-free sets in Z/NZ and the arithmetic triangle-removal regime (where colored versions may be harder than r_3 in integers, the opposite of F_p^n): no source fetched; possible "opposite" phenomenon worth checking.
- Random and sparse analogues (Kohayakawa–Łuczak–Rödl; Conlon–Gowers; Schacht), Roth in the primes (Green 2005), random common differences (Green's Problem 10; Briët–Castro-Silva 2023 per Green's list): adjacent but outside the "extremal function asymptotics" core. Partially seen in Green's list only.
- The no-three-in-line problem in the n×n grid (Guy–Kelly conjectured constant π/√3): an archimedean-grid analogue of cap sets ("no three collinear"). Not fetched; promising as a "same condition, archimedean versus finite-field geometry" contrast.
- Line-free sets in F_p^n ("Maximal line-free sets in F_p^n", arXiv:2310.03382) and the density Hales–Jewett connection (OEIS A156989): k = p APs are full lines. Not read.
- Motzkin and Cantor–Gordon densities for sets avoiding a fixed finite difference set: an arithmetic-dependent extremal function. Not pursued for time.
- Sidon sets in Z/NZ for all N, and B_2[g] fixed-g limits: would refine KQ6. Not pursued.
- Peluse–Prendiville–Shao (multidimensional nonlinear Roth, popular differences; tower-type necessary for linear 3-APs): relevant to "opposite" phenomena. Only seen in a snippet.
- Gowers–Milićević and Milićević quasi-polynomial U^4 inverse theorems in F_p^n, and Gowers–Green–Manners–Tao (PFR) consequences for r_4(F_p^n): would update KQ2. Not checked for time.
- The Erdős-problems database neighbourhood (#139, #140, #30, sum-free and Sárközy entries): scope 10.
- Function-field Green–Tao (Lê, irreducible polynomials in AP) and the Lê–Liu–Wooley line: tangential.
- arXiv:2605.16216 (Adajar et al., intersective polynomial differences), arXiv:2610.07765 (Fan–Lott 2026, integers) and arXiv:2608.19525 (shifted-prime polynomial progressions): seen only as citations. Would refine KQ4.
