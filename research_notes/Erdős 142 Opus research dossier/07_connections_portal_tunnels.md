# 07 — Portal tunnels: where r_3(N) / r_k(N) and Behrend-type constructions enter or come from other fields (Erdős #142)

Scope: researcher 07 of the Opus dossier (connections to other fields). Date of research: 2026-11-29. Method: about 33 tool calls (Parallel web search and fetch, alphaXiv discovery, one local Python arithmetic check). The sources are mostly primary: arXiv abstract and HTML pages, ECCC, Annals, JEMS, Discrete Analysis, DROPS/LIPIcs, ACM DL and author PDFs. Training data was not trusted for anything dated 2024–2026; every 2026 item below was seen in a fetched page.

Epistemic tags: **[PROVEN]** means published or posted with a proof, citation given. "(preprint)" means not yet refereed. **[CONSENSUS]** means the experts' standard view. **[HEURISTIC]** is a plausible argument that is not a theorem. **[SPECULATION]** is a guess. **[UNVERIFIED]** means I could not confirm it from a primary source. Bullets under "Inferences" are my own reasoning. They are flagged and must not be read as literature claims.

Cross-links to the other researchers: 02 (k=3 upper bounds: Kelley–Meka, Bloom–Sisask, Raghavan), 03 (constructions: Behrend, Elkin, EHPS, Hunter), 04 (k≥4 and r_k/r_{k+1}), 05 (computation and AI search), 06 (analogues such as F_p^n and cap sets), 08a (what "asymptotic formula" means), 09 (structure and counting), 10 (erdosproblems database and AI activity), 12/13 (divergent ideas and critique).

## Conventions and constants (arithmetic checked locally with Python 3.12)

Lower bounds are written two ways. The base-2 form is N·2^{−C√(log₂N)}. The natural form is N·exp(−c√(ln N)), with c = C·√(ln 2). The conversions below are my own computation, not a source.

| Construction (object) | base-2 constant C | natural constant c | Source of C |
|---|---|---|---|
| Behrend 1946 (3-AP-free) | 2√2 ≈ 2.8284 | 2√(ln 4) ≈ 2.3548 | [EHPS arXiv 2406.12290](https://arxiv.org/abs/2406.12290) |
| Hunter 2024 (3-AP-free) | 2√(log₂(32/9)) ≈ 2.7056 | ≈ 2.2526 | [Hunter arXiv 2401.16106](https://arxiv.org/html/2401.16106v3) |
| Elsholtz–Hunter–Proske–Sauermann 2024 (3-AP-free) | 2√(log₂(24/7)) ≈ 2.6665 | 2√(ln(24/7)) ≈ 2.2200 | [EHPS](https://arxiv.org/pdf/2406.12290) |
| Corners from Behrend (via x−y∈A) | 2√2 ≈ 2.828 | 2.3548 | [Linial–Shraibman](https://arxiv.org/pdf/2102.00421) |
| Linial–Shraibman 2021 (corners) | 2√(log₂ e) ≈ 2.4022 | exactly 2 | [Linial–Shraibman](https://arxiv.org/html/2102.00421v2) |
| Green 2021 (corners) | 2√(2·log₂(4/3)) ≈ 1.8222 | ≈ 1.5171 | [Green arXiv 2102.11702](https://arxiv.org/abs/2102.11702) |

Note: the corner constant (1.822) is now much better than the best 3-AP constant (2.667). The two-dimensional "harder" object has denser known extremal examples. See the weird angles section.

---

## 0. Objective: the full portal map (direction of dependence, and what an asymptotic formula or a better order of magnitude would change)

### Takeaway
At least 20 distinct portals connect r_3/r_k to other fields. Almost all of them transfer only the shape of the bound, meaning the order of magnitude of log(N/r_k(N)). They never transfer a multiplicative (1+o(1)) asymptotic. An Erdős-142-style formula r_k(N) ~ f(N) is therefore below the resolution of every known portal. By contrast, a better order of magnitude would settle concrete open problems elsewhere. One example: a proof that r_3(N) ≤ N·exp(−c√log N) would give w(3,k) = k^{Θ(log k)} and W(3,r) = exp(Θ((log r)²)). The ω-portal is historically central (Coppersmith–Winograd). It needed only r_3(M) ≥ M^{1−o(1)}, and the 2026 claimed bound ω ≤ 9/4 appears to bypass 3-AP-free sets entirely.

### Cited Findings (portal table; each row is detailed in sections 1–9)

| # | Portal (field) | Direction | What crosses | Status and key sources |
|---|---|---|---|---|
| P1 | (6,3)-problem / induced matchings / triangle removal (graph theory) | r_3 lower bounds → RS constructions; removal upper bounds → Roth (weak) | f^{(3)}(n,6,3) = Ω(n·r_3(n)); Behrend → δ_TRL ≤ ε^{c log 1/ε} | [PROVEN] [Conlon–Fox survey](https://www.its.caltech.edu/~dconlon/RemSurvey.pdf), [Fox 2011](https://annals.math.princeton.edu/wp-content/uploads/annals-v174-n1-p17-p.pdf) |
| P2 | Property testing, dense graphs | Behrend → lower bounds | superpolynomial (1/ε)^{Ω(log 1/ε)} query bound for triangle-freeness | [PROVEN] [Gishboliner–Shapira survey](https://arxiv.org/pdf/2508.16878), [Alon–Fox](https://web.math.princeton.edu/~nalon/PDFS/testeasy2.pdf) |
| P3 | Property testing, general and sparse graphs | Behrend (random Behrend/Cayley graphs) → lower bounds | Ω(n^{1/3}) | [PROVEN] [Alon–Kaufman–Krivelevich–Ron](https://collaborate.princeton.edu/en/publications/testing-triangle-freeness-in-general-graphs/) |
| P4 | Arithmetic property testing in F_2^n / F_p^n | not integer r_3; cap-set or slice-rank technology; CW puzzles → lower bounds | δ = (ε/3)^{C_p}, tight; C_2 ≈ 13.239 | [PROVEN] [Fox–Lovász](https://arxiv.org/abs/1606.01230), [Fu–Kleinberg](https://drops.dagstuhl.de/storage/00lipics/lipics-vol028-approx-random2014/LIPIcs.APPROX-RANDOM.2014.669/LIPIcs.APPROX-RANDOM.2014.669.pdf) |
| P5 | 3-party NOF Exactly-N (communication) | r_3 → corners → protocols (upper bounds); corners upper bounds → NOF lower bounds; protocols → corner constructions (reverse) | CFL equivalence | [PROVEN] [JLLOS](https://arxiv.org/pdf/2504.07006), [Linial–Shraibman](https://arxiv.org/pdf/2102.00421) |
| P6 | Number-in-hand Equality with a k-AP promise | equivalent to the k-AP-free coloring number of [N] | coloring ↔ density up to an O(log N) factor | [PROVEN] [Hambardzumyan–Pitassi–Sherif–Shirley–Shraibman](https://eccc.weizmann.ac.il/report/2023/138/download) |
| P7 | k-party NOF Exactly-N | Rankin-type r_k constructions → (k−1)-dimensional corners → protocols | (log N)^{1/⌈log k⌉} shapes | [PROVEN] [HPSSS ITCS'24](https://drops.dagstuhl.de/storage/00lipics/lipics-vol287-itcs2024/LIPIcs.ITCS.2024.58/LIPIcs.ITCS.2024.58.pdf) |
| P8 | Explicit randomized vs deterministic NOF separation | the Kelley–Meka technique → TCS | (log N)^{1/3}, later (log N)^{1/2} | [PROVEN] [KLM](https://eccc.weizmann.ac.il/report/2023/124) |
| P9 | Matrix multiplication (laser method) | r_3 lower bound (M^{1−o(1)}) → ω upper bounds | Salem–Spencer hashing | [PROVEN] [CW 1990](https://deltadbu.github.io/UCAS_algorithm_course/Lectures/Lec5-Matrix-Multiplication-Coppersmith-Winograd1990.pdf); the 2026 ω ≤ 9/4 does not use it ([Shpilka ECCC TR26-281](https://eccc.weizmann.ac.il/report/2026/281/)) |
| P10 | Group-theoretic matrix multiplication | cap sets (F_p^n) and skew corners → limits on approaches | STPP obstructions | [PROVEN] [Blasiak et al.](https://arxiv.org/html/1605.06702v2), [Jaber–Lovett–Ostuni](https://arxiv.org/abs/2404.07380) |
| P11 | van der Waerden W(3,r), w(3,k), W(k,r) (Ramsey) | r_k upper → W upper; r_k lower → W lower (random translates) | quasi-polynomial in r for k=3 | [PROVEN] [Fox–Hunter 2026](https://arxiv.org/html/2606.02541v1), [Cao 2026](https://arxiv.org/abs/2609.31798) |
| P12 | Primes (Green; Green–Tao) | integer bounds (black box) → relative density bounds via transference | 3-APs in primes still (log log N)^{−1+o(1)} | [PROVEN] [Naslund](https://arxiv.org/pdf/1302.2299); [Teräväinen–Wang 2026](https://arxiv.org/pdf/2603.09281) |
| P13 | Dense model theorem ↔ complexity and crypto | methodological (min-max, Hahn–Banach, hardcore lemma) | no dependence on r_k values | [PROVEN] [RTTV](https://eccc.weizmann.ac.il/report/2008/045), [Gowers](https://arxiv.org/html/0811.3103v1) |
| P14 | Ergodic theory | Furstenberg correspondence (qualitative equivalence); Behrend/Ruzsa → Khintchine counterexamples | μ(A)^l bounds fail for 5 terms | [PROVEN] [BHK + Ruzsa appendix](https://people.math.osu.edu/bergelson.1/BHK.pdf), [Fox–Pham–Zhao](https://ems.press/content/serial-article-files/33006) |
| P15 | Density Hales–Jewett / Moser numbers (Ramsey) | Behrend → DHJ lower bounds | c_n ≥ 3^{n−O(√log n)} | [PROVEN] [Polymath](https://annals.math.princeton.edu/wp-content/uploads/annals-v175-n3-p06-p.pdf) |
| P16 | Brown–Erdős–Sós / hypergraph Turán "no exponent" | Behrend → n^{2−o(1)} lower bounds | (6,3) ⇔ 3-AP-free | [PROVEN] [Erdős–Frankl–Rödl via citation](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/7E8DA3A9D3E58398A00D991F7830D14A/S0008414X25000021a.pdf/on_the_k_text2_kproblem_of_brown_erdos_and_sos_for_k_567.pdf), [MathWorld BES](https://mathworld.wolfram.com/Brown-Erdos-SosConjecture.html) |
| P17 | Streaming and dynamic matching (algorithms) | RS-graph density ↔ space and update time (both directions) | RS(n), ORS(n) | [PROVEN] [Assadi SODA'22](https://par.nsf.gov/servlets/purl/10314131), [ABKL STOC'23](https://dl.acm.org/doi/10.1145/3564246.3585110) |
| P18 | Combinatorial BMM and triangle detection (fine-grained) | the Kelley–Meka grid-regularity technique → algorithms | n³/2^{Ω((log n)^{1/7})} | [PROVEN] [Abboud–Fischer–Kelley–Lovett–Meka](https://dl.acm.org/doi/10.1145/3618260.3649696) |
| P19 | CSP approximability and hardness of approximation | restricted 3-APs, DHJ(3) inverse theorems | (log log log n)^{−c}, (log⁴ n)^{−c} | [PROVEN] [Bhangale–Khot–Minzer](https://arxiv.org/html/2308.06600v2), [BKLM](https://arxiv.org/abs/2411.15137) |
| P20 | Coding theory | caps ⇔ distance-4 linear codes (finite fields); Szemerédi with random differences ↔ LDCs | not integer r_3 | [PROVEN] [Bierbrauer–Edel](http://www.yvesedel.de/Papers/RCap.pdf), [Briët–Dvir–Gopi](http://www.theoryofcomputing.org/articles/v015a012), [Dahia 2026](https://arxiv.org/abs/2610.18859) |
| P21 | Information theory (shared channels, coded caching, Shannon capacity of hypergraphs) | RS-graph constructions → protocols; corners as capacity | AMS graphs | [PROVEN] [Alon–Moitra–Sudakov](https://ems.press/content/serial-article-files/31906), [Shanmugam–Tulino–Dimakis](https://arxiv.org/html/1701.07115v1), [CFTZ](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ITCS.2022.48) |
| P22 | High-dimensional geometry (spheres, annuli, tori, quadratic forms) | geometry → constructions for r_3, corners, w(3,k) | strict convexity, lattice points on spheres | [PROVEN] [Elkin](https://www.cs.bgu.ac.il/~elkinm/progfree.pdf), [Hunter torus](https://arxiv.org/pdf/2209.10012), [Cao](https://arxiv.org/html/2609.31798v1) |

### Inferences (what an asymptotic formula vs a better order of magnitude would change)
- **[INFERENCE/HEURISTIC] Resolution limit.** Every portal I found acts through one of the following:
  - a coloring number, which equals N/r_k up to an O(log N) tiling factor ([HPSSS](https://eccc.weizmann.ac.il/report/2023/138/download));
  - a threshold "first N with r_k(N) < N/r";
  - the exponent shape of a density bound.
  
  None of them can tell r_3(N) ~ f(N) apart from r_3(N) ~ 2f(N). Even exact knowledge of r_3 fixes log χ_3(N) only up to O(log log N). An asymptotic formula in Erdős's literal sense would therefore change nothing visible in TCS beyond what the correct exponent shape already gives. This is a structural blindspot of the portals, not of the problem.
- **[INFERENCE] What a Behrend-shaped upper bound r_3(N) ≤ N·exp(−c√ln N) would change** (only the order of magnitude in the exponent is needed):
  - (a) w(3,k) ≤ k^{(1+o(1))ln k/c²}. With Cao's 2026 lower bound w(3,k) ≥ k^{Ω(log k)} this gives **w(3,k) = k^{Θ(log k)}**, which is Green's conjectured shape (sources in §5).
  - (b) **W(3,r) = exp(Θ((log r)²))**, matching the Behrend-based lower bound.
  - (c) The canonical tester for 3-AP-freeness of a subset of Z_N would need exp(Θ((log 1/ε)²)) queries.
  - (d) CW's base size would be M_ε = exp(Θ(ε^{−2})).
  - (e) The number-in-hand complexity of Equality with a 3-AP promise would be Θ(√log N).
  - (f) The first 3-recurrence time in ergodic theory would be exp(Θ((log 1/α)²)) (see §7).
  
  It would **not** change: the RS / triangle-removal tower-vs-quasi-polynomial gap (needs graph methods); the 3-party NOF Exactly-N bounds (these need corners, and Green's corner construction already beats any Behrend-shaped r_3 with c ≥ 1.517 in natural form); ω (only M^{1−o(1)} is used); finite-field portals (separate exponential-scale theory).
- **[INFERENCE] A full asymptotic formula** r_3(N) = N·exp(−(c+o(1))√ln N), with c known, would give the leading constants:
  - ln W(3,r) = (1+o(1))(ln r)²/c²;
  - ln w(3,k) ≤ (1+o(1))(ln k)²/c²;
  - M_ε = exp((c²+o(1))/ε²);
  - the exponent constant 1/c² in the RS-blow-up lower bound δ_TRL(ε) ≤ ε^{(1/c²+o(1))ln(1/ε)}.
  
  For reference, my arithmetic gives 1/c² ≈ 0.180 with Behrend's constant and ≈ 0.203 with EHPS's.
- **[INFERENCE] For k ≥ 4,** an order-of-magnitude theorem r_k(N) = N·exp(−Θ((log N)^{1/⌈log₂k⌉})) (Rankin shape) would make W(k,r) = exp(Θ((log r)^{⌈log₂ k⌉})) quasi-polynomial in r for every fixed k. Today the upper bounds for k ≥ 5 are about 2^{2^{(log r)^{c_k}}} ([vdW survey](https://arxiv.org/html/2603.25922v1)).

### Gaps
- I found no source that states the "resolution limit" observation or the consequences (a)–(f) explicitly. They are my derivations from standard averaging, density and tiling arguments, and each needs a careful write-up before it is relied on.
- I did not check whether the Elsholtz–Hunter–Proske–Sauermann (EHPS) constant improvement has been propagated in print to RS graphs, removal lower bounds, W(3,r) or NOF. It propagates automatically, but no paper confirming this was found.

---

## 1. Ruzsa–Szemerédi (6,3) theorem, induced matchings, triangle removal, and Fox's bound

### Takeaway
The (6,3)/RS problem is a graph relative of r_3 whose state is far worse than r_3's:
- 3-AP-free sets give dense RS graphs, so Behrend gives RS(n) ≥ n²/e^{O(√log n)};
- the best upper bound comes only from Fox's removal lemma, a tower of height O(log 1/ε);
- Kelley–Meka-type quasi-polynomial bounds are not known for RS or triangle removal.

The dependence runs r_3 → RS for constructions, and RS/removal → r_3 for (very weak) upper bounds.

### Cited Findings
- [PROVEN] The triangle removal lemma (Ruzsa–Szemerédi) implies Roth's theorem. Solymosi showed it also implies the Ajtai–Szemerédi corners theorem. The graph removal lemma (Erdős–Frankl–Rödl) has many applications, including in TCS. — [Fox, Annals 174 (2011) 561–579](https://annals.math.princeton.edu/wp-content/uploads/annals-v174-n1-p17-p.pdf)
- [PROVEN] **Fox's bound** (Theorem 1): for each graph H on h vertices, if δ^{−1} is a tower of twos of height 5h⁴·log ε^{−1}, then every n-vertex graph with at most δn^h copies of H can be made H-free by removing εn² edges. The regularity proof necessarily gives a tower of height polynomial in ε^{−1}. — [Fox 2011](https://annals.math.princeton.edu/wp-content/uploads/annals-v174-n1-p17-p.pdf)
- [PROVEN] RS observed f^{(3)}(n,6,3) = Ω(r_3(n)·n). Behrend therefore gives graphs with ε^{c·log ε^{−1}}·n³ triangles that cannot be made triangle-free by removing fewer than εn² edges. The quasi-polynomial lower bound δ^{−1} ≥ ε^{−c·log ε^{−1}} "remains the best known". — [Conlon–Fox, "Graph removal lemmas" survey](https://www.its.caltech.edu/~dconlon/RemSurvey.pdf)
- [PROVEN] Status per Fox–Zhao, who write δ_TRL(ε) for the best δ: the upper bound on δ_TRL(ε)^{−1} is a tower of height O(log 1/ε) (Fox); only a slightly superpolynomial lower bound (1/ε)^{c·log(1/ε)} is known, from Behrend. They also show the least M in the "triangle-free lemma" (ε-approximate homomorphism to a triangle-free graph on M vertices) grows faster than exponential in any polynomial of ε^{−1}. — [Fox–Zhao, CPC 31 (2022) 721–736](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/A0618B680623DD624744FA294C9F2504/S0963548321000572a.pdf/removal-lemmas-and-approximate-homomorphisms.pdf)
- [PROVEN] A is 3AP-free if and only if the associated 3-uniform hypergraph is (6,3)-free. Behrend gives (6,3)-free hypergraphs with n²·e^{−c√ln n} edges. The induced-matching theorem (a union of n induced matchings has o(n²) edges) implies both the (6,3)-theorem and Roth. — [H. Liu lecture notes (IBS 2021)](https://www.ibs.re.kr/ecopro/wp-content/uploads/2022/03/topic-comb-lecture7.pdf)
- [PROVEN] RS-graph regimes. An (r,t)-RS graph is an edge-disjoint union of t induced matchings, each of size r. Ruzsa–Szemerédi via Behrend give r = e^{−c√log n}·n and t = n/3. When r is linear in n, it is open whether t = n^ε is possible; the best construction (Fischer et al.) has r = n/3 and t = n^{c/log log n}. — [Conlon–Fox survey](https://www.its.caltech.edu/~dconlon/RemSurvey.pdf)
- [PROVEN] Alon–Moitra–Sudakov constructed graphs on N vertices with C(N,2) − o(N²) edges decomposable into induced matchings of size N^{1−o(1)}. They also covered K_N by two graphs, each a union of at most N^{2−δ} induced matchings with δ > 0.076, disproving Meshulam's conjecture. Prop. 3.1: an (r,t)-RS graph yields a graph on N+t vertices with at least 3rt/2 edges in which every edge lies in exactly one triangle, so at least rt/2 edges must be deleted while only rt/2 triangles exist. — [AMS, JEMS 15 (2013) 1575–1596](https://ems.press/content/serial-article-files/31906)
- [PROVEN] Fox–Huang–Sudakov treat linear-size induced matchings (r = cn): for c > 1/4 the maximum t is a constant depending on c, and t = O(n/log n) for c between 1/5 and 1/4. They remark that for both RS and Roth "the best known lower bound… is still essentially n/e^{O(√log n)}". They call it "very interesting" whether an RS analogue of the N/log^{1−o(1)} Roth bound holds. — [Fox–Huang–Sudakov arXiv 1512.07852](https://arxiv.org/pdf/1512.07852)
- [PROVEN] In the linear-matching regime, n^{Ω(1/log log n)} ≤ RS(n) ≤ n/2^{O(log* n)}, and "closing this (large) gap… has remained a notoriously difficult problem". — [Assadi, SODA 2022](https://par.nsf.gov/servlets/purl/10314131)
- [PROVEN] Brown–Erdős–Sós generalizes (6,3): the case e = 3 is Ruzsa–Szemerédi. A 2026 preprint by Kong–Shangguan–Wang constructs n² exp(−C(ln n)^{2/3}) hyperedges with every six hyperedges spanning at least ten vertices, the (9,6)-type case, listed as Erdős problem 1178. — [MathWorld BES page (secondary; cites arXiv 2611.05261)](https://mathworld.wolfram.com/Brown-Erdos-SosConjecture.html)
- [PROVEN] BES is resolved for triple systems coming from groups. — [Nenadov–Sudakov–Tyomkyn](https://people.math.ethz.ch/~sudakovb/BES-conjecture-groups.pdf) and [Long, CPC 2020](https://www.cambridge.org/core/journals/combinatorics-probability-and-computing/article/abs/note-on-the-brownerdossos-conjecture-in-groups/49D3255FFDE30567D42A31F16362C886)
- [PROVEN] Shapira–Tyomkyn give a new approach that reduces BES, up to an additive constant, to a variant of another extremal conjecture; previous methods gave e + O(log e/log log e) vertices. — [Shapira–Tyomkyn, Israel J. Math. 267 (2025)](https://link.springer.com/article/10.1007/s11856-025-2714-5)

### Inferences
- [INFERENCE] The direction is asymmetric. Any improvement of r_3 lower bounds, including EHPS's C = 2.667, propagates at once to better RS graphs and slightly better removal-lemma lower bounds. By the blow-up construction, δ_TRL(ε) ≤ ε^{(1/c²+o(1))·ln(1/ε)} with c the natural-log constant, so EHPS moves 1/c² from ≈ 0.180 to ≈ 0.203. In the other direction, the huge improvement of r_3 upper bounds (Kelley–Meka and successors) does not transfer to RS. The arithmetic structure (Bohr sets, almost periodicity) that KM exploit has no analogue in general graphs.
- [HEURISTIC] An asymptotic formula for r_3 would not settle RS(n) or δ_TRL(ε). Only the lower-bound constants inside the Behrend-blow-up family would be fixed.
- [SPECULATION] If RS(n) were eventually shown to be n²/exp((log n)^{Ω(1)}), the "graph proof of Roth" would recover quasi-polynomial Roth bounds. Nothing in the literature I saw suggests this is near.

### Gaps
- Whether any 2024–2026 work improves Fox's tower height O(log 1/ε) for triangle removal: none found. The 2022 Fox–Zhao and 2025 Gishboliner–Shapira statements suggest no improvement. [UNVERIFIED for late 2026]
- I did not read Ruzsa–Szemerédi 1978 or Fischer et al. 2002 (the n^{c/log log n} construction) directly, so it is unknown to me whether the FLN+02 construction is Behrend-type.
- Kong–Shangguan–Wang (arXiv 2611.05261) was seen only through MathWorld. Its exp(−C(ln n)^{2/3}) shape, reminiscent of Rankin-type exponents, is unverified.

---

## 2. Property testing: Alon's Behrend lower bound; arithmetic testing; newer consequences of Kelley–Meka

### Takeaway
In dense graphs, Behrend makes triangle-freeness provably not polynomially testable: (1/ε)^{Ω(log 1/ε)} queries are needed, against a tower-type upper bound. In F_p^n the analogous question was settled polynomially and tightly with the cap-set and slice-rank technology; matrix-multiplication constructions supply the matching lower bounds. I found no published property-testing theorem derived from Kelley–Meka. The natural one (testing 3-AP-freeness in Z_N) follows from Varnavides averaging and is stated below only as my inference.

### Cited Findings
- [PROVEN] The triangle removal lemma is equivalent to strong testability of triangle-freeness: the tester samples about 2/δ triples. From Behrend, δ ≤ ε^{c·log(1/ε)}, so any one-sided tester needs at least d/2 queries with d ≥ (3δ)^{−1/3}. — [Alon–Fox, "Easily testable graph properties"](https://web.math.princeton.edu/~nalon/PDFS/testeasy2.pdf)
- [PROVEN] Alon proved a superpolynomial dependence on 1/ε is necessary for testing H-freeness for every non-bipartite H; bipartite H need O(1/ε) queries. Alon observed that testing triangle-freeness is "intimately related" to dense 3-AP-free sets. His one-sided lower bound was extended to two-sided error. In general (sparse or intermediate) graphs, Alon–Kaufman–Krivelevich–Ron prove Ω(n^{1/3}) lower bounds using random Behrend graphs (Cayley-graph variants), and show such graphs are quasi-random on fairly small vertex subsets. — [Alon–Kaufman–Krivelevich–Ron, SODA 2006 (PDF)](https://web.math.princeton.edu/~nalon/PDFS/tri.pdf); [Princeton record](https://collaborate.princeton.edu/en/publications/testing-triangle-freeness-in-general-graphs/)
- [PROVEN] Ruzsa–Szemerédi implicitly proved that triangle-freeness cannot be tested with polynomial sample complexity: q_P(ε) ≥ (1/ε)^{Ω(log(1/ε))}, via Behrend's n·e^{−O(√log n)} set. The survey's central question is which properties are polynomially testable. — [Gishboliner–Shapira, "Polynomial Property Testing", arXiv 2508.16878 (2025)](https://arxiv.org/pdf/2508.16878)
- [PROVEN] For triangle-freeness of Boolean functions on F_2^n, Bhattacharyya–Xie gave the first nontrivial lower bounds:
  - (1/ε)^{4.847…} for the canonical tester (three functions);
  - (1/ε)^{3.409…} for a single function;
  - (1/ε)^{2.423…} and (1/ε)^{1.704…} for general one-sided testers.
  
  They note that Alon's graph technique "does not seem to apply" in the algebraic case. — [Bhattacharyya–Xie, ECCC TR09-066](https://eccc.weizmann.ac.il/report/2009/066)
- [PROVEN] Fu–Kleinberg improved the lower bound to (1/ε)^{6.619} "by way of a combinatorial construction called uniquely solvable puzzles that was at the heart of Coppersmith and Winograd's… matrix multiplication algorithm". — [Fu–Kleinberg, APPROX-RANDOM 2014](https://drops.dagstuhl.de/storage/00lipics/lipics-vol028-approx-random2014/LIPIcs.APPROX-RANDOM.2014.669/LIPIcs.APPROX-RANDOM.2014.669.pdf)
- [PROVEN] **Fox–Lovász tight bound:** in F_p^n one can take δ = (ε/3)^{C_p}, and necessarily δ ≤ ε^{C_p−o(1)}. Here C_2 = 1 + 1/(5/3 − log₂3) ≈ 13.239 and C_3 ≈ 13.901 (both recomputed locally). The proof uses the essentially sharp tri-colored sum-free bound of Kleinberg–Sawin–Speyer, Norin and Pebody. That bound builds on Croot–Lev–Pach, Ellenberg–Gijswijt and Blasiak–Church–Cohn–Grochow–Naslund–Sawin–Umans, the last being a matrix multiplication paper. The matching lower bound is the Fu–Kleinberg construction. — [Fox–Lovász arXiv 1606.01230 (Adv. Math. 2017)](https://arxiv.org/abs/1606.01230); [full text](https://arxiv.org/pdf/1606.01230)
- [PROVEN] Bhangale–Khot–Liu–Minzer's inverse theorems, the same work that gives "reasonable bounds" for DHJ(3), have stated applications to property testing (an analysis of the Dinur–Golubev direct-sum tester in the low-soundness regime) and to hardness of approximation. — [FOCS 2025 abstract](https://www.computer.org/csdl/proceedings-article/focs/2025/713200b672/2dXXNQ3y4mY)

### Inferences
- [INFERENCE] **Testing 3-AP-freeness of a single subset of Z_N** with the canonical tester (pick x and d at random; check x, x+d, x+2d). If A is ε-far from 3-AP-free, then |A| ≥ εN. By Varnavides averaging with the best upper bounds (Raghavan's (log N)^{1/6−o(1)} or Bloom–Sisask's (log N)^{1/9}), A has at least exp(−O((log 1/ε)^{6+o(1)}))·N² 3-APs. A blow-up of a Behrend set shows some ε-far sets have only exp(−Ω((log 1/ε)²))·N² 3-APs. So the query complexity is exp((log 1/ε)^{θ}) with θ between 2 and 6+o(1). An order-of-magnitude r_3 theorem would make θ = 2. I found no paper stating this; it may be folklore.
- [INFERENCE] The removal problem with three sets (A, B, C ⊂ Z_N with few solutions to a+b=2c) is not trivially implied by Kelley–Meka. Its bound in Z_N is unknown to me; F_p^n has Fox–Lovász polynomial bounds.
- [HEURISTIC] Dense-graph testing (P2) depends on RS, not on r_3, so a formula for r_3 changes only the constant in Alon's lower bound. Arithmetic testing in F_p^n (P4) is decoupled from integer r_3 entirely.

### Gaps
- No primary source found for "newer consequences of Kelley–Meka" in property testing. I searched three phrasings; the gap may be real or a search failure.
- Alon 2002 ("Testing subgraphs in large graphs", Random Structures & Algorithms 21 (2002) 359–370) was cited only through secondary sources. The exact form of its lower bound, (c/ε)^{c·log(c/ε)}, is [UNVERIFIED] by me.
- Whether a quasi-polynomial removal lemma holds for three sets in Z_N (Green's arithmetic removal in cyclic groups) is unknown to me.

---

## 3. Number-on-forehead communication: CFL 1983, corners, Exactly-N, KLM, the Linial–Shraibman reverse direction, and k parties

### Takeaway
This is the richest portal and it runs in both directions:
- CFL: the deterministic NOF complexity of 3-party Exactly-N is equivalent to the corner-free coloring number of [N]².
- Constructions: a 3-AP-free set A gives a corner-free set {(x,y): x−y ∈ A}, so Behrend gives O(√log N) protocols. Linial–Shraibman then went the other way, turning better protocols into the first corner constructions that beat Behrend; Green's refinement reaches density 2^{−1.822√log₂N}.
- Lower bounds: corner upper bounds give NOF lower bounds. Since 2025, Jaber–Liu–Lovett–Ostuni–Sawhney's (JLLOS) quasi-polynomial corners theorem gives Ω((log N)^{Ω(1)}) lower bounds, and Kelley–Lovett–Meka gave an explicit (log N)^{1/3} separation using KM technology.
- r_3 itself has an exact communication shadow: the number-in-hand (NIH) complexity of Equality under a 3-AP promise.

### Cited Findings
- [PROVEN] CFL (STOC 1983) introduced the NOF model and Exactly-N. They prove lower bounds through Ramsey coloring numbers: protocols must separate "forbidden k-patterns", corners when k = 3. Their upper bound is a protocol with ⌈log χ_k(n)⌉ + k bits. — [CFL "Multi-party protocols" text (scan hosted by Gasarch)](https://www.cs.umd.edu/~gasarch/BLOGPAPERS/multiparty-vdw.pdf); [Gasarch notes: d ≤ lg χ + O(1)](https://www.cs.umd.edu/~gasarch/BLOGPAPERS/multiupperblog.pdf)
- [PROVEN] The 3-NOF complexity of Exactly-N is O(√log N) through Behrend, and Exactly-N for three players is equivalent to the size of corner-free S ⊆ [N]². NOF lower bounds for k = ω(log n) players would imply breakthrough circuit lower bounds. — [JLLOS ECCC TR25-047 text](https://eccc.weizmann.ac.il/report/2025/047/download/)
- [PROVEN] Beigel–Gasarch–Glenn: for k = 3, CFL obtained an O(√n) upper bound and an ω(1) lower bound (n = bit length). BGG obtained an upper bound k + O(n^{1/(k−1)}) for general k ≥ 3 and a lower bound Ω(log log n) for k = 3. — [BGG](https://www.cs.umd.edu/~gasarch/papers/multicomm.pdf)
- [PROVEN] Linial–Pitassi–Shraibman (ITCS 2019) gave explicit protocols in which Alice announces a guessed carry vector, with cost balanced at d = O(√log N). Linial–Shraibman then avoided sending the whole carry vector. — [Shirley, BIRS 2022 slides](https://www.birs.ca/workshops/2022/22w5124/files/Morgan%20Shirley/talk.pdf)
- [PROVEN] **The reverse direction (protocols → constructions).** Linial–Shraibman built "the first construction of a corner-free set that does not rely on a large set of integers with no arithmetic progressions" from an improved Exactly-N protocol: ρ_3^∠(N) ≥ 2^{−2√(log e)·√(log N) + o(√log N)} = 2^{−2.4022…√log N}, against 2^{−2.828…√log N} from Behrend. — [Linial–Shraibman, Discrete Analysis 2021:19](https://arxiv.org/pdf/2102.00421); [CCC 2021 protocol paper](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.CCC.2021.2)
- [PROVEN] Green: for infinitely many N there is a corner-free A ⊂ [N]² of size 2^{−(c+o(1))√log₂N}·N² with c = 2√(2·log₂(4/3)) ≈ 1.822. The construction uses the pairs (x,y) with |π(x)−π(y)|₂² = r (base-q digit vectors) and q/2 ≤ x_i + y_i < 3q/2. It "came about by a careful study" of Linial–Shraibman, "bypassing the language of communication complexity". — [Green arXiv 2102.11702](https://arxiv.org/abs/2102.11702); [construction](https://arxiv.org/html/2102.11702v2)
- [PROVEN] Hunter's torus construction gives r_∠(N) ≫ (log₂N)^{1/4}·N²/2^{2√(2log₂(4/3))√(log₂N)}, a (log N)^{1/2} improvement in lower-order terms analogous to Elkin's improvement for r_3. — [Hunter arXiv 2209.10012](https://arxiv.org/pdf/2209.10012)
- [PROVEN] **k > 3 parties:**
  - The k-party NOF complexity of Exactly-N is at most (1 − c_k/t)·t·2^{(t−1)/2}·(log N)^{1/t} + o(·), with t = ⌈log k⌉, together with matching corner-free subsets of [N]^{k−1}. This is "the first [improvement of the highest-order term] since Rankin in 1961".
  - The Ajtai–Szemerédi reduction turns a k-AP-free subset of [N] of size Nδ into a corner-free subset of [N]^{k−1} of size N^{k−1}·δ.
  - The best upper bound for 2-dimensional corners is N²/(log log N)^c (Shkredov); for dimension k ≥ 3 it is N^k·o(1) (Gowers).
  
  — [Hambardzumyan–Pitassi–Sherif–Shirley–Shraibman, ITCS 2024](https://drops.dagstuhl.de/storage/00lipics/lipics-vol287-itcs2024/LIPIcs.ITCS.2024.58/LIPIcs.ITCS.2024.58.pdf); [ECCC TR23-138](https://eccc.weizmann.ac.il/report/2023/138/download)
- [PROVEN] **r_3 has an exact communication shadow.** Per HPSSS, a k-AP-free subset of size N/δ gives a k-AP-free coloring with δ·O(log N) colors. A lower bound on such subsets is therefore an upper bound on the k-AP-free coloring number and, consequently, on the NIH complexity of Equality with a k-AP promise. Protocol costs equal the logarithm of the coloring number up to a constant factor. — [HPSSS (arXiv 2309.06554)](https://arxiv.org/html/2309.06554v1)
- [PROVEN] **Kelley–Lovett–Meka:** an explicit f: [N]³ → {0,1} with O(1)-bit randomized NOF protocols, but deterministic or nondeterministic complexity about (log N)^{1/3}, "exponentially" better than before. The core is an extension of Kelley–Meka "into a non-arithmetic setting" (grid norms, spreadness). Open problems they list: extend to Exactly-N (which would give strong corners bounds) and to more than three players ("challenges… similar to those of extending [KM] from three-term arithmetic progressions to longer progressions"). — [KLM ECCC TR23-124](https://eccc.weizmann.ac.il/report/2023/124); [arXiv 2308.12451](https://arxiv.org/html/2308.12451v2)
- [PROVEN] Kelley–Lyu (arXiv 2505.01587) refined the KLM lower bound to Ω(n^{1/2}). This is reported in [JLLOS](https://arxiv.org/html/2504.07006v2).
- [PROVEN] **JLLOS (quasi-polynomial corners):**
  - For every finite abelian G, a corner-free A ⊆ G×G has |A| ≤ |G|²·exp(−(log|G|)^{Ω(1)}).
  - Cor. 1.7: nondeterministic 3-NOF Exactly-N needs Ω((log N)^{Ω(1)}) bits, polynomial in the input length.
  - Cor. 1.8: 4-NOF needs Ω(log log log log N), using the Beame–David–Pitassi–Woelfel nondeterministic-to-deterministic conversion.
  
  This is "a doubly-exponential improvement over… Shkredov", "nearly matching Behrend's lower bound". Peluse had asked whether KM methods could save even one logarithm over Shkredov. — [JLLOS arXiv 2504.07006](https://arxiv.org/pdf/2504.07006); [ECCC TR25-047](https://eccc.weizmann.ac.il/report/2025/047/)
- [PROVEN] KLM state that "the conjectured bounds in additive combinatorics would imply a lower bound of Ω(√log N) for the deterministic communication complexity of ExactlyN". — [KLM ECCC PDF](https://eccc.weizmann.ac.il/report/2023/124/download/)
- [PROVEN] Finite-field version (F_2^n, the "Eval" problem). Christandl–Fawzi–Ta–Zuiddam construct a corner-free subset of F_2^n × F_2^n of size Ω(3.39^n/poly(n)), improving 2.82^n (LPS 2019); the upper bound is 4^{n−o(n)}. The NOF complexity of Eval over F_2^n is at most 0.24n + O(log n), down from 0.5n. The method is "combinatorial degenerations… that originate from the study of matrix multiplication", phrased as the Shannon capacity of directed hypergraphs. — [CFTZ, ITCS 2022](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ITCS.2022.48)
- [PROVEN] NOF protocols also yield dense RS graphs and hypergraphs, including "a simple and natural extension of the original construction of Ruzsa and Szemerédi". — [Alon–Shraibman](https://web.math.princeton.edu/~nalon/PDFS/densenote5.pdf)
- [PROVEN] A 3-AP-free set A gives the corner-free set {(x,y): x−y ∈ A}, so the corners theorem implies Roth. Before JLLOS, skew corners (a relaxation) had obtained KM-type bounds first. — [Discrete Analysis editorial (skew corners)](https://discreteanalysisjournal.com/article/144040-strong-bounds-for-skew-corner-free-sets)

### Inferences
- [INFERENCE] r_3 → corners → NOF currently transmits nothing new. Since Green's corner constant (1.822 base-2) beats EHPS's r_3 constant (2.667), an r_3 formula would improve the Exactly-N protocol upper bound only if its constant were below 1.822 in base-2 form. That would mean r_3 is much larger than every current construction, which is [SPECULATION] and against the consensus that Behrend-type is roughly right.
- [INFERENCE] An asymptotic formula for r_3 pins the NIH promise-Equality complexity, log χ_3(N) = log(N/r_3(N)) + O(log log N), to O(log log N). This is the only "exact" communication shadow of Erdős #142 for k = 3 that I found.
- [HEURISTIC] The reverse direction (protocols → constructions) has worked for corners and RS graphs but not yet for r_3. EHPS's improvement of Behrend came from F_p^n building blocks, not from protocols. An open "portal attack" is a cheaper NIH protocol for 3-AP-promise Equality, which would beat Behrend for r_3. [SPECULATION]
- [INFERENCE] For k parties, the plateau of t = ⌈log k⌉ (protocol shape (log N)^{1/t}) mirrors Rankin's exponent plateaus. Erdős's question whether r_k/r_{k+1} → 0 has a communication twin: does D_k(Exactly-N)/D_{k+1}(Exactly-N) → ∞ when ⌈log k⌉ = ⌈log(k+1)⌉? Cross-link to 04. [SPECULATION]

### Gaps
- The precise CFL statement (additive O(1) versus constant-factor equivalence; Exactly-N versus mod-N variants) was not verified from a clean primary copy.
- Kelley–Lyu (arXiv 2505.01587) was not read.
- Lower bounds for k ≥ 5 parties beyond Gowers/hypergraph-removal-type bounds: none found.
- The JLLOS ECCC text ends a fragment with "|A| ≤ |G|²·exp(−c(log|G|)^{1/11})". Its context (perhaps the F_p^n case or a quasirandom-group case) is [UNVERIFIED].

---

## 4. Matrix multiplication: Coppersmith–Winograd's Salem–Spencer sets; does ω depend on finer r_3 asymptotics; the Cohn–Umans approach and cap-set obstructions

### Takeaway
CW 1990 used 3-AP-free (Salem–Spencer/Behrend) sets as a hashing device to zero out overlapping block products. Only r_3(M) ≥ M^{1−ε} for M ≥ M_ε ≈ 2^{c/ε²} is needed, so the finer asymptotics affect the base size M_ε, not ω [PROVEN/CONSENSUS]. The whole laser-method line (2010–2026, ω < 2.371177) keeps the M^{1−o(1)} usage. Strassen's degeneration version "obviates the need for Salem–Spencer sets", and the 2026 claimed bound ω ≤ 9/4 rests on polynomial-multiplication degenerations plus a root-of-unity "separation lemma", with no 3-AP-free sets visible in the exposition.

The group-theoretic (Cohn–Umans) obstructions live on the exponential scale of F_p^n (cap sets, slice rank, sunflowers) and in skew corners. They are decoupled from integer r_3's subexponential asymptotics.

### Cited Findings
- [PROVEN] CW 1990 abstract: "We make novel use of the Salem-Spencer Theorem, which gives a fairly dense set of integers with no three-term arithmetic progression. Our resulting matrix exponent is 2.376." — [CW STOC'87 (ACM DL)](https://dl.acm.org/doi/10.1145/28395.28396)
- [PROVEN] CW Section 4 states the theorem they use: "Given ε > 0, there exists M_ε ≈ 2^{c/ε²} such that for all M > M_ε, there is a set B of M′ > M^{1−ε} distinct integers 0 < b_1 < … < b_{M′} < M/2 with no three terms in an arithmetic progression" (no wraparound mod odd M). They "hash the indices of the blocks of variables to integers, and set to zero any block of variables not mapping to the Salem-Spencer set", so that surviving block products have b_X(I) = b_Y(J) = b_Z(K). — [CW, J. Symbolic Comput. 9 (1990) 251–280 (course mirror)](https://deltadbu.github.io/UCAS_algorithm_course/Lectures/Lec5-Matrix-Multiplication-Coppersmith-Winograd1990.pdf)
- [PROVEN] Filmus's lecture notes: Salem–Spencer sets of size M^{1−o(1)} exist constructively; "For us, the original construction suffices". Also: "Strassen gives a different ε-weight to each input variable, and then obtains an approximate equation (… border rank). His method obviates the need for Salem-Spencer sets." — [Filmus, "Matrix Multiplication II" notes](https://www.cs.toronto.edu/tss/files/papers/MatMult2.pdf)
- [PROVEN] Tensor interpretation. For odd prime M, C_M := Σ_i Σ_j x_i·y_j·z_{(i+j)/2 mod M}. Zeroing out every variable whose index lies outside a 3-AP-free A leaves Σ_{i∈A} x_i y_i z_i, a direct sum of |A| ≥ M·e^{−O(√log M)} terms. — [Alman–Vassilevska Williams, "A Refined Laser Method", arXiv 2010.05846](https://arxiv.org/html/2010.05846v2)
- [PROVEN] Recent laser-method papers state only "|B| ≥ M·e^{−O(√log M)} = M^{1−o(1)}". Duan–Wu–Zhou cite Salem–Spencer and Behrend. Alman–Duan–Vassilevska Williams–Xu–Xu–Zhou ("More asymmetry yields faster matrix multiplication") cite Behrend and EHPS24, so even the 2024 Behrend improvement is used only at M^{1−o(1)} strength. — [DWZ arXiv 2307.07970](https://arxiv.org/pdf/2307.07970); [ADVXXZ arXiv 2404.16349](https://arxiv.org/pdf/2404.16349)
- [PROVEN] (preprint) The AlphaEvolve-assisted optimization gives ω < 2.371177, improving 2.371339 (Alman et al. 2025). Larger improvements "likely require new mathematical ideas". — [Dupont et al., arXiv 2608.16884](https://arxiv.org/html/2608.16884v1)
- [PROVEN] (preprint/exposition; the OpenAI primary manuscript was not read by me) An OpenAI manuscript claims **ω ≤ 9/4**. Amir Shpilka's exposition gives an "elementary, self-contained proof" plus explicit algorithms, with exponent below 9/4 + ε and base matrix size at most 2^{(1/ε)^{O(1)}}; Shpilka writes that he has "verified all the arguments". Its ingredients:
  - polynomial multiplication tensors C(a,b);
  - a "separation lemma" (I_{2M} ⊗ T ⊵ ⊕_i (T_i ⊗ B_X(M)), using roots of unity), which separates tensors that share a leg into a direct sum;
  - a "midpoint degeneration" C(a,b) ⊗ B_X(2) ⊵ C(a,b+s) + C(a,b−s);
  - a "three-sector degeneration".
  
  The original proof goes through Strassen's asymptotic spectrum (spectral points). Unlike the laser method, it works with the whole family C(a,b). In the exposition's history section, 3-AP-free sets appear only as the CW90 device. — [Shpilka, ECCC TR26-281 (27 Oct 2026)](https://eccc.weizmann.ac.il/report/2026/281/); [PDF](https://eccc.weizmann.ac.il/report/2026/281/download/)
- [PROVEN] (preprint) Pass gives a constructive proof of ω ≤ 9/4 via "polynomial packings" (methods for reducing many polynomial multiplications to fewer ones with linear operations); the result is an O(n^{9/4+γ}) integer algorithm. — [Pass, arXiv 2610.28627](https://arxiv.org/abs/2610.28627)
- [UNVERIFIED] (secondary) MathWorld (page dated 2026-10-07) reports:
  - OpenAI (2026a): ω_C ≤ 9/4, "with an argument attributed to an internal OpenAI model";
  - Dogan et al. (2026): ω_F ≤ 9/4 over every field, with a Lean formalization;
  - OpenAI (2026c), an earlier announcement: ω_F < 2.371054886006746;
  - OpenAI (2026b): ω < 2.258 in characteristic 0, plus rectangular claims.
  
  — [MathWorld "Matrix Multiplication Exponent"](https://mathworld.wolfram.com/MatrixMultiplicationExponent.html). Shpilka's reference list includes "Zuiddam, ω(F) ≤ 9/4 over every field, in Lean (GitHub, Oct 2026)". — [ECCC PDF](https://eccc.weizmann.ac.il/report/2026/281/download/)
- [PROVEN] Barriers: variants of the laser method on powers of the CW tensor cannot go below 2.3078 (Ambainis–Filmus–Le Gall), and Alman–Vassilevska Williams prove a monomial-degeneration barrier for a broad family. — [Shpilka exposition, barriers paragraph](https://eccc.weizmann.ac.il/report/2026/281/download/); see also [Christandl–Le Gall–Lysikov–Zuiddam (rectangular barriers)](https://arxiv.org/html/2003.03019v2)
- [PROVEN] Cohn–Umans framework: Blasiak–Church–Cohn–Grochow–Naslund–Sawin–Umans rule out obtaining ω = 2 from the groups F_p^n, using the cap-set breakthroughs; "these restrictions do not however rule out abelian groups in general, let alone nonabelian groups". — [Blasiak et al., Discrete Analysis 2017:3, arXiv 1605.06702](https://arxiv.org/html/1605.06702v2)
- [PROVEN] Editorial: the cap-set solution "straight away proved a version of the sunflower conjecture, thereby ruling out a method proposed by Coppersmith and Winograd that would have shown that the exponent was 2". — [Discrete Analysis editorial](http://discreteanalysisjournal.com/article/1245-on-cap-sets-and-the-group-theoretic-approach-to-matrix-multiplication)
- [PROVEN] The cap-set results, combined with the conditional Erdős–Szemerédi-sunflower result of Alon–Shpilka–Umans, imply that the strong-USP approach cannot reach ω = 2. — [PMC article on verifying strong USPs](https://pmc.ncbi.nlm.nih.gov/articles/PMC7326541)
- [PROVEN] Groups of Lie type cannot prove ω = 2 within the group-theoretic approach (uses Gowers' quasirandom groups). — [ITCS 2023 "Matrix Multiplication via Matrix Groups"](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ITCS.2023.19)
- [PROVEN] Skew corners, introduced by Pratt (ITCS'24) "in an attempt to rule out certain groups as candidates for achieving an optimal matrix multiplication algorithm": any skew-corner-free subset of [n]² has size at most exp(−Ω(log^{1/12} n))·n², by generalizing KM (Milićević independently). Beker's lower bound is exp(−O(√log n))·n². — [Jaber–Lovett–Ostuni, Discrete Analysis 2025:20](https://arxiv.org/abs/2404.07380); [Beker, Math. Proc. Camb. Phil. Soc. 178 (2025)](https://www.cambridge.org/core/journals/mathematical-proceedings-of-the-cambridge-philosophical-society/article/abs/improved-bounds-for-skew-cornerfree-sets/F9646E16D39A8D276E9614D7B59B810C)
- [PROVEN] Cross-portal loop: CW's uniquely-solvable-puzzle construction gives tight lower bounds for arithmetic triangle-removal testing (Fu–Kleinberg; tightness by Fox–Lovász). — [Fox–Lovász](https://arxiv.org/pdf/1606.01230)

### Inferences
- [INFERENCE] **Answer to "does ω depend on finer r_3 asymptotics?": no.** CW need B ⊂ [M/2] of size M^{1−ε}. A Behrend-type bound r_3(M) ≥ M·exp(−c√ln M) gives this for ln M ≥ c²/ε², which is CW's M_ε ≈ 2^{c/ε²}. Kelley–Meka-type upper bounds force ln M_ε ≥ Ω(ε^{−6/5−o(1)}) with Raghavan's exponent 1/6. So r_3's fine shape influences only the "galactic" base size of the algorithm, never ω. This agrees with the [CONSENSUS] usage "M^{1−o(1)} suffices" in all recent papers.
- [INFERENCE] The ω-portal is closing. Strassen's degenerations already avoid Salem–Spencer sets (Filmus), and the 2026 9/4 proof replaces hashing-and-zeroing by a degeneration-based separation lemma. If the 9/4 result stands, the historical "r_3 → ω" dependence is an artifact of the restriction (zero-out) toolkit. [HEURISTIC; the primary OpenAI paper was not read.]
- [HEURISTIC] In tensor language, r_3(Z_M) is the largest free diagonal obtainable by zeroing out in C_M. Degenerations (border subrank) can extract more. In F_p^n the polynomial method (slice rank) bounds the analogous quantity exponentially, but for a single cyclic group of prime order no nontrivial algebraic bound is expected, consistent with Behrend. [SPECULATION; I did not verify the slice rank of C_M.]
- [INFERENCE] A better order of magnitude for r_3 would affect the group-theoretic approach only through integer-like groups (cyclic or skew-corner analogues), and those already have the Behrend-versus-KM shape.

### Gaps
- OpenAI's primary manuscript ([Ope26a]) was not located or read. "No Salem–Spencer step in the 9/4 proof" is inferred from Shpilka's description of the constructions; I did not do a full-text search for "progression" in the 50-page PDF.
- The Dogan et al. (2026) paper and the Lean repository were not checked.
- There is a record-chain inconsistency (OpenAI 2.37105 versus DEK+26's 2.371177; see Contradictions).
- I found no paper quantifying how much the base-case size of explicit algorithms depends on Behrend's constant.

---

## 5. Van der Waerden numbers: W(3,r), w(3,k), W(k,2), W(k,r); how r_k bounds translate in both directions

### Takeaway
- **Upward direction:** density gives coloring, so r_k(N) < N/r implies W(k,r) ≤ N.
- **Downward direction:** random translates of a cyclic k-AP-free set give colorings, so r_k(Z_N) ≫ (N/r)·log N implies W(k,r) > N.
- **Off-diagonal w(3,k):** a k-AP-free red class forces blue density at least 1/k, so r_3 upper bounds give w(3,k) upper bounds. Lower bounds come from geometric colorings (Green, Hunter, Cao).
- **Current state:** W(3,r) = 2^{(log r)^{Θ(1)}}, stated by Fox–Hunter 2026; k^{Ω(log k)} ≤ w(3,k) ≤ exp(O((log k)^6(log log k)^6)).
- **W(k,2):** governed by the regime where k grows. Fixed-k asymptotics such as Erdős #142 do not reach it.

### Cited Findings
- [PROVEN] Fox–Hunter (2026 preprint): Rankin's construction gives w(k;r) ≥ 2^{c_k(log r)^{⌈log k⌉}}, and "Together with the Kelley-Meka theorem, we have w(3;r)=2^{(log r)^{Θ(1)}}". They prove w(k;3) ≥ 2^{k(log* k)/4}, so three-colour vdW numbers grow super-exponentially; this refutes the conjecture lim w(k;r)^{1/k} = r for r ≥ 3. Erdős's $500 question for r = 2 (whether w(k;2) is super-exponential) remains. Their stated bottleneck: they know of no way to build S ⊂ [r^{(1+Ω(1))k·log k}] of density 1/r with no k-AP when r ≤ k^{O(1)}. — [Fox–Hunter, arXiv 2606.02541](https://arxiv.org/html/2606.02541v1); [abstract](https://arxiv.org/abs/2606.02541)
- [PROVEN] Hunter: an exponential improvement of diagonal lower bounds for r ≥ 5 colours, w(k;r) > (a·3^b)^{(1−o_r(1))k} for r = a + 3b with a ∈ {2,3,4}. The best upper bound w(k;r) < 2^{2^{r^{2^{2^{k+9}}}}} comes from Gowers. — [Hunter, Israel J. Math. 267 (2025) 783–795](https://link.springer.com/article/10.1007/s11856-025-2735-0)
- [PROVEN] Leng–Sah–Sawhney: r_k(N) ≪ N·exp(−(log log N)^{c_k}) for k ≥ 5. — [LSS arXiv 2402.17995](https://arxiv.org/abs/2402.17995) A 2026 survey states this implies W(r,k) ≤ 2^{2^{(log r)^{c_k}}}, and lists the known values W(2,3)=9, W(3,3)=27, W(4,3)=76, W(2,4)=35, W(3,4)=293, W(2,5)=178, W(2,6)=1132. — [vdW survey arXiv 2603.25922](https://arxiv.org/html/2603.25922v1)
- [PROVEN] Green–Tao: r_4(N) ≪ N(log N)^{−c}. Their approach was "inspired by the Khinchin-type recurrence theorems… of Bergelson et al." (an ergodic portal). — [Green–Tao, Mathematika 63 (2017)](https://www.cambridge.org/core/journals/mathematika/article/new-bounds-for-szemeredis-theorem-iii-a-polylogarithmic-bound-for-r4n/B49E54D3411C1B7AE96B540FC02E6B79)
- [PROVEN] Off-diagonal w(3,k), in chronological order:
  - Schoen: w(3,k) ≤ exp(O(k^{1−c})) (subexponential), also implied by Bloom–Sisask. — [Schoen, EJC 28(2) P2.34 (2021)](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v28i2p34/pdf)
  - Green: a red-blue colouring of [N] with no blue 3-AP and no red AP of length e^{C(log N)^{3/4}(log log N)^{1/4}}, so w(3,k) ≥ k^{c(log k/log log k)^{1/3}}. "Previously it had been speculated, supported by data, that w(3,k) = O(k²)". — [Green, Forum Math. Pi 10 (2022) e18](https://www.cambridge.org/core/journals/forum-of-mathematics-pi/article/new-lower-bounds-for-van-der-waerden-numbers/F246CDC97F244D9F996C1887CA0ECDA6)
  - Hunter: w(3,k) ≥ k^{c·log k/log log k}. His footnote gives the density argument: the blue set has at least N/k − 1 elements if there is no red k-AP. — [Hunter, Combinatorica 42 (2022); arXiv 2111.01099](https://arxiv.org/html/2111.01099v3)
  - Cao (2026 preprint): w(3,k) ≥ k^{Ω(log k)}, "perhaps… evidence that k^{Θ(log k)} is the correct order"; Green had remarked that w(3,k) ≤ k^{O(log k)} is reasonable. Via Raghavan, w(3,k) ≤ exp(O((log k)^6(log log k)^6)). The construction uses torus shells, independent radii and Fourier control. — [Cao, arXiv 2609.31798](https://arxiv.org/abs/2609.31798); [HTML](https://arxiv.org/html/2609.31798v1)
- [PROVEN] (preprint) Raghavan: r_3(N) ≤ exp(−c·(log N)^{1/6}·(log log N)^{−1})·N (abstract); Theorem 1.4 (v3) gives exp(−Ω((log N)^{1/6}(log log N)^{−1/6}))·N. — [Raghavan, arXiv 2603.27045](https://arxiv.org/abs/2603.27045); [v3 HTML](https://arxiv.org/html/2603.27045v3)
- [UNVERIFIED] (secondary mirror) An "erdosproblems.ai" page says the w(3,k) question is Erdős Problem #721 and that erdosproblems.com derives W(3,k) ≤ exp(O((log k)^9)) from KM plus Bloom–Sisask, "a bound that… no paper cited here states". — [erdosproblems.ai/problems/721](https://erdosproblems.ai/problems/721)

### Inferences
- [INFERENCE] W(3,r), multicolour. If r_3(N) = N·exp(−(c+o(1))√ln N), then ln W(3,r) = (1+o(1))(ln r)²/c². The upper bound comes from r_3(N) < N/r. The lower bound comes from O((N/r_3(N/2))·log N) random translates of a 3-AP-free subset of [N/2] ⊂ Z_N (no wraparound). Currently ln W(3,r) lies between Θ((ln r)²) and O((ln r)^{6+o(1)}).
- [INFERENCE] w(3,k), two colours. A Behrend-shaped upper bound r_3(N) ≤ N·exp(−c√ln N) alone gives w(3,k) ≤ k^{(1+o(1))ln k/c²}, which with Cao proves w(3,k) = k^{Θ(log k)}. This is the cleanest "order of magnitude ⇒ new theorem" consequence I found.
- [INFERENCE] W(k,2) as k → ∞ is not governed by Erdős #142, which concerns fixed k and N → ∞. Lower bounds for W(k,2) need k-AP-free sets of density about 1/2 (or 1/r) at scales about 2^{O(k log k)}, a regime where k grows (the Fox–Hunter bottleneck). Upper bounds via r_k need explicit dependence of c_k and the implied constants on k, which LSS do not provide, so W(k,2) ≤ (Gowers tower) remains the record.
- [INFERENCE] W(k,r) for fixed k ≥ 4 and r → ∞. A Rankin-shaped order of magnitude for r_k would give W(k,r) = exp(Θ((log r)^{⌈log₂k⌉})), against current upper bounds exp(r^{C}) for k = 4 (from Green–Tao; my derivation) and doubly exponential in (log r)^{c_k} for k ≥ 5.

### Gaps
- I did not read Kelley–Meka's or Bloom–Sisask's own statements of vdW corollaries.
- erdosproblems.com's #721 page was not fetched directly (only a mirror).
- The k = 4 consequence "W(4,r) ≤ exp(r^{C})" is my derivation; no source found.

---

## 6. Primes: Green's Roth-in-primes; Helfgott–de Roton; Naslund; Green–Tao; dense model theorems and their minimax/Hahn–Banach proofs

### Takeaway
Integer Szemerédi/Roth bounds enter the primes as a black box through transference (restriction theory plus a dense model). The quantitative loss is severe. For 3-APs the best published relative density is still Naslund's (log log N)^{−1+o(1)} (2015). I found no Kelley–Meka transference to the primes as of the March 2026 survey paragraphs, a striking lag. For k ≥ 4, Teräväinen–Wang (2026) get exp(−(log log log N)^{c_k}) from LSS. The dense model theorem's proofs (min-max/LP duality, Hahn–Banach, Impagliazzo's hardcore lemma) are a methodological portal to complexity and cryptography, independent of r_k's values.

### Cited Findings
- [PROVEN] Green proved that every subset of the primes of positive relative upper density has a 3AP, by proving a restriction theorem and the Hardy–Littlewood majorant property for the primes. He calls the explicit bound "ridiculously weak". As a corollary, every finite colouring of the primes has a monochromatic 3AP. — [Green, Annals 161 (2005) 1609–1636](https://annals.math.princeton.edu/wp-content/uploads/annals-v161-n3-p11.pdf)
- [PROVEN] The chain of relative-density bounds for 3-APs in primes:
  - Green: α ≪ (log⁵N / log⁴N)^{1/2}, writing logʲ for the j-fold iterated logarithm.
  - Helfgott–de Roton: δ_P(N) ≥ C·log log log N/(log log N)^{1/3} suffices. With Sanders' bound substituted, their method gives (log log log N)^{5/2}/(log log N)^{1/2}.
  - Naslund: α ≪ (log log log N)⁶/log log N.
  
  — [Naslund, Mathematika 61 (2015) / arXiv 1302.2299](https://arxiv.org/pdf/1302.2299); [Helfgott–de Roton arXiv 0912.1842](https://arxiv.org/html/0912.1842v1)
- [PROVEN] Henriot gives Naslund's density as (log log N)^{−1+o(1)} and extends to translation-invariant systems of complexity one in the primes, with density C(log log N)^{−1/25t}. — [Henriot arXiv 1403.7040](https://arxiv.org/pdf/1403.7040)
- [PROVEN] Four variants of the "bounded approximation / dense model lemma": Green 2005, Helfgott–de Roton, Naslund, and Gowers/Reingold et al. — [Prendiville, arXiv 1509.09200](https://arxiv.org/html/1509.09200v1)
- [PROVEN] (preprint) Teräväinen–Wang: an A ⊂ primes up to N with relative density δ and no k-AP, k ≥ 4, has δ ≪ exp(−(log log log N)^{c_k}). The tools are an LSS inverse theorem for unbounded functions and "a dense model theorem with quasipolynomial dependencies". For 3-APs their introduction recounts Green, Helfgott–de Roton and Naslund, and mentions no KM-based primes result. — [Teräväinen–Wang, arXiv 2603.09281](https://arxiv.org/pdf/2603.09281)
- [PROVEN] (preprint) Grimmelt–Teräväinen state δ_{4,P}(N) = (log log N)^{−c} for k = 4 and δ_{k,P}(N) = exp(−(log log log N)^c) for k ≥ 5, citing Teräväinen–Wang. — [arXiv 2607.28091](https://arxiv.org/pdf/2607.28091v1)
- [PROVEN] Green–Tao's proof splits into a relative Szemerédi theorem (dense model theorem plus counting lemma, with Szemerédi as a black box) and a pseudorandom majorant. Conlon–Fox–Zhao simplified it; the dense model step follows Gowers and Reingold–Trevisan–Tulsiani–Vadhan. — [Conlon–Fox–Zhao exposition](https://arxiv.org/pdf/1403.2957); [Zhao, arithmetic transference proof](https://www.cambridge.org/core/journals/mathematical-proceedings-of-the-cambridge-philosophical-society/article/abs/an-arithmetic-transference-proof-of-a-relative-szemeredi-theorem/47D26911072C0D8F8EC298965ABC4D4A)
- [PROVEN] RTTV: a new proof of the Green–Tao–Ziegler dense model theorem "inspired by Nisan's proof of Impagliazzo's hardcore set theorem", with reduction complexity polynomial in the distinguishing probability and "a new characterization of… pseudoentropy". They also give a new proof of the hardcore theorem by energy increment. — [RTTV, ECCC TR08-045](https://eccc.weizmann.ac.il/report/2008/045); [exposition arXiv 0806.0381](https://arxiv.org/pdf/0806.0381)
- [PROVEN] Gowers independently gave short proofs via the finite-dimensional Hahn–Banach theorem, including "a much shorter proof of one of the major steps" of Green–Tao. — [Gowers arXiv 0811.3103](https://arxiv.org/html/0811.3103v1)
- [PROVEN] Impagliazzo reduces dense model theorems directly to Holenstein's hardcore results; the non-constructive versions use LP duality. — [Impagliazzo 2009 notes](https://simons-institute.github.io/pseudorandomness/pdfs/nov09.pdf)

### Inferences
- [INFERENCE] The transference "exchange rate" is roughly N ↦ log N. Sanders/Bloom's integer savings of about 1/log N became Naslund's 1/log log N. If Kelley–Meka transferred at the same rate, one would expect 3-AP-free subsets of the primes to have relative density ≲ exp(−c(log log N)^{1/9}) (or the 1/6 analogue). [HEURISTIC] No paper doing this was found. [Gap]
- [INFERENCE] An asymptotic formula for r_3 would not give an asymptotic for the largest 3-AP-free subset of primes up to N. Transference yields inequalities in relative density only, and whether max|A ⊂ P_N, 3-AP-free| ~ (r_3(N)/N)·π(N) is a natural "distorted" question I found no source for. [SPECULATION]
- [HEURISTIC] Game-theory portal: the RTTV/Nisan proofs are von Neumann min-max arguments over a two-player game between a model-builder and a distinguisher. r_k enters only as a black box: Szemerédi's theorem holds for the dense model.

### Gaps
- KM-in-primes has not been found. Either nobody has done it, it is folklore, or my search missed it (alphaXiv discovery with recency priority returned only TW and unrelated items).
- The exact form of the k = 4 prime bound has a TW versus GT discrepancy (see Contradictions).
- "Gowers-uniform sets with few arithmetic progressions" (arXiv 2611.29676, Nov 2026) looks relevant to the limits of transference but was not read.

---

## 7. Ergodic theory: Furstenberg correspondence, multiple recurrence, quantitative versions, popular differences

### Takeaway
- **Qualitative equivalence:** the Furstenberg correspondence makes Szemerédi's theorem equivalent to multiple recurrence.
- **Constructions entering ergodic theory:** Ruzsa's Behrend-type construction (appendix to Bergelson–Host–Kra) shows Khintchine-type lower bounds μ(A)^{k+1} − ε fail for 5-term progressions, indeed for any fixed power of μ(A).
- **Ideas leaving ergodic theory:** nilsystems and Khintchine-type recurrence inspired Green–Tao's r_4 proof and, through the inverse theory, LSS's r_k bounds.
- **A quantitative surprise:** the "popular differences" strengthening of Roth provably needs tower-type N_0(ε) (Fox–Pham–Zhao), although r_3 itself is quasi-polynomial.

### Cited Findings
- [PROVEN] Furstenberg showed Szemerédi's theorem is equivalent to multiple recurrence: μ(A ∩ T^{−n}A ∩ … ∩ T^{−ℓn}A) > 0 for some n. Weakly mixing examples show lower bounds cannot exceed μ(A)^{ℓ+1}. Bergelson–Host–Kra proved the bound μ(A)^{ℓ+1} − ε (for a syndetic set of n) when ℓ = 1, 2, 3 in ergodic systems; for ℓ ≥ 4 it fails and "no fixed power of μ(A) can be used as a lower bound". — [Bull. AMS review of Host–Kra's book](https://www.ams.org/journals/bull/2021-58-02/S0273-0979-2021-01731-9/S0273-0979-2021-01731-9.pdf)
- [PROVEN] BHK Theorem 1.3: there is an ergodic system such that for every integer l ≥ 1 there is a set A with μ(A) > 0 and μ(A ∩ T^nA ∩ T^{2n}A ∩ T^{3n}A ∩ T^{4n}A) ≤ μ(A)^l/2 for every n ≠ 0. Their slightly better bound is of the form μ(A)^{c·log(1/μ(A))}; the extraction is garbled and the exact form is [UNVERIFIED]. The starting point is Ruzsa's combinatorial construction in the appendix. — [BHK, Invent. Math. 160 (2005) 261–303](https://people.math.osu.edu/bergelson.1/BHK.pdf)
- [PROVEN] Ruzsa's construction "is a generalization of Behrend's famous construction" and underlies both the ergodic and the combinatorial counterexamples. — [Discrete Analysis editorial on multiple recurrence for abelian group actions](https://discreteanalysisjournal.com/article/28877-multiple-recurrence-and-large-intersections-for-abelian-group-actions)
- [PROVEN] **Fox–Pham–Zhao:** the minimum N_0(ε) in Green's popular-difference theorem (some d ≠ 0 with at least (α³−ε)N 3-APs of difference d) is a tower of twos of height Θ(log(1/ε)), both bounds new; "tower-type bounds that arise from the use of a regularity lemma in this application are quantitatively necessary". — [Fox–Pham–Zhao, JEMS (online 2022)](https://ems.press/content/serial-article-files/33006)
- [PROVEN] Tao's quantitative, finitary version of Furstenberg's ergodic proof gives "explicit (but extremely poor) quantitative bounds". — [Tao, EJC 13 (2006) R99](https://www2.math.ethz.ch/EMIS/journals/EJC/Volume_13/PDF/v13i1r99.pdf)
- [PROVEN] Green–Tao's r_4 bound uses an "energy decrement" and regularity approach "inspired by the Khinchin-type recurrence theorems for length-four progressions" of BHK. — [Green–Tao, Mathematika 63 (2017)](https://www.cambridge.org/core/journals/mathematika/article/new-bounds-for-szemeredis-theorem-iii-a-polylogarithmic-bound-for-r4n/B49E54D3411C1B7AE96B540FC02E6B79)

### Inferences
- [INFERENCE/HEURISTIC] A quantitative recurrence function R(α) can be defined as the sup over measure-preserving systems and sets of measure at least α of the least n ≥ 1 with μ(A ∩ T^{−n}A ∩ T^{−2n}A) > 0.
  - Behrend in a cyclic rotation: a rotation on Z_N with A a 3-AP-free subset of [N/2] has no small return times.
  - Finitary Roth along orbits bounds R(α) from above.
  
  So R(α) should be about min{N: r_3(N) < αN}, up to constants. An order-of-magnitude r_3 theorem would then give R(α) = exp(Θ((log 1/α)²)). I found no source; this is a natural ergodic twin of Erdős #142.
- [INFERENCE] An asymptotic formula for r_3 would say nothing about popular differences, Khintchine phenomena or nilsystems.

### Gaps
- I did not find any literature on "quantitative multiple recurrence time" functions tied explicitly to r_k.
- The Fox–Pham F_p^n popular-differences result was seen only through Wikipedia (weak source; not cited as fact).

---

## 8. High-dimensional geometry, coding theory, Ramsey/DHJ, LDCs (the geometric engine behind Behrend-type bounds)

### Takeaway
Every good lower bound in this family comes from convex geometry in a digit space with carries suppressed:
- Behrend: lattice points on a sphere in [0,d)^n, which contain no midpoints by strict convexity.
- Elkin, Green–Wolf: thin annuli and the torus.
- Green's corners: a sphere in difference coordinates. Hunter's corners: the torus.
- Cao's w(3,k): torus shells.
- EHPS: better F_p^n building blocks that beat the half-alphabet "no-wraparound" barrier.

Coding theory links directly only to finite fields (caps ⇔ distance-4 linear codes; Salem–Spencer ≈ constant-composition digit sets). Szemerédi with random differences links to locally decodable codes (LDCs). In Ramsey theory, Behrend gives DHJ(3) lower bounds, and BKLM's reasonable upper bounds came from hardness-of-approximation inverse theorems.

### Cited Findings
- [PROVEN] EHPS show r_3(N) ≥ N·2^{−(C+o(1))√log₂N} with C = 2√(log₂(24/7)) ≈ 2.667 < 2√2, the first improvement beyond lower-order factors. They also show r_3(F_p^n) ≥ (cp)^n for some c > 1/2. Behrend's original o(1) hid a (log₂N)^{−1/4} factor; Elkin improved it to (log₂N)^{1/4}, and Green–Wolf gave an alternative proof. The integer bound was "motivated by studying three-term progression free sets in F_p^n" for large p. — [EHPS arXiv 2406.12290](https://arxiv.org/abs/2406.12290); [full text](https://arxiv.org/pdf/2406.12290)
- [PROVEN] Hunter's version: "first quasipolynomial improvement since the original construction of Behrend", with c = √(log₂√(32/9)) ≈ 0.9567 times 2√2. The parametrized Behrend family is r_3(N) ≫ √D·N·2^{−D}·N^{−2/D}. The building-block approach can improve r_k by a factor (1−η) in the exponent, and better blocks for large k are forthcoming. — [Hunter arXiv 2401.16106](https://arxiv.org/html/2401.16106v3)
- [PROVEN] For F_p^n, any c < √(7/24) ≈ 0.540 works. The Salem–Spencer and Behrend constructions use only entries in {0,…,(p−1)/2}, roughly half the alphabet, to prevent wraparound. Salem–Spencer prescribe how often each digit occurs, generalizing Szekeres; Behrend intersects with a sphere. — [Elsholtz–Proske–Sauermann arXiv 2401.12802](https://arxiv.org/pdf/2401.12802)
- [PROVEN] Elkin improves Behrend by a factor Θ(√log n), "showing… the construction of Behrend is not optimal". — [Elkin](https://www.cs.bgu.ac.il/~elkinm/progfree.pdf)
- [PROVEN] Cap set (F_3^n) lower bounds: Edel 2.217389^n, Tyrrell 2.218^n, Romera-Paredes et al. (FunSearch) 2.2202^n, Naslund 2.2208^n. Kelley–Meka's argument in F_p^n gives 2^{−κ_p·n^{1/9}}·p^n, weaker than the polynomial method. — [survey "Past and future of the cap set problem", arXiv 2408.02328](https://arxiv.org/html/2408.02328v1)
- [PROVEN] **Coding theory equivalence (Bierbrauer–Edel):** the following are equivalent:
  - n points in PG(k−1,q) forming a cap;
  - a q-ary linear orthogonal array of length n, dimension k and strength 3;
  - a q-ary linear [n, n−k, 4]_q code.
  
  "Good caps often yield good cap-codes." — [Edel–Bierbrauer, "Recursive constructions for large caps"](http://www.yvesedel.de/Papers/RCap.pdf); [Bierbrauer–Edel cap survey](http://www.yvesedel.de/Papers/CapSurvey.pdf)
- [PROVEN] **DHJ and Moser numbers:**
  - Polymath shows c_{n,3}/3^n ≤ O(1/√(log* n)) (tower-type).
  - Lower bounds use Behrend-type ideas: c_{n,3}/3^n ≥ exp(−O(√log n)) and c_{n,k}/k^n ≥ exp(−O((log n)^{1/⌈log₂k⌉})).
  
  — [Polymath, Annals 175 (2012)](https://annals.math.princeton.edu/wp-content/uploads/annals-v175-n3-p06-p.pdf). The lifting construction: take strings whose letter counts (a,b,c) have a+2b in a Behrend set. — [Tao blog (Polymath thread)](https://terrytao.wordpress.com/2009/02/05/upper-and-lower-bounds-for-the-density-hales-jewett-problem)
- [PROVEN] Dodos conjectures DHJ(k,δ) ≤ 2^{(1/δ)^{O_k(1)}}, with the quasi-polynomial lower bound 2^{O((log 1/δ)^ℓ)}, ℓ = Θ(log k), from Behrend. — [Dodos survey](http://users.uoa.gr/~pdodos/Publications/42-DHJ-Survey.pdf)
- [PROVEN] Bhangale–Khot–Liu–Minzer: a density of (log log log log n)^{−c} forces a combinatorial line in [3]^n, improving Polymath's (log* n)^{−1/2}. — [BKLM arXiv 2411.15137](https://arxiv.org/abs/2411.15137)
- [PROVEN] Bhangale–Khot–Minzer: restricted 3-APs (difference in {0,1,2}^n) in F_p^n have density at most C/(log log log n)^c, motivated by "approximability of satisfiable constraint satisfaction problems". Density-increment methods seemingly cannot beat 1/(log n)^C, and (p−ε)^n is consistent with current knowledge. — [BKM, Discrete Analysis 2024:16](https://arxiv.org/html/2308.06600v2)
- [PROVEN] LDCs: constant-query LDCs exist if and only if "outlaw distributions" over smooth functions exist, with candidates from additive combinatorics. — [Briët–Dvir–Gopi, Theory of Computing 15 (2019)](http://www.theoryofcomputing.org/articles/v015a012)
- [PROVEN] (preprint) The threshold for Szemerédi's theorem with random differences is improved to p ≥ n^{−c/log log k} (previously n^{−2/k+o(1)}, Briët–Castro-Silva via LDC theory). The proof uses a Green–Ruzsa construction from the arithmetic Kakeya conjecture; "The usage of the latter was suggested to us by GPT 6 Astra." — [Dahia, arXiv 2610.18859](https://arxiv.org/abs/2610.18859)
- [PROVEN] RS graphs in information and coding: AMS's graphs improve Birk–Linial–Meshulam's shared directional multichannel protocols to O(N^{2−δ}) rounds. They also extend Håstad–Wigderson's analysis of the Samorodnitsky–Trevisan linearity test and settle a question of Vempala on directed Steiner tree rounding. — [AMS JEMS 2013](https://ems.press/content/serial-article-files/31906) Coded caching with linear subpacketization is possible using AMS's RS graphs. — [Shanmugam–Tulino–Dimakis arXiv 1701.07115](https://arxiv.org/html/1701.07115v1)

### Inferences
- [HEURISTIC] A unifying villain is carries and wraparound. Behrend restricts digits to below d/2 so integer addition equals vector addition. The LPS protocol has to communicate the carry vector, and Linial–Shraibman's gain came from not sending all of it. EPS's F_p^n gain came from using more than half the alphabet despite wraparound. Better "carry management" is the common lever across integers, protocols and finite fields.
- [HEURISTIC] Coding theory reaches integer r_3 only by analogy. Behrend sets are "constant-norm codes" (points on a sphere) whose midpoint-freeness is automatic. I found no theorem linking integer r_3 to code bounds (Lee metric or spherical codes). [Gap]
- [INFERENCE] An asymptotic formula for r_3 would pin the constant c in the DHJ lower bound c_{n,3} ≥ 3^{n−O(√log n)}, via a Behrend set at scale about √n. It says nothing about DHJ upper bounds.

### Gaps
- Spherical codes and kissing numbers versus Behrend: no source found beyond the geometric description.
- Whether Behrend-type constructions are optimal within some natural "geometric/convex" class (a structural theorem) was not found.
- Lattice-point counting on spheres (circle method) as a route to sharper Behrend constants was not investigated (scope 03).

---

## 9. Further TCS portals: fine-grained algorithms, streaming and dynamic matching, CSPs, and the diffusion of the Kelley–Meka technology

### Takeaway
The Kelley–Meka upper-bound technique (sifting, spreadness, grid norms), more than r_3's numerical value, has become a TCS tool. It underlies:
- explicit NOF separations (KLM);
- combinatorial BMM in n³/2^{Ω((log n)^{1/7})} (Abboud–Fischer–Kelley–Lovett–Meka, AFKLM);
- sparse graph counting and KM bounds for binary systems (Filmus–Hatami–Hosseini–Kelman, FHHK);
- skew corners and corners (JLO, JLLOS).

RS-graph density, closely tied to r_3 in one regime, controls streaming and dynamic matching complexity in both directions (lower bounds, and now upper-bound algorithms). The 3SUM and fine-grained hardness work uses Balog–Szemerédi–Gowers (BSG) and Sidon-set additive combinatorics, not 3-AP-free sets.

### Cited Findings
- [PROVEN] AFKLM: a combinatorial BMM algorithm in time n³/2^{Ω((log n)^{1/7})}, "tantalizingly close" to refuting the 1990s conjecture that truly subcubic combinatorial BMM is impossible. The main tool is a regularity decomposition under KLM's grid-regularity notion, "related to a similar notion from… 3-term arithmetic progression free sets [Kelley, Meka]", with quasi-polynomially many parts, 2^{O((log δ^{−1})^7)}. — [AFKLM, STOC 2024](https://dl.acm.org/doi/10.1145/3618260.3649696); [PDF](https://weizmann.elsevierpure.com/ws/portalfiles/portal/160404827/aa_STOC24_NewGraphDecompositions_PV2024.pdf)
- [PROVEN] FHHK extend KM to all binary systems of linear forms, using a sparse graph counting lemma suited to density increment. Consequence: an r-clique-free Cayley sum graph on Γ (odd order) has at most 2^{−Ω_r(log^{1/16}|Γ|)}·|Γ|² edges. Their v1 abstract adds a counterexample showing spreadness-based results fail for systems of true complexity above 1. — [FHHK, FOCS 2024 / arXiv 2311.12248](https://arxiv.org/abs/2311.12248v5); [v1](https://arxiv.org/html/2311.12248v1)
- [PROVEN] Streaming:
  - RS-graph lower bounds give communication and one-pass streaming lower bounds: a (2/3 + δ)-approximation needs n^{1+Ω(1/log log n)} space, and matching covers are essentially RS graphs. — [Goel–Kapralov–Khanna, SODA 2012](https://www.cis.upenn.edu/~sanjeev/papers/soda12_matching.pdf)
  - A two-pass conditional bound: approximation at most 1 − Ω(log RS(n)/log n). — [Assadi SODA 2022](https://par.nsf.gov/servlets/purl/10314131)
  - The first (1−o(1))-approximate single-pass matching in o(n²) space and o(n)-update dynamic algorithms use the regularity lemma, giving (log* n)^{Θ(1)} savings; they also give a streaming algorithm whose space is bounded by RS density, "the first to use them as an upper bound tool". — [Assadi–Behnezhad–Khanna–Li, STOC 2023](https://dl.acm.org/doi/10.1145/3564246.3585110)
  - Dynamic matching via ordered RS graphs: "fully reduces the algorithmic problem… to a purely combinatorial problem of upper bounding ORS(n)", with n^{o(1)} ≤ ORS(n) ≤ n^{1−o(1)}. — [Assadi–Khanna–Kiss, SODA 2025](https://epubs.siam.org/doi/10.1137/1.9781611978322.96)
  - ORS(n) ≥ Ω(n^c) implies RS(n) ≥ Ω(n^{c(1−δ)}). — [Pratt arXiv 2502.02455](https://arxiv.org/pdf/2502.02455)
- [PROVEN] 3SUM-based hardness for distance oracles and 4-cycle listing uses BSG and Ruzsa covering. — [Abboud–Bringmann–Fischer, STOC 2023](https://dl.acm.org/doi/10.1145/3564246.3585240) Related work reduces 3SUM instances to Sidon sets. — [Jin–Xu arXiv 2211.07048](https://arxiv.org/pdf/2211.07048) Neither relies on 3-AP-free sets.
- [UNVERIFIED] A Nov 2026 page titled "Which Fine-Grained Lower Bounds Survive the Refutation of 3SUM and APSP?" refers to algorithms "[AV26]" that refute the (Strong) 3SUM and APSP hypotheses. The source is unfamiliar and unverified. — [hexagonmath.org 2611.00388](https://hexagonmath.org/pdf/2611.00388v1)

### Inferences
- [INFERENCE] The RS regimes differ:
  - (i) about n/3 matchings each of size n^{1−o(1)}, which is Behrend/r_3-driven;
  - (ii) induced matchings of linear size, n^{Ω(1/log log n)} ≤ RS(n) ≤ n/2^{O(log* n)}, used in streaming;
  - (iii) AMS nearly complete graphs.
  
  r_3 asymptotics bear directly only on (i). Streaming and dynamic complexity live mostly in (ii) and (iii), so an r_3 formula has little algorithmic consequence there.
- [SPECULATION] Improvements in the KM machinery (Bloom–Sisask 1/9, Raghavan 1/6) might improve AFKLM's (log n)^{1/7} BMM saving, if the grid-regularity decomposition inherits the improved sifting. I found no source.

### Gaps
- The "3SUM/APSP refuted" claim is unverified and could matter for algorithmic detection of 3-APs, a 3SUM-equivalent variant (Dudek–Gawrychowski–Starikovskaya, STOC 2020, seen only as a citation inside Jin–Xu; not verified).
- No source for KM improvements feeding back into BMM exponents.

---

## Gaps, holes and blindspots

1. **Resolution blindspot (structural):** every portal found sees r_k only through log(N/r_k(N)) at best, or through coloring numbers, which lose an O(log N) factor. None detects a multiplicative asymptotic. Literal Erdős #142 formulas are invisible to all portals. No source discusses this. [My inference]
2. **No KM-to-primes transference found.** The best 3-AP-in-primes bound appears to still be Naslund's (log log N)^{−1+o(1)} (2015), per the Teräväinen–Wang (Mar 2026) introduction. Status as of Nov 2026 is [UNVERIFIED].
3. **No property-testing theorem derived from Kelley–Meka found.** The query complexity exp((log 1/ε)^{θ}), θ ∈ [2, 6+o(1)], for testing 3-AP-freeness in Z_N is my derivation.
4. **RS / triangle removal remains tower versus quasi-polynomial** (Fox's tower of height O(log 1/ε) against Behrend's (1/ε)^{c log 1/ε}). No KM-type progress for general graphs was found.
5. **The OpenAI ω ≤ 9/4 primary manuscript was not read.** "No 3-AP-free sets used" is inferred from Shpilka's exposition. The Lean formalization and the Dogan et al. paper were not checked.
6. **The exact form of Alon 2002's testing lower bound** was seen only secondhand.
7. **CFL 1983 equivalence constants** (additive versus multiplicative; Exactly-N versus mod-N) were not verified from a clean primary copy.
8. **Kelley–Lyu (arXiv 2505.01587)** was not read; Ω(n^{1/2}) is per JLLOS.
9. **Context of the "(log|G|)^{1/11}" exponent** in the JLLOS ECCC text is unclear.
10. **Fischer et al. 2002 RS construction** (n^{c/log log n}) not inspected; unknown whether it is Behrend-type.
11. **Kong–Shangguan–Wang BES (9,6)** construction seen only via MathWorld.
12. **The ergodic "first-recurrence-time ↔ inverse r_3" correspondence** has no source; derived by me.
13. **The W(4,r) ≤ exp(r^C) consequence** of Green–Tao is my derivation.
14. **Erdősproblems.com #721 page** not fetched; only an erdosproblems.ai mirror of unclear provenance.
15. **No theorem linking integer r_3 to coding bounds** (Lee or spherical codes); only finite-field caps ⇔ codes.
16. **No structural optimality theorem** for Behrend-type (convexity-based) constructions found.
17. **No source on whether EHPS's constant propagates in print** to RS graphs, removal lower bounds, W(3,r) or NIH promise equality (it does automatically, but nobody has stated it).
18. **No quantum, statistical-physics, economics or mechanism-design portal found.** Not searched exhaustively; likely none.
19. **Model-theory portals** (stable or NIP arithmetic regularity) not searched (cross-link 08a).
20. **Whether improved KM machinery improves AFKLM's BMM exponent 1/7:** no source.
21. **k ≥ 5-party NOF lower bounds** beyond hypergraph-removal strength: none found.
22. **No literature on the communication twin of Erdős's r_k/r_{k+1} question** (k- versus (k+1)-party Exactly-N); speculative.
23. **3-AP detection algorithms** (fine-grained) and the alleged 2026 refutation of 3SUM: unverified.
24. **Slice rank of the Salem–Spencer "midpoint tensor" C_M** over Z_M (prime M): not verified.
25. **Supersaturation function c(ε) for 3-APs in Z_N:** no source gives its current best two-sided bounds explicitly.
26. **Time-sensitivity:** several 2026 arXiv preprints (Fox–Hunter, Cao, Raghavan, Teräväinen–Wang, Dahia, DEK+26, Pass, Shpilka) are unrefereed. Their status could change, and I could not verify later versions beyond the fetched ones.

## Contradictions / disputed points

1. **Exactly-N deterministic lower-bound normalization.** KLM write "the best known lower bound on its deterministic communication complexity is Ω(log log N) [BGG06, LS21b]" with N the input range ([KLM](https://eccc.weizmann.ac.il/report/2023/124/download/)). BGG's own abstract gives Ω(log log n) with n the bit length, i.e. Ω(log log log N) ([BGG](https://www.cs.umd.edu/~gasarch/papers/multicomm.pdf)). Shkredov's (log log N)^{−c} corners bound would give exactly the latter. This is likely a normalization slip in KLM. [UNVERIFIED which is intended]
2. **EHPS constant in natural-log form.** The cap-set survey ([arXiv 2408.02328](https://arxiv.org/html/2408.02328v1)) writes N·exp(−(C+o(1))√log N) with C = 2√(log(24/7)·log 2). With natural logs that is about 1.848. Converting EHPS's base-2 constant 2√(log₂(24/7)) gives 2√(ln(24/7)) ≈ 2.220 (my Python check). The survey formula appears to be a typo; the Behrend entry 2√(log 4) ≈ 2.355 in the same survey is consistent.
3. **Raghavan's lower-order term.** The abstract gives exp(−c·(log N)^{1/6}·(log log N)^{−1}); Theorem 1.4 in v3 gives exp(−Ω((log N)^{1/6}(log log N)^{−1/6})); the thesis says (log N)^{1/6−o(1)}. Cao quotes (log n)^{1/6}/log log n. These are minor and immaterial at the exponent level. ([arXiv 2603.27045](https://arxiv.org/html/2603.27045v3))
4. **The ω record chain.** Shpilka: the best published bound before OpenAI's 9/4 was 2.37134 [ADVW+25], and DEK+26 report 2.37118. MathWorld also lists an "earlier announcement by OpenAI (2026c)" of ω_F < 2.371054886…, which would beat DEK+26's 2.371177. The ordering and publication status of these 2026 claims is inconsistent across sources. ([Shpilka](https://eccc.weizmann.ac.il/report/2026/281/download/), [MathWorld](https://mathworld.wolfram.com/MatrixMultiplicationExponent.html), [DEK+26](https://arxiv.org/html/2608.16884v1))
5. **The k = 4 prime bound.** The Teräväinen–Wang abstract states exp(−(log log log N)^{c_k}) for all k ≥ 4. Grimmelt–Teräväinen attribute δ_{4,P}(N) = (log log N)^{−c} for k = 4 to the same paper. Both may hold (a better k = 4 bound inside TW), but the summaries differ. ([TW](https://arxiv.org/pdf/2603.09281), [GT](https://arxiv.org/pdf/2607.28091v1))
6. **W(3,k) upper exponent staleness.** The erdosproblems mirror says exp(O((log k)⁹)) (Bloom–Sisask); Cao (2026) uses Raghavan to get exp(O((log k)⁶(log log k)⁶)). The database likely lags; cross-link 10.
7. **Date oddity.** The MathWorld BES page is dated 2026-10-26 by the search index yet cites "arXiv 2611.05261v2, 3 Nov 2026". Probably an indexing artifact.
8. **"Outdated" figures in older sources.** The Fox–Huang–Sudakov (2015) and Conlon–Fox (2013) texts state Roth upper bounds of N/log^{1−o(1)} N. They are superseded by Kelley–Meka and successors; their RS statements remain current.
9. **Meaning of "the Coppersmith–Winograd method that would have shown ω=2".** The Discrete Analysis editorial says the sunflower result ruled out "a method proposed by Coppersmith and Winograd". Other sources attribute the ruled-out conjecture to Cohn–Kleinberg–Szegedy–Umans' strong USP conjecture (via Alon–Shpilka–Umans). This is plausibly the same lineage, since CW's construction implicitly used USPs (Fu–Kleinberg), but the attribution is muddled.

## Weird, opposite and distorted angles in this scope

1. **The 2-D problem has denser extremal sets than the 1-D problem.** Corner-free sets are known at density 2^{−1.822√log₂N} (Green) while 3-AP-free sets are known only at 2^{−2.667√log₂N} (EHPS), although corners imply Roth. The Ajtai–Szemerédi lift x−y∈A is lossy, and communication complexity found the better corners. ([Green](https://arxiv.org/abs/2102.11702), [EHPS](https://arxiv.org/abs/2406.12290))
2. **Constructions that come from algorithms (the reverse tunnel).** Linial–Shraibman obtained combinatorial objects from protocols, and Alon–Shraibman obtained RS graphs from protocols. For r_3 itself the analogous "protocol for Equality with a 3-AP promise" has never produced a better set. A cheaper NIH protocol would be a Behrend-beating construction. [SPECULATION as an attack route]
3. **The ω-portal is evaporating.** Salem–Spencer sets were essential to CW in 1990; Strassen's degenerations "obviate" them; the 2026 ω ≤ 9/4 proof (if correct) uses root-of-unity separation instead. Even the newest laser-method papers cite the 2024 Behrend improvement while using only M^{1−o(1)}, a citation that is decorative for ω.
4. **A linguistic mirror.** Behrend sets are midpoint-free because a sphere is strictly convex. The 9/4 proof's key step is a "midpoint degeneration" C(a,b) ⊗ B_X(2) ⊵ C(a,b+s) + C(a,b−s), a midpoint-concavity statement about rates. The extremal 3-AP problem avoids midpoints while the record MM proof exploits them. Probably a coincidence. [SPECULATION]
5. **"Finer" theorems can be exponentially harder.** Roth's density is now quasi-polynomial, but Green's popular-difference refinement provably needs tower-type N_0(ε) (Fox–Pham–Zhao). Removal lemmas sit at tower height O(log 1/ε). The graph proof of Roth, the most "portable" one, is the worst quantitatively.
6. **Orthogonal limits.** Erdős #142 fixes k and sends N → ∞. W(k,2) sends k → ∞ with r fixed, and its bottleneck is k-AP-free sets of density 1/r in [r^{(1+Ω(1))k log k}] (Fox–Hunter). This is a "large-k Erdős 142" that nobody has formulated as such.
7. **Uncanny pseudorandomness.** Random Behrend/Cayley graphs look quasi-random on fairly small vertex subsets (AKKR), yet every edge lies in exactly one triangle. They imitate randomness while hiding an extreme local structure, which is why testers cannot detect them cheaply.
8. **Game-theoretic underside.** The NOF model is literally the hat game (each player sees everyone's number but their own). The dense model theorem's cleanest proofs are von Neumann min-max games between a model-builder and a distinguisher (RTTV/Nisan, Gowers via Hahn–Banach). Erdős #142's TCS shadows are games.
9. **AI in the tunnels.** OpenAI's claimed ω ≤ 9/4 was "attributed to an internal OpenAI model" (MathWorld). AlphaEvolve gave ω < 2.371177. A 2026 Szemerédi-with-random-differences paper credits "GPT 6 Astra" for a key idea, which happens to share a name with one of the parallel agents in this project. FunSearch produced cap-set records. The fields adjacent to Erdős #142 are where AI contributions are being reported in 2026. Cross-link to 05 and 10.
10. **Carries as the hidden villain** (see §8): integer AP problems "pretend" to be Z^n through digits without carries; protocols must communicate carries; finite fields suffer wraparound. All three improvements of 2021–2024 (LS, Green, EPS/EHPS) are better ways of handling carries or wraparound. [HEURISTIC]
11. **Coloring versus density distortion.** Communication complexity sees coloring numbers, Erdős sees densities. The two differ by a log N factor, which is precisely the precision an "asymptotic formula" adds.
12. **Primes lag the integers in an inverted way.** For 3-APs the integer bound is exp(−(log N)^{1/6}), but the primes have only (log log N)^{−1+o(1)}, worse than the integer bound from 2014. In the primes, 3-APs are "behind" while k ≥ 4 got 2026 attention.
13. **The finite-field portal is a decoy for integers.** Fox–Lovász's tight polynomial removal and Blasiak et al.'s matrix-multiplication obstructions are triumphs of the exponential-scale theory, yet they say nothing about integer r_3. EHPS nonetheless used F_p^n as a laboratory to improve the integer construction, so the decoy became a workshop.

## Leads not followed (and why)

- **OpenAI's primary ω ≤ 9/4 manuscript; Dogan et al. 2026; Zuiddam's Lean repo.** Not located within budget. They would confirm whether any 3-AP-free/Salem–Spencer step remains.
- **Strassen 1987 ("Relative bilinear complexity…")** to check precisely how degenerations avoid Salem–Spencer. Budget.
- **Kelley–Lyu arXiv 2505.01587; Pratt ITCS'24 (skew corners); Milićević arXiv 2404.07180.** Budget; secondary statements sufficed for this map.
- **Kong–Shangguan–Wang arXiv 2611.05261 (BES (9,6)).** Seen only via MathWorld; belongs partly to scope 06/09.
- **"Gowers-uniform sets with few arithmetic progressions" (arXiv 2611.29676)** and **"Narrower arithmetic progressions in the primes" (arXiv 2611.23488).** Possibly relevant to transference limits; not read.
- **Briët–Castro-Silva (EJC 2024)** and Green–Ruzsa arithmetic Kakeya. Only via Dahia; LDC detail beyond scope.
- **Hunter's forthcoming large-k building-block paper** (announced in arXiv 2401.16106). Scope 04.
- **"[AV26]" refutation of 3SUM/APSP** (hexagonmath.org). Unfamiliar source; verifying it would need primary papers; tangential to r_k.
- **Dudek–Gawrychowski–Starikovskaya (3-LDT equivalences, 3-AP detection).** Tangential (algorithmic detection, not extremal size).
- **Fox–Pham popular differences in F_p^n.** Only a Wikipedia mention; not needed beyond FPZ.
- **Model-theoretic regularity, graph limits and quantum NOF portals.** Not searched; likely thin; belongs partly to 08a and 12.
- **Kelley–Meka FOCS'23 and Bloom–Sisask originals for their stated corollaries (vdW, F_q^n).** Scope 02.
- **Fischer–Lehman–Newman–Raskhodnikova–Rubinfeld–Samorodnitsky (STOC 2002) RS construction and monotonicity-testing lower bounds.** Budget; would clarify whether the linear-matching regime is Behrend-related.
