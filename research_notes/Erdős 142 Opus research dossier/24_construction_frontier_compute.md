# 24 · Lower-bound frontier (compute): EHPS-block optimisation and walls, crossover reconciliation, limit theorems, 4-AP comparisons

> AI-assisted working notes by `claude-opus-5-5` (research subagent 24), 2026-11-30. Not peer-reviewed; no human specialist has checked anything here. Scope: the construction side of Erdős #142. It covers numerical and rigorous work on EHPS-type building blocks, exact crossover counts, "wall" or limit theorems for level-set constructions, and 4-AP versus 3-AP constructions at feasible N. Cross-links: 03 (k=3 lower bounds), 12 (I-06, I-07, I-08), C1 (computations), 90 (C-09, U-09, R4), 91 (SP-15, SP-19), V_blockbusting (M28, M46), V_beliefs-games (M08).
>
> **Tags.**
> - [PROVEN] means a complete proof in a cited paper or preprint, or, where marked "own", an elementary proof written out here (not refereed).
> - [PROVEN-comp] means an exact-arithmetic computation of my own that I re-checked independently (brute force, explicit set, or a second algorithm). It is correct only if the code is correct, and the code has not been audited by anyone else.
> - [CONSENSUS], [HEURISTIC], [SPECULATION] and [UNVERIFIED] have their usual meanings.
>
> **Code and outputs** (ephemeral session scratchpad, *not* in the project folder): `E:\Temp\claude\0172d9c51aac2f3f\70dfd4ed-4e1f-4327-9287-24c0f417adf2\scratchpad\e142_24\`
> - `spheres.py`: digit-DP counting library.
> - `validate_ggk.py` and `validate_ggk.json`: brute-force checks and the GGK reproduction.
> - `certify.py` and `certify_<family>.json`: certified crossovers.
> - `verify_even.py`, `misc.py` and `misc.json`: explicit sets, the J_p table, 4-AP checks.
> - `fourap.py` and `fourap.json`.
> - `ehps.py`, `ehps2.py` and `ehps2.json`: EHPS block on grids, and the finite-N estimate.
> - `blocks.py`, `rankmilp.py`, `nmp5.c` and `block_d*_m*.json`: block maxima.
>
> Python 3.12 + NumPy 2.5.4 + SciPy 1.18.1 (HiGHS); gcc -O2 for `nmp5.c`. Nothing in the project folder was modified except this file.

**Headline results (each is detailed and sourced below).**

1. **The I-07 "torus-slice wall" is a theorem for the fixed-block slice class, and it is Hunter's 2024 barrier made rigorous.**
   - The EHPS proof is explicitly block-generic, so premise (a) holds.
   - Every admissible block transfers to F_p^n for every odd prime p (random-shift discretisation plus EPS Prop 2.4), so the transfer premise also holds.
   - θ < 2 is impossible for blocks with interior, so premise (b) is "θ ≥ 2" and the wall holds a fortiori.
   - Hence any fixed block of any dimension has efficiency μ(T)^{1/d} ≤ J_∞ = 0.841434, and C_nat ≥ 1.17524.
2. **Sharper walls in low dimension (new as far as I can tell).**
   - *Any dimension:* the max-point reflection argument gives μ(T) ≤ 1/2 for every admissible block. So a **1-dimensional block can never beat Behrend**, since d = 1 gives exactly 2√(2 ln 2).
   - *2D:* μ(T) ≤ D_2(5) = **2/5 exactly**. This was found by exhaustive search: Z_5² has 35,200 non-mid-point-reducible 10-subsets through 0 and none of size 11. So every 2D EHPS-type block has area in [7/24, 2/5], and the best possible 2D constant is C_nat ≥ **1.9145** (base 2: 2.2995).
   - *3D:* μ(T) ≤ 1/3, from the F_3³ cap set, so C_nat ≥ 1.7116.
3. **EHPS's own potential is about 10⁴ times more spread than necessary.** On grid points of EHPS's T (m = 24, 36, 48) the LP-minimal potential range is 3.1, 6.8 and 9.6, against EHPS's f range of 2.0·10⁴, 4.6·10⁴ and 8.3·10⁴.
   - With EHPS's f as written, the construction overtakes Behrend's torus construction only near **N ≈ 10^5416** (local-CLT estimate).
   - With a near-minimal potential the estimate drops to about 10^274.
4. **The crossover conflict (C-09) is resolved: every number is right for its own construction family.**
   - **Gasarch–Glenn–Kruskal's SPHERE-NZ data are of a set that is *not* 3-AP-free.** Their Thm 4.18 statement and §4.5.4 wording restrict the wrong level. My reproduction matches 11 of 16 tabulated values exactly, and contains the explicit 3-AP (−4915, −4914, −4913) at n = 10⁴.
   - The *valid* version (Thm 4.18's proof) still beats base-3 at 10⁹ (573,888 vs 524,288).
   - Certified exact first wins over the base-3 set:

     | Family | First win over base-3 |
     |---|---|
     | Corner sphere (C1's family) | N = 174,104,654,246,676 |
     | GGK odd centred sphere | between 10⁹ and 10¹⁰ |
     | Valid two-level union | N = 333,544,192 |
     | **Centred sphere with an even number of digit values** (half-integer centre, sums of odd squares ≡ k mod 8: a minimal-convex weight) | **N = 52,406** (1025 vs 1024); wins at *every* N in (249,794,167, 10¹⁸] |

   - The base-3 set is itself the m = 2 member of the centred-sphere family, so the "crossover" is a jump of the optimal digit count from m = 2 to m = 4.
5. **By-product (novelty UNVERIFIED).** The MILP found non-mid-point-reducible blocks in Z_7² (19 points), Z_8² (27 points) and Z_9² (29 points). Via EPS Prop 2.4 these give r_3(F_7^n) ≥ 4.3589^{n−o(n)}, r_3(Z_8^n) ≥ 5.1962^{n−o(n)} and r_3(Z_9^n) ≥ 5.3852^{n−o(n)}. EPS and EHPS (2024) state that the best previous bounds for these moduli were 4^n, 5^n and 5^n.
6. **4-AP versus 3-AP at feasible N.**
   - Adjacent-level sphere unions are 4-AP-free and tie (ratio 0.92–1.13) with the parity-optimised 3-AP sphere from 10⁷ to 10¹⁸.
   - The computer-found 4-AP product construction (exponent 0.72206) beats every 3-AP construction by up to about 3× for N ≤ 10¹⁴ and loses from about 10¹⁶ on.

---

## Q1. Can numerical optimisation over admissible blocks (T, f) with f(x)+f(z) ≥ 2f(y)+|x−z|² beat EHPS's 7/24 (c₂ = √(7/24))?

### Takeaway
**Not yet: no improved continuum block was found, so the question is still open.** But it is now boxed in rigorously. Any 2D admissible block has area μ(T) ≤ 2/5, so the 2D-block route can at best move the natural-log constant from 2.2200 to ≥ 1.9145. Any block of any dimension has μ(T) ≤ 1/2, so 1D blocks are exactly Behrend. The fixed-block family as a whole is capped at efficiency 0.841434, i.e. C_nat ≥ 1.17524. The numerical evidence also shows that EHPS's *potential* is grossly non-optimal: the area 7/24 is not the binding issue at finite N, but the potential's spread is.

### Cited Findings
- **EHPS's own words.** Their 2D blocks "of area close to 7/24" are "somewhat ad-hoc", and "an improved choice for these building blocks with larger area would automatically carry over to numerical improvements of the constant C = 2√log₂(24/7) in Theorem 1.1 and the constant 7/24 in Theorem 1.3" [PROVEN, as authors' statement] — [EHPS arXiv:2406.12290v1, pp. 3–4](https://arxiv.org/pdf/2406.12290v1).
- **EHPS Definition 4.1** [PROVEN] — [EHPS p. 9](https://arxiv.org/pdf/2406.12290v1):
  - T₁ = {(a,b) ∈ [1/2,1)×[0,1) : 2/3 < a+b ≤ 7/6};
  - T₂ = {(a,b) ∈ [1/2,1)×[0,1/2) : 7/6+ε ≤ a+b ≤ 17/12};
  - T₃ = {(a,b) ∈ [0,1/2)×[1/2,1) : 7/6+ε ≤ a+b ≤ 17/12, 2a+b ≥ 3/2+ε};
  - areas 7/36, ≥ 15/288 − ε/2 and ≥ 13/288 − ε/4, total ≥ 7/24 − ε;
  - potential f(x) = (24/ε²)(x₁+x₂)² + 6g(x₁), with the folded parabola g(t) = t² on [0,1/2) and (t−1/2)² on [1/2,1), so f ≤ 100/ε².
- **EPS's original 7/24 set** is a different two-piece set, T₁ ∪ T₂ in [EPS Def. 3.4](https://arxiv.org/abs/2401.12802), with areas 71/288 + 13/288. **Hunter's simpler 9/32 block** is U₁ ∪ U₂ in [Hunter v1 Def. 1](https://arxiv.org/pdf/2401.16106v1) [PROVEN].
- **Hunter (Remark 1.1):** "it seems likely that neither constant [9/32, 7/24] is optimal" [authors' opinion] — [Hunter v1](https://arxiv.org/pdf/2401.16106v1).
- **EPS framework** [PROVEN] — [EPS Defs. 2.1–2.3, Prop. 2.4, §4](https://arxiv.org/abs/2401.12802):
  - S ⊂ Z_m^d is *non-mid-point reducible* (NMP-reducible) if every non-empty S′ ⊆ S contains a point that is not the midpoint of two distinct points of S′ (even m also needs a "cousin" clause);
  - then r_3(Z_m^n) ≥ |S|^{n/d − O(log n)};
  - §4 explicitly invites computer searches for NMP-reducible subsets of Z_m² larger than (7/24)m², or of F_p^d larger than (√(7/24)·p)^d;
  - the F_5 record (35^{1/3})^n came from a computer-found 35-point subset of Z_5³ (Elsholtz–Lipnik–Siebenhofer, cited there).
- **Own derivation, equivalence** [PROVEN, own, elementary]. For odd m, S admits a strictly convex potential (f(x)+f(z) > 2f(y) whenever x+z = 2y and x ≠ z) **iff** S is NMP-reducible.
  - (⇒) The point of maximal f in any S′ is a non-mid-point of S′.
  - (⇐) Peel in order y₁, y₂, … and put f(y_i) = 3^{|S|−i}.
  - For even m the same holds with cousin pairs given equal f.
  - So "admissible discrete block" and "NMP-reducible set" are the same object.
- **Own derivation, Wall W1: the reflection bound** [PROVEN, own]. Let (T, f) be any admissible block in [0,1)^d (Prop. 2.2 form, f bounded). Take y₀ with f(y₀) ≥ sup f − η. For x ∈ T with z ≡ 2y₀ − x also in T and z ≠ x, we get f(x)+f(z) ≥ 2f(y₀) + |x−z|², which forces |x−z|² ≤ 2η. Hence μ(T ∩ (2y₀ − T)) → 0 as η → 0, while it is at least 2μ(T) − 1. So **μ(T) ≤ 1/2 in every dimension.**
  - The discrete version: |S| ≤ (m^d + #{x : 2x = 2y₀})/2.
  - This gives D_1(m)·m = ⌊m/2⌋ + 1 exactly.
- **Own computation, 1D check** [PROVEN-comp]: an exact MILP gives max |S| = ⌊m/2⌋+1 for m = 2…13, 15, 16, 17, 20, 24 (`block_d1_*.json`), matching W1.
- **Own derivation, Wall W2: discretisation bound** [PROVEN, own]. For every m ≥ 2 and every admissible block, μ(T) ≤ D_d(m), where D_d(m)·m^d is the largest NMP-reducible subset of Z_m^d.
  - Proof: S_a = {r ∈ Z_m^d : a + r/m (mod 1) ∈ T} satisfies E_a|S_a| = μ(T)m^d.
  - f(a + r/m) is a strictly convex potential on S_a, because r+t ≡ 2s (mod m) ⇔ the torus points satisfy x+z ≡ 2y (mod 1), and r ≠ t ⇒ |x−z| > 0.
  - This is the same random-shift device as [EPS Fact 3.7](https://arxiv.org/abs/2401.12802) and [EHPS Prop. 3.1](https://arxiv.org/pdf/2406.12290v1), run in reverse.
- **Own computation: values of D_d(m)** [PROVEN-comp unless marked]:

  | d | m | D_d(m)·m^d | Density | Efficiency | How obtained |
  |---|---|---|---|---|---|
  | 2 | 3 | 4 | 4/9 | 0.6667 | Cap set; also the rank-MILP |
  | 2 | 4 | 9 | 9/16 | — | Even-m cousin bonus |
  | 2 | **5** | **10** | **2/5** | 0.6325 | **Exhaustive C search** (`nmp5.c`): 1,307,504 10-subsets containing 0 tested, 35,200 reducible; 1,961,256 11-subsets containing 0 tested, **0 reducible**. By translation invariance, no NMP-reducible 11-subset of Z_5² exists |
  | 2 | 6 | 16 | 4/9 | — | Potential MILP |
  | 2 | 7 | ∈ [19, 29] | ≥ 0.3878 | — | Incumbent verified by peeling; not closed in 600 s |
  | 2 | 8 | ∈ [27, 44] | — | — | — |
  | 2 | 9 | ∈ [29, 46] | — | — | — |
  | 3 | 3 | 9 | 1/3 | — | Cap number of F_3³ |
  | 3 | 4 | ∈ [27, 36] | ≥ 0.4219 | 0.75 | Potential MILP, 900 s, not closed. Efficiency 0.75 = (m+2)/(2m) only matches the known 3^n for Z_4^n (Elsholtz–Pach), so no gain and no useful 3D upper bound |
  | 3 | 5 | unfinished | — | — | Run still going at write-up (a value ≥ 36 would beat the F_5 record 35^{1/3}) |
- **EHPS's block checked on grids** [PROVEN-comp, `ehps.py`]. On even grids m = 24, 36, 48 (ε = 1/m), every one of the 2,922 / 16,153 / 53,540 grid triples satisfies EHPS's inequality. The minimum slack is −2·10⁻¹¹, i.e. zero up to floating point. This validates both the triple-enumeration code and EHPS's Prop. 2.2 numerically.

  | m | Grid points in T | Density | EHPS f range | LP-minimal range (same points) |
  |---|---|---|---|---|
  | 24 | 154 | 0.2674 | 19,993 | 3.117 |
  | 36 | 356 | 0.2747 | 46,177 | 6.763 |
  | 48 | 642 | 0.2786 | 83,161 | 9.566 |

  The LP minimises the range of *any* potential with gap |x−z|² on the same points. (The m = 72 LP failed: out of memory.)
- **Finite-N estimate for the EHPS construction** [HEURISTIC, `ehps2.py`].
  - Method: local-CLT window δ²/2 with δ = N^{−1/n}/4 (Green–Wolf form, as in [EHPS p. 8](https://arxiv.org/pdf/2406.12290v1)); μ(T_ε) and Var f computed numerically on a 1600² grid; ε optimised over {0.001, …, 0.05}; n optimised.
  - EHPS-as-written beats Behrend's torus construction (block [0,1/2)², f = 2|x|²) only for log₁₀N ≳ **5416**.
  - With an "optimistic" potential of standard deviation 0.05/ε (motivated by the LP ranges above) it does so for log₁₀N ≳ **274**.
  - Sample margins (log₁₀ of EHPS/Behrend): −4.17 at N = 10¹⁰, −3.95 at 10¹⁰⁰, −3.00 at 10¹⁰⁰⁰, +2.03 at 10¹⁰⁰⁰⁰.

### Inferences
- **Where an improved 2D block can live.** The window is 7/24 = 0.2917 ≤ μ_best(2D) ≤ 0.4, i.e. 2.2200 ≥ C_nat(best 2D) ≥ 1.9145 (base 2: 2.6665 ≥ C₂ ≥ 2.2995) [PROVEN bounds; the optimum is unknown].
  - If D_2(7) = 19 and D_2(9) = 29 are optimal (unproven), the upper bound tightens to 0.3878 and then 0.358.
  - The sequence D_2(m) presumably decreases towards the continuum capacity [HEURISTIC].
- **"Numerical optimisation" in the I-06 sense mostly measures discreteness bonuses at small m** [HEURISTIC].
  - Grid optima at small m exceed continuum capacity by O(1/m). For example D_1(m) = 1/2 + O(1/m), and the 19/49 of Z_7² is a *discrete* object, not a continuum block.
  - Grid feasibility is a *necessary* condition for continuum blocks. That is why it yields rigorous **upper** bounds (W2) but not constructions.
  - A *sufficient* continuum test exists but was not implemented: cells with f = α_C + β_C·x + xᵀQx, Q ⪰ 2I, reducing to linear constraints at polytope vertices (see Leads).
- **Range is the real finite-N lever** [HEURISTIC].
  - EHPS's 24/ε² weight on (x₁+x₂)² is needed only for the ε-wide separation of T₁ from T₂ ∪ T₃ in s = x₁ + x₂.
  - On the same grid points the LP shows a potential about 10⁴ times narrower.
  - Even in the continuum, the minimal range plausibly scales like 1/ε rather than 1/ε²: the LP ranges grow roughly linearly in m = 1/ε.
  - For the asymptotic constant only μ(T) matters. For any *feasible-N* EHPS-type construction, the potential's spread decides everything.
- **Torus-metric relaxation (own observation)** [PROVEN, own]. EHPS's gap uses differences of representatives in [0,1). The slicing argument and both deductions (Prop. 3.1 and Green–Wolf) remain valid with the weaker torus distance ‖x−z‖²_𝕋. So blocks only need f(x)+f(z) ≥ 2f(y) + ‖x−z‖²_𝕋, a strictly larger admissible class. Its effect on the optimum is unknown.
- **The same blocks double as F_p^n constructions** (see Q2 and the headline by-product). Discrete NMP-reducible blocks are exactly what EPS Prop. 2.4 needs.

### Gaps
- No continuum block with area > 7/24 was found or certified. The cell-based rigorous LP and a shape search were not run (time).
- D_2(m) is exact only for m ≤ 6. D_2(7), D_2(8) and D_2(9) are open (dual bounds 29, 44, 46). D_3(4) and D_3(5) did not finish, and D_d(m) for m ≥ 10 was not attempted.
- The MILP optima for m = 4 and m = 6 used a potential-range cap R = 300 (big-M). Only m = 3 and m = 5 are certified cap-free (m = 3 by the cap-set argument and the rank-MILP; m = 5 by exhaustive search).
- The continuum minimal-range scaling (1/ε versus 1/ε²) is inferred from grids with ε = 1/m only. It is not separated from the grid effect.
- The finite-N EHPS estimate is a CLT heuristic with a δ = N^{−1/n}/4 union bound, Behrend only in torus form, and a coarse ε list. The exact CRT implementation at concrete N was not done.

---

## Q2. Does the proof of EHPS Theorems 1.1–1.3 accept a generic admissible block, and must θ = 2 hold? (The premises of the torus-slice wall I-07)

### Takeaway
**Yes on both counts, and the wall is a theorem for its class.**
- (a) The deduction Prop. 2.2 ⇒ Prop. 2.1 ⇒ Theorems 1.1–1.3 uses only the measure of T, a bound on f, and the inequality. The authors say an improved block "would automatically carry over". The d-dimensional version is the same argument with n/2 replaced by n/d.
- (b) The transfer that I-07 needed, from a generic block to F_p^n for every p, holds for *every* admissible block via discretisation and EPS Prop. 2.4.
- (c) A quadratic gap is forced: θ < 2 is impossible for any block with interior (convexity plus Alexandrov), and θ > 2 only worsens the slicing loss. So the premise is really "θ ≥ 2", and the wall holds a fortiori.

The wall itself, efficiency ≤ J_∞ = 0.841434 and C_nat ≥ 1.17524, is **Hunter's January 2024 "natural barrier"**, stated there heuristically. I-07 is a rediscovery; its novelty claim (90 U-09) should be withdrawn. The rigorous fixed-block version and the sharper low-dimensional walls (Q1) appear to be new [UNVERIFIED novelty].

### Cited Findings
- **Prop. 2.1 from 2.2 is block-generic** [PROVEN] — [EHPS p. 5](https://arxiv.org/pdf/2406.12290v1).
  - S_j is the slice of T^{n/2} where Σf lies in [jδ²/2, (j+1)δ²/2).
  - Pigeonhole over ⌊100n³·2/δ²⌋+1 windows, using f ≤ 100/ε² and ε = 1/n, gives μ(S_j) ≥ 10⁻⁵δ²n⁻³(7/24)^{n/2}.
  - Summing the block inequality over the n/2 pairs gives Σ(x_i−z_i)² < δ².
  - No other property of T is used.
- **Theorems 1.3, 1.2 and 1.1 use only Prop. 2.1** [PROVEN] — [EHPS pp. 6–8](https://arxiv.org/pdf/2406.12290v1):
  - Prop. 3.1 via the random map φ_a(r) = a + r/m_i (mod 1) with δ = 1/m;
  - Fact 3.2, r_3(G) ≥ r_3(G×H)/|H|;
  - CRT with prime powers m_i, giving N·2^{−2√(log₂(24/7)·log₂N)}/(10¹⁴(log₂N)³(log₂log₂N)³);
  - alternatively, the Green–Wolf map a + xb, with δ = N^{−1/n}/4, giving N·2^{−2√(log₂(24/7)log₂N)}/(10⁹(log₂N)^{3/2}).
- **EHPS's explicit statement of genericity** [PROVEN as statement] — [EHPS p. 3](https://arxiv.org/pdf/2406.12290v1): quoted in Q1.
- **Ellenberg–Gijswijt:** r_3(F_p^n) ≤ (c_p p)^n with c_p → 0.841… (citing Blasiak et al., Eq. (4.11)) [PROVEN] — [EHPS eq. (1.1)](https://arxiv.org/pdf/2406.12290v1); [EPS §1](https://arxiv.org/abs/2401.12802).
- **Hunter's barrier, §5.1** [HEURISTIC, author's claim] — [Hunter v1 p. 10](https://arxiv.org/pdf/2401.16106v1).
  - Efficiency of a block S ⊂ 𝕋^t is μ(S)^{1/t}.
  - "If one were to achieve efficiency beyond > 1 − c, they would need a way to distinguish from π({0, 1/p, …, (p−1)/p}^D) for any fixed prime p… one cannot 'fix' a specific building block, but must instead do things in some parametrized fashion."
  - The barrier is stated for r_3(N) ≫ N·2^{−η2√(2log₂N)} with η < √(log₂(1/(1−c))).
- **Own computation: EG constants** [PROVEN-comp, `misc.py`]. With Γ_p = min_{0<t<1}(1+t+…+t^{p−1})/t^{(p−1)/3}, the values J_p = Γ_p/p are:

  | p | 3 | 5 | 7 | 11 | 13 | 101 | 1009 | 10007 |
  |---|---|---|---|---|---|---|---|---|
  | J_p | 0.918368 | 0.892316 | 0.879458 | 0.866699 | 0.863070 | 0.844391 | 0.841733 | 0.841464 |

  - The sequence decreases on every prime computed (3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 101, 1009, 10007).
  - The limit is J_∞ = min_s (1−e^{−s})e^{s/3}/s = **0.8414343723**, attained at s* = 2.14913.
  - Hence C_nat ≥ 2√(2 ln(1/J_∞)) = **1.175235** and C₂ ≥ **1.411601**, matching 12's "≈1.175 / 1.41".
- **Own derivation, transfer theorem (W3)** [PROVEN, own; assembled from EPS Prop. 2.4, EG and W2's discretisation].
  - Let (T, f) be any admissible block in dimension d with f bounded, and p an odd prime.
  - A random shift gives S_a ⊂ Z_p^d with |S_a| ≥ μ(T)p^d and a strictly convex potential, so S_a is NMP-reducible.
  - EPS Prop. 2.4 then gives r_3(F_p^n) ≥ |S_a|^{n/d−O(log n)}, and EG gives r_3(F_p^n) ≤ 3Γ_p^n. (Equivalently, use the k-fold product slice directly.)
  - Taking n → ∞: μ(T)^{1/d} ≤ J_p for **every** odd prime p, hence ≤ J_∞.
  - EHPS Thm 1.2 is the special case T = EHPS block.
- **Own derivation, θ-rigidity (W4)** [PROVEN, own, for blocks containing an open set; HEURISTIC for general measurable T].
  - Suppose the gap were |x−z|^θ with θ < 2.
  - On a segment inside the interior of T, f is midpoint-convex and bounded, hence convex.
  - A convex function on an interval is twice differentiable almost everywhere (Alexandrov/Lebesgue). At such a point the second difference is O(h²), contradicting ≥ (2h)^θ as h → 0.
  - A telescoping sum along long APs alone only excludes θ < 1.
  - The slicing loss is δ^θ = N^{−θ/n}. The deficit n·ln(1/c) + (θ/n)ln N is minimised at 2√(θ ln(1/c) ln N), so θ = 2 is optimal and forced.

### Inferences
- **The premise ledger for I-07** (12; V_blockbusting M28, M46; 90 A12; 91 SP-19):
  - (a) generic-block transfer: **true**;
  - (b) θ = 2: **true as θ ≥ 2**, which makes the wall hold a fortiori;
  - novelty: **Hunter 2024**.
  - Status: the wall is [PROVEN] for the class "torus/CRT embedding + slice of a single potential over products of copies of one fixed admissible block, any dimension d". The exact class statement and theorem are in Q4.
- **Varying blocks.** A product of *different* fixed blocks has efficiency equal to the geometric mean of the blocks' efficiencies, each ≤ J_∞, so the class can be widened to varying blocks [PROVEN, own].
- **A single n-dimensional block** (no product structure) still obeys μ(T) ≤ J_p^n by the same k-fold product trick [PROVEN, own]. But the slicing-loss lower bound (≈ δ² per slice) for non-product potentials is only heuristic, so the √log shape is not proved for that wider class [HEURISTIC].
- **Dimension matters for the realistic routes:**
  - 1D: exactly Behrend;
  - 2D: C_nat ≥ 1.9145;
  - 3D: C_nat ≥ 1.7116 (cap-set bound μ ≤ 1/3; the bound μ ≤ 1/2 gives only 1.3595);
  - d → ∞: 1.1752.
  - The reflection bound 2^{−1/d} and J_∞ cross between d = 4 (0.84090 < 0.84143) and d = 5 [PROVEN-comp arithmetic].

### Gaps
- θ-rigidity for measurable T without interior is not proved.
- The theorem class excludes non-slice selections: Elkin's convex-independent subsets, Salem–Spencer type classes (multi-potential slices), and union-of-level repairs. These change only lower-order factors in all known cases, but no theorem covers them.
- Whether EHPS or Hunter's forthcoming work states the generic transfer explicitly was not checked. Hunter's "Improved lower bounds for Szemerédi's theorem" (in preparation in 2024) was not located; 03 reports it absent from his arXiv list.

---

## Q3. With exact counts, optimising over (d, m) and over construction families, at what N does the best Behrend/EHPS-type set first beat the base-3 {0,1}-digit set? (Reconcile GGK ≤ 10⁹, C1 1.741·10¹⁴, 03 10^13.5–10^17)

### Takeaway
**All three numbers are correct for their own construction families. GGK's tabulated SPHERE-NZ sets are not 3-AP-free, but a valid variant of the same size class reproduces their conclusion. The best family found here first wins at N = 52,406.**

| Family (all digits a ∈ [0, m−1], base 2m−1, carry-free; translates of [0, N−1]) | First N with family > base-3 | Last N ≤ 10¹⁸ where it loses | Ratio at 10⁹ / 10¹² / 10¹⁵ / 10¹⁸ |
|---|---|---|---|
| Corner sphere Σa_i² (Behrend's textbook version; C1) | **174,104,654,246,676** (1,073,741,825 vs 2³⁰) | 1,066,175,596,628,825 | 0.294 / 0.423 / 0.963 / 3.38 |
| Odd-m centred sphere, GGK "SPHERE" convention | between 10⁹ (487,872 < 524,288) and 10¹⁰ (2,354,688 > 2,097,152) | — | — |
| Odd-m centred, full digits only (03's convention) | between 10¹³ and 10¹⁴ (03) | — | — |
| Valid two-level union, odd m, Σu² ∈ {s, s+1} with repair | **333,544,192** | 4,899,620,480 | 1.095 / 1.957 / 4.947 / 20.72 |
| **Centred sphere, any m (best m even: half-integer centre)** | **52,406** (1025 vs 1024; m = 4, base 7, Σ(2a−3)² = 30, symmetric window) | **249,794,167** | 1.805 / 2.714 / 6.634 / 25.14 |
| Centred-sphere low digits × base-3 high digits ("hybrid") | 52,831 | **226,710,457** | 1.805 / 2.618 / 6.634 / 24.71 |

All rows are [PROVEN-comp], except the GGK and 03 rows, which are reproduced or cited.

### Cited Findings
- **GGK §5 claims** [PROVEN as their claim] — [GGK arXiv:2501.01634v1 p. 43](https://arxiv.org/pdf/2501.01634v1):
  - "For 10⁹ ≤ n ≤ 10⁶⁵, the Sphere method is producing larger 3-free sets than any other method";
  - "we suspect that for n ≥ 10⁹ the Sphere method really does produce larger 3-free sets of [n]";
  - their sets use digits {−d,…,d} in base 4d+1, i.e. the box centre with odd m = 2d+1 (Def. 4.10, Lemma 4.9).
- **GGK's SPHERE-NZ** [PROVEN as written; see Contradictions] — [GGK pp. 36, 43, Tables 7–8](https://arxiv.org/pdf/2501.01634v1):
  - Theorem 4.18 states that A_{d,s,k} ∪ A_{d,s+1,k,C} is 3-free with C = "all digits non-zero" on the *outer* level s+1;
  - §4.5.4 repeats this wording ("the coordinates in the one that is s+1 away have to all be nonzero");
  - the proof applies C to the *inner* level ("by Lemma 4.15.6b.ii, for some i, y_i = 0. This contradicts the condition C", with y on level s);
  - Appendix VII labels its column SP "(SPHERE-NN)", but its numbers equal Table 7's SPHERE-NZ.
- **GGK Table 5** gives SPHERE optima, e.g. 10¹⁰: 2.35·10⁶ (d = 2, k = 11, s = 21) and 10¹⁵: 1.55·10¹⁰. **Table 7** gives SPHERE at 10¹⁵ as "1.15·10¹⁰". **Table 6** gives sizes for "a variant of the SPHERE method", with misprinted exponents at 10⁹ and 10¹⁰ — [GGK pp. 50–52](https://arxiv.org/pdf/2501.01634v1).
- **Brute-force validation of my counter** [PROVEN-comp, `validate_ggk.py`]: 96 cases (N ∈ {97, 500, 1234, 3000}; m = 2…7; corner, centred and two-level repairs; both windows). Each explicit set equals the DP count and is 3-AP-free.
- **Exact reproduction of GGK** [PROVEN-comp, `validate_ggk.json`]. Their convention is x ∈ [−n/2, n/2] with balanced digits.
  - **SPHERE matches every tabulated value for n = 10²–10¹⁶.** Examples: 10¹⁰ → 2,354,688 (d=2, k=11, s=21); 10¹⁶ → 85,747,806,720.
  - At 10¹⁵ my value 15,471,100,760 matches Table 5's 1.55·10¹⁰, so Table 7's 1.15 is a misprint.
  - **Their SPHERE-NZ equals the *invalid* statement version exactly at 11 of 16 sizes:** 10³ (58), 10⁴ (288), 10⁵ (960), 10⁶ (5376), 10⁷ (23,040), 10⁸ (106,880), 10¹² (103,822,400), 10¹³ (541,467,728), 10¹⁴ (3,660,519,360), 10¹⁵ (21,842,158,168) and 10¹⁶ (135,999,452,672).
  - It does not match at 10, 10², 10⁹ (GGK 5.97·10⁵; my invalid version 556,416), 10¹⁰ (2.89·10⁶ vs 2,800,512) or 10¹¹ (1.66·10⁷ vs 14,839,552).
  - **Explicit 3-APs inside the invalid set:** (−4915, −4914, −4913) at n = 10⁴ (d = 3, s = 14; the middle term has balanced base-13 digits (−2,−3,−1,0)) and (−35504, −35503, −35502) at n = 10⁵.
  - Minimal counterexample to Thm 4.18 as stated (own): d = 1, k = 2, base 5 gives y = (0,1) = 5 on level 1, and x = (1,1) = 6, z = (−1,1) = 4 on level 2 with all digits non-zero. So 4, 5, 6 is a 3-AP.
- **The valid version reproduces GGK's Table 6** at 10², 10³, 10⁴, 10⁶, 10⁷, 10⁸, 10⁹ (573,888 = "5.73·10^6" with a misprinted exponent), 10¹², 10¹³, 10¹⁴, 10¹⁵ and 10¹⁶ [PROVEN-comp]. Here the valid version is Thm 4.18's *proof* version: level s with no zero digit, plus level s+1.
  - **At 10⁹ the valid two-level set (573,888) beats base-3 (524,288).** GGK's qualitative "10⁹" survives once the construction is corrected.
- **C1's corner family** [PROVEN-comp, `certify_corner.json`]. The first win, certified as described under Inferences, is N* = **174,104,654,246,676**. It lies inside C1's bracket [174,104,643,090,797, 174,104,791,535,814] — [C1 §0.5, §3](C1_computation_experiments.md).
  - Last loss up to 10¹⁸: 1,066,175,596,628,825.
  - There are 7 sign changes in a 2000-point log scan.
  - This revises C1's "Behrend leads at every checked point from ~2.8·10¹⁵": the last loss is about 1.07·10¹⁵, consistent with C1 but now certified.
- **03's numbers** come from centred odd-e spheres with (4e+1)^n ≤ N, i.e. no partial top digit, giving a crossover between 10¹³ and 10¹⁴, and from plain spheres between 10¹⁶ and 10¹⁷ [own computation in 03] — [03 Q5](03_k3_lower_bounds_constructions.md).
- **Centred family** [PROVEN-comp, `certify_center.json`, `verify_even.json`, `misc.json`].
  - The first-win set at N = 52,406 was built explicitly: 1025 elements, minimum 3235, maximum 55,615, span 52,381 ≤ N. It was checked 3-AP-free by an O(n²) search, and base-3 gives 1024 there.
  - 17 sign changes up to 3.7·10⁷; certified win on every N in (249,794,167, 10¹⁸].
  - Decade values (best m): 10⁷: 35,840 (m=4); 10⁹: 946,176 (m=4); 10¹²: 136,609,792 (m=6); 10¹⁵: 28,493,256,704 (m=10); 10¹⁸: 6,909,329,474,608 (m=24).
- **Leading-term estimates** of 10^{15.7}–10^{17.7} (08b/13; V_beliefs-games M07) ignore all of the above and are irrelevant to the question [HEURISTIC].

### Inferences
- **Why the numbers differ: four multiplicative effects** [PROVEN-comp magnitudes; HEURISTIC attribution]:
  1. *Centring.* Moving the sphere to the box centre gives about 4× per shell (Var a² ≈ (4/45)m⁴ versus Var (a − m/2)² ≈ m⁴/180, a 16× variance ratio). 03 measured ≈3.8× at 10¹⁴.
  2. *Parity / minimal convexity.* With an even number m of digit values the centre is half-integral. Then v = 2a−(m−1) is odd and Σv² ≡ k (mod 8), so shells are spaced 8 apart in a variance that is 16× Var u². The effective variance is ¼ of the odd-m case, so the peak shell is ≈2× larger. Equivalently, use a strictly convex integer weight with unit second differences ('tri' weights; identical results). GGK only used odd m.
  3. *Exact top digit.* 03 required (4e+1)^n ≤ N, wasting up to a factor B in N.
  4. *Two-level unions* (≈1.2×), which need a repair.
- **The single-sphere family contains base-3** [PROVEN, own, trivial]. With m = 2, every {0,1}^k vector satisfies Σ(2a_i−1)² = k, so the base-3 set *is* a centred Behrend sphere. "First win over base-3" is literally the first N at which the optimal m moves off 2. I excluded m = 2 from every first-win search.
- **Answer to the key question.** Among the families tried, the best Behrend-type set first beats base-3 at **N = 52,406**, and beats it permanently from at most **226,710,457** (hybrid) or 249,794,167 (pure sphere).
  - "Permanently" is certified only up to 10¹⁸; beyond that the ratio grows (25× at 10¹⁸).
  - EHPS-type sets are irrelevant at all feasible N (Q1: ≥ 10^274 even optimistically).
  - The question "at what N does the best Behrend-type set beat base-3" has no family-independent answer. It is a moving target that each new trick (centring, parity, unions, hybrids, translates) pushes down. The robust statement is that the crossover is below 10⁵ (first) and below 3·10⁸ (permanent), not 10⁹–10¹⁷.
- **Certification method** [PROVEN, elementary]. Both F (a family's best count) and B3 are non-decreasing in N.
  - F(b) ≤ B3(a) certifies "no win on [a, b]"; F(a) > B3(b) certifies "win on all of [a, b]".
  - Scan a ratio-1.01 grid with binary refinement; about 5000 predicate calls per family, 1–24 s each.
  - **Caveat:** "F" means the maximum over m ∈ [3, max(14, 3m*+8)] with m* = e^{√(ln(2N)·ln2/2)}/2, over all shells, and over two windows (bottom and symmetric). A larger m or another translate could only move first wins *earlier*.
- **Core counting code** (for reproduction; `spheres.py`):

```python
def hist_le(U, w, m, allowed):          # histogram over total weight of {0<=x<=U : base-(2m-1) digits in allowed}
    B = 2*m-1; D = digits_of(U, B); k = len(D); G = zeros(k*max(w)+1); pre = 0
    for i, t in enumerate(D):            # classic digit DP with a tight prefix
        F = poly(w, allowed, k-1-i)      # (sum_{a in allowed} x^{w[a]})^(k-1-i), cached
        for c in allowed:
            if c < t: G[pre+w[c]: pre+w[c]+len(F)] += F
        if t in allowed: pre += w[t]
        else: return G
    G[pre] += 1; return G
# window [L,U] = hist_le(U) - hist_le(L-1); weights: corner a^2, centre (2a-(m-1))^2, two-level u^2=(a-c)^2
```

### Gaps
- Other translates (beyond bottom and symmetric), Elkin-type annuli with convex-independent pruning, even-m two-level repairs, multi-level unions, and hybrids with other top-digit sets were not tried. Each could only lower the first win.
- The certification is code-correctness-dependent (unaudited) and capped in m (see caveat).
- The three GGK SPHERE-NZ values at 10⁹–10¹¹ are not reproduced by any variant I tried. Their "variant" in Table 6 is also off at 10⁵, 10¹⁰ and 10¹¹.
- The comparison is only against base-3, as asked. At 52,406 the true r_3 and better small-N methods (thirds, base-5, backtracking) are far above both.

---

## Q4. Is there, or can one prove, a limit theorem for Behrend-type or level-set constructions comparable to Green–Sawhney §9, or a probabilistic model that predicts β₃?

### Takeaway
- **Green–Sawhney §9 is a limitation of the *upper-bound method*.** A CRT product of cosine-perturbed one-dimensional blocks defeats density-increment arguments beyond exp(−c(log X)^{3/4}) for square differences.
- **On the construction side a matching theorem now holds for the fixed-block slice class.**
  - Such constructions can never prove β₃ < 1/2.
  - Their constant satisfies C_nat ≥ 1.17524 for every block dimension, ≥ 1.9145 for 2D blocks and = 2√(2 ln 2) (Behrend) for 1D blocks.
- No probabilistic model predicting β₃ was found in the sources examined.

### Cited Findings
- **Green–Sawhney, arXiv:2411.17448 v2 (10 Jan 2025), Thm 1.1** [PROVEN, preprint]: if A ⊆ [X] has no two elements differing by a square, then |A| ≤ X·exp(−c₀√(log X)) — [GS p. 1](https://arxiv.org/abs/2411.17448).
- **GS §9, Prop. 9.1** [PROVEN, preprint] — [GS pp. 31–33](https://arxiv.org/abs/2411.17448).
  - For exp(−(log X)^{3/4−η}) ≤ α ≤ α₀(η) there is f: [X] → [0,1] with mean α and square-difference energy ≤ α²X^{3/2}/100.
  - Every subprogression on which f has density > 2α has length < X·exp(−log(1/α)^{1/3}).
  - f is built from ψ_p(x) = (1+ε)⁻¹(1 − ε cos(2πsx/p)) over M primes p ≡ 1 (mod 4) in [T, 2T], glued by CRT.
  - The authors "interpret this result as saying that the density increment method cannot give a bound on s(X) superior to s(X) ≪ X exp(−c(log X)^{3/4})".
  - GS also note the greedy square-difference-free sequence (OEIS A030193) "appears experimentally to have around n^0.7 elements".
- **Hunter's barrier** (Q2) is the only prior construction-side limitation found [HEURISTIC, author] — [Hunter v1 §5.1](https://arxiv.org/pdf/2401.16106v1).
- **EPS on the F_p constant** [PROVEN as statement] — [EPS §4](https://arxiv.org/abs/2401.12802):
  - the limit γ_p of r_3(F_p^n)^{1/n}/p exists for each p;
  - limsup_{p→∞} γ_p < 0.842 by EG, and γ_p > 0.54;
  - whether lim_p γ_p exists is open (Elsholtz–Pach Conj. 3.9).

### Inferences
- **Theorem (construction-side limit; own; W1–W4 combined)** [PROVEN for the stated class].
  - *Class.* A ⊂ [N] is the preimage, under a Green–Wolf or CRT torus map, of a single-window slice of Σ_j f(x_j) over a product of k copies of one admissible block (T, f) in dimension d, with n = dk and window width ≍ δ² ≍ N^{−2/n}.
  - *Conclusion.* |A| ≤ N·exp(−(C_cls + o(1))√(ln N)) with C_cls = 2√(2 ln(1/c)) and c = μ(T)^{1/d} ≤ min(2^{−1/d}, J_∞, D_d(m)^{1/d} for every m).
  - **β₃ = 1/2 is a barrier for this class. No block, in any dimension, can push the constant below 1.17524.**
  - The upper estimate of the slice measure by μ(T)^k·(window/spread) uses the CLT for sums of i.i.d. block values. It is [HEURISTIC] at the level of exact constants, but the shape statement only needs θ ≥ 2 and c < 1.
- **What would escape the theorem (the profile of a super-Behrend construction)** [SPECULATION; it extends 12's P1–P6]. Any of the following could in principle escape:
  - blocks that vary with n *and* are not products;
  - selections that are not a single potential window (multi-potential type classes, convex-independent pruning);
  - genuinely integer (carry-using) mechanisms that do not factor through a torus.
  - 12's diagonal model shows the torus/vector-space world is Behrend-sharp at the shape level. A super-Behrend set must therefore exploit carries — consistent with W3.
- **Analogy with GS §9** [HEURISTIC]. GS's limiting example is itself a "Behrend-like" CRT product of 1D blocks (ψ_p). The same product-over-primes architecture that makes Behrend/EHPS constructions work also generates the obstructions for density-increment proofs. Both sides of the √log "uncanny valley" are populated by CRT products.
- **No probabilistic model for β₃** [gap]. The nearest proxies are:
  - 12's diagonal model (β = 1/2 provable in Z_p^n with ln p ≍ n);
  - the hard-coded √log of every slice construction (this note);
  - Kelley–Meka-type exponents 1/9 and 1/6 on the upper side.
  - None is a predictive random model.

### Gaps
- No search was made for an explicit "limitation of density increment" for Roth or 3-APs (Kelley–Meka, Bloom–Sisask or Raghavan remarks). That is scope 02, and it was not done here.
- The class theorem does not cover non-product or n-dependent blocks, non-slice selections, or Elkin-type pruning.
- No literature search was made for "random construction" heuristics for β₃.

---

## Q5. Does any 4-AP-free construction beat the r_3 lower bound at feasible N (e.g. extending C1's k = 4 product construction)?

### Takeaway
**Yes, at every feasible N tested (10⁴–10¹⁸), but only by a factor of at most about 3, and there is no asymptotic separation.**
- At N ≲ 10¹⁴ the best 4-AP-free sets come from the product construction over a computer-found 48-element 4-AP-free digit set (exponent 0.72206). It beats the best 3-AP-free construction by up to about 3.1× (at 10⁷) and 2.5× (at 10¹⁴).
- For larger N, adjacent-level sphere unions (4-AP-free, not 3-AP-free) *tie* with the parity-optimised 3-AP sphere (ratio 0.92–1.13). The parity trick for 3-APs and the two-level trick for 4-APs are both worth about 2×.
- Asymptotically the best r_4 lower bound remains the inherited EHPS r_3 bound.

### Cited Findings
- **The product construction digit rule** (any k, base 2M+1, digit set D ⊆ [0, M] k-AP-free) and C1's 48-element 4-AP-free witness in [0, 106], giving exponent 0.7221 — [C1 §4](C1_computation_experiments.md).
- **Own computation: top exponents from the A003003 b-file** [PROVEN-comp, `misc.json`; b-file at `erdos142-opus-computation\data\oeis\b003003.txt`, read only], max over M+1 ≤ 142 of log r_4(M+1)/log(2M+1):
  - 0.72206 (M+1 = 107, r_4 = 48);
  - 0.72112 (114, 50);
  - 0.72081 (108, 48);
  - 0.72069 (105, 47);
  - 0.72045 (134, 56).
- **Own derivation: two-level unions are 4-AP-free** [PROVEN, own; PROVEN-comp check]. For odd m with u = a − c, take the union of the levels Σu² = s and s+1.
  - A 4-AP a, b, c, e satisfies |a|² − 2|b|² + |c|² = |b|² − 2|c|² + |e|² = 2|Δ|², by the parallelogram law with no carries.
  - So the level pattern must be (t, s, s, t) with t − s = 2|Δ|² ≥ 2. This is impossible for adjacent levels.
  - Brute-force checks: 12 explicit sets (N = 2000 and 5000; m = 3, 5, 7; both windows) are 4-AP-free and not 3-AP-free.
  - Any two levels whose difference is even are bad, so this route admits at most 2 levels.
  - Even-m (half-integer centre) unions *do* contain 4-APs (pattern −3, −1, 1, 3 in one coordinate), so the two tricks cannot be stacked cheaply.
- **Own computation: exact values at decades** [PROVEN-comp, `fourap.json`].

  | N | base-3 | best 3-AP centred sphere | 4-AP two-level | 4-AP product (lower estimate 48^⌊log₂₁₃N⌋) | best 4-AP / best 3-AP |
  |---|---|---|---|---|---|
  | 10⁴ | 512 | 320 | 432 | 48 | 1.00 (base-3 best) |
  | 10⁵ | 2048 | 1280 | 1808 | 2304 | 1.125 |
  | 10⁶ | 8192 | 7040 | 9984 | 2304 | 1.219 |
  | 10⁷ | 32,768 | 35,840 | 32,880 | 110,592 | **3.09** |
  | 10⁹ | 524,288 | 946,176 | 915,264 | 110,592 | 0.967 |
  | 10¹⁰ | 2,097,152 | 4,492,800 | 4,490,112 | 5,308,416 | 1.18 |
  | 10¹² | 50,331,648 | 136,609,792 | 154,996,772 | 254,803,968 | 1.87 |
  | 10¹⁴ | 977,272,832 | 4,816,315,136 | 4,473,307,936 | 12,230,590,464 | **2.54** |
  | 10¹⁵ | 4.29·10⁹ | 2.849·10¹⁰ | 3.047·10¹⁰ | 1.223·10¹⁰ | 1.069 |
  | 10¹⁶ | 1.72·10¹⁰ | 1.774·10¹¹ | 1.698·10¹¹ | 1.223·10¹⁰ | 0.957 |
  | 10¹⁸ | 2.75·10¹¹ | 6.909·10¹² | 6.824·10¹² | 5.87·10¹¹ | 0.988 |

  The product column is a staircase lower estimate (full base-213 digits only). The true product count lies between steps and is higher.
- **O'Bryant's k-AP bound improves on earlier ones "for all k ≠ 4"**. For k = 4 the main term is Behrend's 2√2, so EHPS's inherited 2.667 is the best asymptotic r_4 lower bound — [03 Q2](03_k3_lower_bounds_constructions.md); [C1 §4](C1_computation_experiments.md).

### Inferences
- At feasible N, "r_3 versus r_4" is invisible on the lower-bound side as well: the best known 4-AP-free sets exceed the best 3-AP-free sets by factors of 1–3 that oscillate with digit staircases [PROVEN-comp for the families tried].
- Erdős's question of whether r_3/r_4 → 0 receives no evidence from constructions.
- **Feasible-N 4-AP frontier** [HEURISTIC]. For N ≤ 10¹⁴, computer-found digit sets (C1/OEIS r_4 witnesses) dominate. Their exponent 0.722 loses to spheres at about 10¹⁵–10¹⁶. Larger exact r_4(M) (M > 142) would push this later.

### Gaps
- The exact 48-element 4-AP-free witness was not re-derived here, so the product counts are staircase lower estimates only.
- Rankin/O'Bryant multi-level constructions for k = 4 were not implemented.
- Larger computed r_4 witnesses were not searched (scope 05/C1).
- r_4 lower bounds from other small-N methods were not compared.

---

## Gaps, holes and blindspots
- **G1 (block optimum unknown).** The true 2D capacity is only known to lie in [7/24, 2/5], and the d-dimensional capacities are unknown. A rigorous cell-based continuum LP was not implemented.
- **G2 (MILP caveats).** D_2(4) and D_2(6) optima are under a potential-range cap of 300 (big-M). D_2(7), D_2(8) and D_2(9) are open (dual bounds 29, 44, 46). The rank-MILP for m = 5 did not close in 500 s, but exhaustive search settled m = 5. D_3(4) and D_3(5) are unfinished (machine memory pressure from parallel agents killed several runs).
- **G3 (code trust).** All [PROVEN-comp] claims rest on unaudited code. Mitigations: brute force at small N; explicit-set 3-AP checks; an independent second verifier for NMP-reducibility (Python peel and C exhaustive search); exact reproduction of GGK's and C1's independent numbers.
- **G4 (certification scope).** The m-range is capped, only two window placements were used, and the result holds only up to 10¹⁸. First-win values are upper bounds for the true family optimum.
- **G5 (novelty unverified).**
  - The reflection bound μ ≤ 1/2, the D_d(m) discretisation walls (2/5 in 2D) and the rigorous generic transfer all look new to me. They could be folklore or appear in 2024–2026 work I did not read: Hunter's forthcoming papers, Elsholtz group theses, or AlphaEvolve-style work.
  - The F_7, Z_8 and Z_9 bounds (4.3589ⁿ, 5.1962ⁿ, 5.3852ⁿ) improve the "best previous" bounds stated in EPS and EHPS (2024) and in Elsholtz–Pach (2019), but I did not survey 2024–2026 literature for these moduli.
  - The "even-m half-integer centre" parity trick may well be known implicitly. Elsholtz–Pach's Z_m^n spheres use the centre (m−1)/4, sometimes half-integral, but analyse only through Chebyshev.
- **G6 (EHPS finite-N).** The estimate is a CLT heuristic; no exact CRT implementation was made, and the LP for m = 72 failed.
- **G7 (GGK residue).** GGK's NZ values at 10⁹, 10¹⁰ and 10¹¹ (5.97·10⁵, 2.89·10⁶, 1.66·10⁷) match none of my variants: the invalid statement version, the valid proof version, the B2 repair or NN. Their Table 6 at 10⁵, 10¹⁰ and 10¹¹ is also unexplained.
- **G8 (literature).** I did not check whether any 2025–2026 paper already flags the GGK Thm 4.18 error, or whether there is a GGK v2. Only arXiv v1 (3 Jan 2025) was read.
- **G9 (θ-rigidity)** is proved only for blocks with interior.
- **G10 (probabilistic model)** for β₃: none found, and no targeted search was made.
- **G11 (AI search).** One web search found no AlphaEvolve or LLM-search result on EHPS blocks. The 2025 "mathematical exploration at scale" work was not checked [UNVERIFIED].
- **G12 (Firecrawl).** Credits were exhausted; sources were read through the alphaXiv full-text tool (arXiv PDFs).

## Contradictions / disputed points
- **GGK Theorem 4.18 statement versus proof.** The statement puts C (all digits non-zero) on level s+1, and that version is **false**. The minimal counterexample is 4, 5, 6 in base 5. The explicit 3-AP (−4915, −4914, −4913) lies in the set tabulated at n = 10⁴. The proof uses C on level s, and that version is valid.
  - GGK's Table 7 and Appendix VII ("SP") numbers match the false version at 11 of 16 n, so their crossover tables (B3 vs SP, 10⁹–10⁶⁵) partly rest on sets that are not 3-AP-free.
  - The conclusion "sphere-type sets beat base-3 from about 10⁹" nevertheless survives with the valid version (573,888 > 524,288 at 10⁹), and is in fact far too pessimistic (Q3).
- **Further GGK internal inconsistencies:**
  - Table 7 SPHERE at 10¹⁵ is 1.15·10¹⁰, but Table 5 and my value give 1.55·10¹⁰;
  - Table 6 exponents at 10⁹ and 10¹⁰ are misprinted (5.73·10⁶ should be 10⁵; 2.74·10⁷ should be 10⁶);
  - Appendix VII calls SP "SPHERE-NN", but its numbers are SPHERE-NZ;
  - Def. 4.8 uses k+1 digits, Def. 4.10 uses k digits, the text's rule is k = ⌊log_{4d+1} n⌋ − 1, and Table 5 has, for example, k = 11 at 10¹⁰ with d = 2.
- **C1 versus GGK versus 03 (C-09) is resolved as a matter of conventions, not an error** (Q3). C1's "for N ≤ 10⁷ the best Behrend shell uses m = 2" and its "opposite crossover" (Behrend inferior below 1.7·10¹⁴) hold for the corner family only. The centred family already wins at 10⁷ (35,840 vs 32,768).
- **I-07 novelty** (12; 90 U-09). The wall is Hunter's §5.1 barrier (January 2024). 12 and V_blockbusting treated it as a new inference.
- **V_blockbusting M28 and M46** called the wall unconditional "certainty inflation". With the premises now proved for the fixed-block class, the statement "the F_p^n polynomial method caps EHPS-type torus-slice constructions" is [PROVEN] for that class. It is still false as a statement about "the best integer construction method" in general.
- **Two different "7/24 sets".** EPS's T (Def. 3.4: T₁ ∪ T₂, areas 71/288 + 13/288) and EHPS's T (Def. 4.1: T₁ ∪ T₂ ∪ T₃, areas 7/36 + 15/288 + 13/288, with ε-margins) are different sets of equal area. Hunter v1 recalls EPS's version. Agents may conflate them.
- **The EG constant** is variously "0.841…" (EPS, EHPS, citing Blasiak et al.), "≈ 0.85" (EHPS's prose) and "0.8414 from memory" (12). My computation gives 0.8414344 (consistent). The "c ≤ 0.85 → C ≥ 1.140" variant in 12 uses the rounder number.
- **"θ = 2" as a premise versus a theorem.** 12 and 91 list it as an unchecked premise. It is a consequence (θ ≥ 2 is forced, and θ = 2 is optimal).

## Weird, opposite and distorted angles in this scope
- **The base-3 set is a Behrend sphere.** With two digit values {0,1} centred at ½, every vector has the same norm. Szekeres' "rival" is the m = 2 member of Behrend's own family, and the 78-year "Behrend loses at feasible N" lore is a fact about an *off-centre* sphere.
- **An asymptotic champion that wins at N ≈ 5·10⁴.** Behrend-type sets, often described as useless below 10¹⁴, beat base-3 from N = 52,406 once the sphere is centred and the digit count is even. The first winning set (m = 4, base 7, exactly 3 "extreme" digits among 6) is simultaneously a Behrend sphere and a Salem–Spencer type class.
- **Published crossover data built on a non-3-AP-free set.** A survey whose theme is "empirical sizes of 3-free sets" tabulates sets containing 3-APs for most n. The error sits in a one-word level swap between theorem and proof. This is the kind of "distorted" artefact that multi-agent pipelines must re-verify, not quote.
- **Three names for one idea.** Salem–Spencer's peeling, EPS's non-mid-point reducibility, and "the max of a convex potential is never a midpoint" (EHPS-type blocks) are the same notion. Behrend's sphere is the special case where the potential is a norm.
- **1D is exactly Behrend.** The reflection bound makes μ ≤ 1/2 tight in dimension 1. EHPS's gain needs at least two dimensions, and the 2D ceiling 2/5 comes from the five-element group Z_5².
- **The construction that beats Behrend only after 10^5416.** EHPS's asymptotic improvement, implemented literally, would first overtake Behrend's own torus construction at about 10^5416 (heuristic). Its potential is about 10⁴ times wider than needed — "proof-optimal" is not "construction-optimal".
- **Opposite sides, same architecture.** Green–Sawhney's obstruction to density increment (upper-bound side) and EHPS's construction (lower-bound side) are both CRT products of one-dimensional or two-dimensional periodic blocks over many primes.
- **The 4-AP tie.** The parity trick that doubles 3-AP spheres is worth exactly what the two-level trick gives 4-AP spheres. At 10¹⁰ the best 4-AP-free and 3-AP-free spheres differ by 0.06% (4,490,112 vs 4,492,800).
- **Upper bounds from small groups.** The rigorous ceiling on a continuum object (2D block area ≤ 2/5) comes from a 25-element group, through an exhaustive search over 1.96 million subsets.

## Leads not followed (and why)
- **A rigorous continuum block search.** Use cells (squares split along anti-diagonals). Set f = α_C + β_C·x + xᵀQx with a global Q ⪰ 2I, so that for y = (x+z)/2 + η the residual is linear plus (x−z)ᵀ(Q/2 − I)(x−z) ≥ 0. Then enforce "linear part + q_min(A, C) ≥ 0" at polytope vertices, or by LP duality, for each cell triple and shift η ∈ {0, ±½}². This is a sufficient test for genuine continuum blocks, which EHPS's own (T, f) passes (λ_min(Q) ≈ 3 ≥ 2). *Not done:* about 10⁵–10⁶ LP rows at useful resolution, plus a shape search, exceeded the time and memory available.
- **Closing D_2(7), D_2(8), D_2(9) and D_3(5).** Use a symmetry-reduced SAT/CP formulation over the affine group (|AGL(2,7)| = 98,784). A D_3(5) ≥ 36 would beat the F_5 record 35^{1/3}; D_2(p) for p = 11 and 13 would give F_p records. *Not done:* runs were killed by memory pressure from parallel agents.
- **Cross-checking the F_7, Z_8 and Z_9 bounds with the literature or with experts** (the Elsholtz group's 2024–2026 papers). *Not done:* time.
- **An exact CRT implementation of an EHPS-type set at concrete N** with an LP-minimal potential (a real "EHPS at 10³⁰⁰" experiment). *Not done:* time.
- **Earlier first wins.** Elkin-style annulus pruning, best-translate windows, even-m two-level repairs, and hybrids whose top digits are optimal small sets (thirds method, OEIS witnesses). *Not done:* time. Each could only lower 52,406 and 2.27·10⁸.
- **The Roth/3-AP analogue of GS §9** (an explicit density-increment limitation for Kelley–Meka-type arguments). Out of scope (02), so not searched.
- **A GGK erratum or v2 check, and notifying the authors.** Not done: no external communication was authorised, and only v1 was read.
- **Extending exact r_4 witnesses beyond M = 142** for better 4-AP product exponents. Scope 05/C1.
- **The torus-metric relaxation** (‖x−z‖²_𝕋 gaps) in the block LPs, to see whether it admits larger blocks. Not done: time.
