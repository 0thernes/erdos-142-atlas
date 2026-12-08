# Structural Boundaries, Tri-Certified Automaton Flows, Opposite Saturation Laws, and Polytope Blindness Around Erdős Problem #142

**Author:** Alexander Stephen Donahue  
**Affiliation:** Independent Researcher, Spokane, WA, USA (`0thernes` research handle)  
**ORCID:** [`0009-0006-8168-9648`](https://orcid.org/0009-0006-8168-9648) · **Contact:** `0_0@0thernes.art` · **Web:** `https://0thernes.art`  
**Repositories:** [`0thernes/erdos-142-frontier-dossier`](https://github.com/0thernes/erdos-142-frontier-dossier) (sovereign `v2.1.0`) · [`0thernes/erdos-142-atlas`](https://github.com/0thernes/erdos-142-atlas) (multi-AI collaborative atlas, `v0.19.6` Edition 7.6)  
**Date:** December 3, 2026 · **Version:** `2.0.0` (Academic & Build Standard Edition: Waves 1–11 Unified Seal + Companion Atlas `v0.18.0` Sync + 132-Theorem Zero-Mathlib Lean + 110-Proof Verified-LRAT SAT + Tri-Verified Binary D-Flow Certs Through `D=84` + 14 Zero-Float `SA_R2` Certs Through `N=40` + AMS-LaTeX Monograph) · **Compliance:** Build Standard v1.2.0 & Defensible Independent AI Research Playbook v1.3 (10-Pass Reviewed)

**Academic & Build Standard Seal (`v2.1.0`, December 3, 2026).** Expands the sovereign zero-Mathlib Lean 4.35.0 kernel corpus from `123` to **`132` audited theorems across `24` modules** (`51/132` completely free of `Classical.choice`, `0` forbidden axioms, `lake build --wfail` exit `0`, `leanchecker Neon4Erdos142` exit `0`, `NegativeTamperTest.lean` exit `1`), adding self-contained **`K6RothEscape.lean`** (`9` theorems: unconditional complete exact $\beta_6(1\text{--}6)$ ladder `5/6, 4/5, 4/5, 4/5, 11/15, 5/7`, all-period globally 6-AP-free cyclic ceiling $\max_{P\ge 6}|A|/P = 5/7$, exact higher-$k$ Roth-escape margin `11/15 - 5/7 = 2/105`, and kernel-checked `k=6, D=7` period-50 step-8 escape `34/50 = 17/25 > 2/3`) alongside the six Wave 10–11 algebraic, geometric, and game-theoretic modules (**`HeisenbergH5.lean`**, **`Order64Abelian.lean`**, **`Exponent4GroupBound.lean`**, **`Z4RankObstruction.lean`**, **`Extraspecial3APEscape.lean`**, **`ErdosSelfridgeKAP.lean`**). Ships all four tri-verified compressed binary D-flow certificates right inside the dossier (`cutoff52_k3_14_65.ap3`, `cutoff65_k3_14_69.ap3w`, `cutoff69_k3_1_5.ap3w`, `cutoff27_k4_2_5.ap4`) with `#![forbid(unsafe_code)]` Rust (`verify_dflow_cert.rs`, live in CI) and Zig 0.17 `ReleaseSafe` (`verify_dflow_cert.zig`) verifiers, all **`14/14` zero-float `SA_R2` dual certificates** (`N=16..19` & `N=26..40` down to `94,340,413/200,000,000 = 0.471702065`, complementing `SA2ExactLimit.lean`'s asymptotic `6/13` Følner limit), bit-for-bit opposite-traversal Zig `ReleaseSafe` verification of the **fourth top-tail log-concavity failure at $N=104$** (ratio `0.937430`), compiled Eshkol Elsholtz–Roth 2026 AD, native C11 Moonlab `k=3..6` QGTL, the pre-registered 480-trial Intel `RDSEED` + Moonlab vs. PRNG null study (`NULL_HELD_NO_ENTROPY_ADVANTAGE`), **Figure 6** (`neon4_wave10_frontier_chain.png`), and a Tectonic-verified `v2.1.0` AMS-LaTeX source (`NEON4_ERDOS142_WHITE_PAPER.tex`).

> **Honest Status & Epistemic Boundary Notice.** **Erdős Problem #142** (\$10,000 open problem: prove an explicit asymptotic formula for $r_k(N)$, the maximum size of a $k$-term arithmetic-progression-free subset of $\{1, \dots, N\}$) **remains OPEN**. This document makes **no claim** of solving Erdős Problem #142 or retiring any grand conjecture. It has **not undergone external peer review**. All machine-checked Lean 4.35.0 theorems (**`132/132`** across `24` zero-Mathlib modules, `51/132` zero-`Classical.choice`, `lake build --wfail` + `leanchecker`-verified, with Waves 1–8 `67/67` and Waves 10–11 chained frontier modules additionally cross-checked across 5 independent Lean kernels), Verified-LRAT SAT certificates (**`110/110`** across 6 families + `6/6` `SB38` negative-control tamper rejections), tri-verified zero-float C++20/Rust/Zig computations, exact integer/rational probes, float64 numerical approximations (explicitly tagged `numerical_approximation`), and external paper-only claims are strictly separated below. Transparent AI-assistance disclosure and CRediT attribution appear in Sections 11 and 17.

---

## Abstract

Erdős Problem #142 asks for an asymptotic formula for $r_k(N)$, the maximum cardinality of a subset of $\{1,\dots,N\}$ containing no $k$-term arithmetic progression ($k$-AP). For $k = 3$, the 2026 asymptotic defect window $G_3(N) = \log(N/r_3(N))$ sits within $\frac{1}{6} \le \liminf \frac{\log G_3(N)}{\log\log N} \le \limsup \frac{\log G_3(N)}{\log\log N} \le \frac{1}{2}$ (`derived`, conditional on Raghavan's unrefereed `arXiv:2603.27045v3`; refereed inputs alone give lower endpoint $1/12$ from Kelley–Meka 2023). On the lower-bound side, Behrend-type constructions have been sharpened from EHPS (`arXiv:2406.12290`, $2\sqrt{\log(24/7)} \approx 2.220039$) and Strjker (`doi:10.5281/zenodo.24664164`, $2.219927$, `reported`) to 555tery's locally Lean-replayed $2\sqrt{\log(250/73)} \approx 2.219010$ (`proof-checked`) and Elsholtz–Roth's unrefereed preprint (`arXiv:2611.40206v1`, 30 Nov 2026, Theorem 1.2: $C < 2.60685$ base-2 / $C\sqrt{\log 2} < 2.17035$ natural-log, `reported`). Rather than attempting an unverified frontal assault on the asymptotic exponent, this paper maps the surrounding formal, dual, computational, game-theoretic, optimization, SAT-certification, and deformed-variant boundaries of Erdős #142 across eleven waves of kernel-verified and dual-certified research (Seat **Neon 4 / Gemini**, audited within a multi-AI collaborative atlas).

Our principal verified contributions are:

1. **Exact Bounded-Difference Automaton Plateau & Universal State Identity (`C16`, `C17`, `C20`):** Using two independent zero-`unsafe`, zero-float Rust 1.94.1 Bellman–Ford engines (opposite bit-order, backward vs. forward potential relaxation, plus `3/3` live negative tamper rejections), we certify $\beta_3(19) = 8/27$ on $V = 14{,}273{,}328$ states and $E = 19{,}925{,}242$ edges, with a non-Cantor period-27 witness (`0` affine equivalences to $C_3 \pmod{27}$, later reconciled by Astra 6.2's classification of all 81 branching-tree period-27 orbits) whose first forbidden progression occurs at step $27$, proving $\beta_3(D) = 8/27$ for all $19 \le D \le 26$. We further certify $\beta_3(14\text{--}18)=6/19$, $\beta_4(7\text{--}10)=6/11$, $\beta_5(6)=11/17$, and $\beta_6(1\text{--}4)=5/6, 4/5, 4/5, 4/5$, extend exact 3-AP-free entropy to $I_3(52) = 1{,}278{,}115{,}032$ (`0/52` log-concavity failures), cross-verify $V(3,D) = I_3(2D)$ across $D=1\text{--}19$, and correct an atlas overgeneralization ($I_k(2D)$) to the true universal identity $|V(k,D)| = I_k((k-1)D)$ for all $k \ge 3$.
2. **Opposite Erdős #142 Formalized for $k=3$ (Csajbók–Nagy 2024/2025) and Sandwiched for $k=4$ in Zero-Mathlib Lean 4.35.0 (`C01`, `C18`, `C22`):** For the minimum cardinality $s_k(N)$ of an inclusion-maximal $k$-AP-free subset of $[0,N)$, we independently formalize in zero-Mathlib Lean 4.35.0 (`5` independent Lean kernels / `6` runs, zero `sorry`, zero custom axioms) the interval bounds $\sqrt{2N/3} \le s_3(N) \le 2\sqrt{N}$ and $s_3(4^t) \le 2^t$ using shifted base-4 sets and an interval bridge. The related interval and cyclic saturation constructions appear in [Csajbók–Nagy, Construction 4.12 and Theorem 4.13](https://arxiv.org/html/2401.06283v3#S4.SS4). For $k=4$ we prove the universal quadratic lower bound $N \le |A|^2$ ($s_4(N) \ge \lceil\sqrt{N}\rceil$) together with shifted base-5 `{0,1,2}` Cantor sets yielding $s_4(5^t) \le 3^t = (5^t)^{\log_5 3}$. Exact Rust branch-and-bound extends $s_3(1\text{--}65)$ and $s_4(1\text{--}44)$ (both 100% monotone), hitting $s_3(4^t) = 2^t$ ($t=0\text{--}3$) and $s_4(5^t) = 3^t$ ($t=0\text{--}2$) identically with immediate $+1$ jumps at $4^t+1$ and $5^t+1$.
3. **Feasible moments and the first strict semidefinite gap on $H_3(N)$ (C19).** The symmetric profiles $(7,4,2)$ and $(4,2,1)$ certify respective lower bounds of $4N/7$ for the full first Sherali–Adams lift and $N/2$ for its positive-semidefinite strengthening. Lean checks the uniform feasibility statements without classical choice. Separate rational certificates prove equality of the two optimum values through $N=14$ and strict inequality for every $N\ge15$. [Exact onset and replay](https://github.com/0thernes/erdos-142-atlas/tree/main/lab/astra_psd_onset)
4. **Formal-Specification Audits & Refutation of `Erdos142Patched.lean` (`C02`–`C04`, `C23`):** We formally prove in zero-`Classical.choice` Lean 4.35.0 the 1-line vacuity exploit of unconstrained `∃ f, r ~ f` in `google-deepmind/formal-conjectures/142.lean`, the $k \in \{0,1\}$ divergence between `OAI.Erdos3.APFree` and `FormalConjectures.IsAPOfLengthFree` (zero axioms for $k \ge 2$), the stale `open` tag on `erdos_142.variants.lower`, and a formal refutation of `lean/Erdos142Patched.lean` line 101 proving `¬ PatchedRelOne (fun N => N) (fun N => 2 ^ Nat.log2 N)`.
5. **Exact Positional Games, Spin-Glass Anatomy, Exact Behrend Horizon & 6-Seat Forensic Deduplication (`C08`–`C14`, `C21`, `C24`):** We compute the first exact Avoider–Enforcer and Waiter–Client $k=3$ thresholds (discovering bizarre odd-parity non-monotonic drops at $N=5\to 6\to 7$ before stabilizing at $N=8 < W(3,2)=9$), verify Maker–Breaker $k=4$ Breaker-first $=17$ and extend $k=5$ Maker-first $>23$, locate the exact integer Behrend Horizon at $(d,m)=(11,14)$, $N = 27^{11} \approx 5.56 \times 10^{15}$, correct the Salem–Spencer $\limsup$ from $2^{1-\log_3 2}\approx 1.2915$ to the true full continuum $[1, 2^{\log_3 2} \approx 1.5486]$, and execute an 848-file, 6-seat corecursive deduplication (`434` claims, `44/44` passing tests, `idempotent=True`).
6. **External Multi-Layer Transcript Audit & Formal Resolution of 10 Unstudied Variants (`C25`–`C30`, Wave 4, `12/12` Zero `Classical.choice`):** Auditing a 3,643-line external deep-dive transcript proposing 25 "unstudied 1/1" variants (`#1`–`#25`) uncovers **12 concrete mathematical/computational errors** (base-2 vs. natural-log constant unit confusion, 7-order-of-magnitude crossover inflation, fabricated $r_3(100)=30$ vs OEIS exact `27`, spurious factor of $d$ in ripple damping, broken $L^p$-ball calculus, Klein-bottle `N=20` witness bug, and missed 1977 literature on `#20`). Twelve new zero-`Classical.choice` Lean 4.35.0 theorems (`TranscriptUnstudiedAudits.lean`, bringing our verified corpus to **40/40 theorems, 29/40 zero-`Classical.choice`**) paired with `314` exact Rust 1.94.1 records completely settle Holographic Membranes ($r_3^{\partial}(N) = 4\ \forall N \ge 5$), Simultaneous Midpoint Erosion ($T(N)=1, A_\infty=\{0,N-1\}$), Monotone-3-AP-Free Permutations ($r_k^{\mathrm{perm}}(N)=N$), and completely refute Option B / Carryless Binary XOR ($r_3^{\oplus}(N) \ge \lfloor N/2\rfloor = \Theta(N)$, hitting `17/31 = 0.5484` at `N=31`), while establishing exact sandwiches, $o(N)$ fiber bounds (exposing a `24/34 = 0.706` pre-asymptotic trap on $r_3^{\Omega}$), Cantor crystal survival on Klein-bottle $r_3^{\mathrm{KB}}(41) = 16$, exact van der Waerden breaking at $W(3,2)=9$ for 2-color disjoint shells, and Option D greedy oscillations through `N=5,000`.

7. **Waves 5–6 & Tsotchke 27-Repo Frontier (`C31`–`C40`, Sections 12–13):** Pure linear Round-2 Sherali–Adams ($\mathrm{SA}_{R2}$, zero PSD) breaks the $1/2$ barrier at exact onset $N = 17$ (density $< 0.487432$, tightening to $22{,}829{,}073/47{,}500{,}000 < 0.480613$ at $N=19$, later tightened in the atlas to $123{,}372{,}457/260{,}000{,}000 < 0.474510$); a 24-byte/slot open-addressed C++20 solver certifies the first strict upper drop beyond Astra's `D=51` plateau ($14/65 \le \beta_3(52) \le 11/48 < 3/13$, `16,132,384` verified inequalities); a 128-bit positive-prefix + Bellman–Ford cycle certifier closes **every exact value of $\beta_4(D)$ for $D = 1\text{--}21$** (+13 beyond Raff–Zeilberger 2009 `D=8`) and discovers **two hidden high-period $k=4$ Roth escapes** ($\beta_4(11) = 27/56$ at period `56`, `first_ap = 12`; $\beta_4(12) = \beta_4(13) = 33/70$ at period `140`, `first_ap = 14`; later extended in the atlas to exact $\beta_4(22) = 16/39$ and $\beta_4(23\text{--}26) = 11/27$); live compiled 1D & 2D `tsotchke/eshkol` v1.3.6-evolve exact AD, native C11 `libquantumsim.dll`, QGTL/MBL ED, and pure-C SpinNN RBM resolve the crystal-vs-glass variational and quantum spin-glass phase diagram of $H_{\mathrm{3AP}}$.
8. **Waves 7–8: 67-Theorem 5-Kernel Lean Corpus, 6-Family Verified-LRAT SAT Suite, Exact $k=5,6$ Cutoffs, & Gap-Free $N=1\text{--}96$ Log-Concavity (`C41`–`C46`, Section 14):** We add 27 new zero-Mathlib Lean 4.35.0 theorems (bringing our audited corpus to **`67/67` theorems, `40/67` zero-`Classical.choice`**, verified across all **5 independent Lean 4.35.0 kernels in 6 runs**: `lean`, `leanchecker`, `leanchecker-paranoid`, `con-leche` 3,820 decls, `con-ron` 3,820 decls, `nanoda_bin` 4,167 decls + live `NegativeTamperTest` rejection), formally closing **`T5.11`** (exact PSD onset at $N = 15$: $G(N) < 4N/7\ \forall N \ge 15$, $25/3 \le G(15) \le 433/51$), **`T5.10`** matching dual ($\mathrm{SA}_{R1}(7m) \le 4m$), **`INF1`** totalizer + progression-free SAT soundness (`totalizer_unsat_implies_no_subset`), and higher-cutoff / Szekeres (`r_3(122) >= 32`) witnesses; build a self-contained **6-family Verified-LRAT SAT proof suite** (`78/78` CaDiCaL 2.1.2 UNSAT proofs + exact SAT witnesses checked by zero-dependency pure-Python `lrat_checker.py`, plus `6/6` `SB38` negative-control tamper rejections); certify exact $\beta_5(7\text{--}24) = 16/25$, $5/9 \le \beta_5(25) \le 5/8$, **$\beta_6(5) = 11/15$** (discovering a hidden period-30 $k=6$ Roth escape `22/30`, `first_ap=6`), **$\beta_6(6) = 5/7$**, $2/3 \le \beta_6(7) \le 13/19$, $2/3 \le \beta_6(8) \le 17/25$; chart `G7` swap-graph, 5-smooth, base-10 reversal, and $\varepsilon$-near-AP blindspots; and push exact double-verified top-tail log-concavity to **gap-free $N = 1\text{--}96$** (crediting OEIS `A334187` for $n \le 70$, closing the $N=85$ gap, and confirming `N=75..96` all `PASS`).
9. **Wave 9: 99-Theorem Zero-Mathlib Lean Closure (`T5.17`/`E21`, `LratSoundness`, `RothEscape`) & 110-Proof Verified-LRAT SAT Expansion (`C47`–`C49`, Section 15):** We add 32 audited zero-Mathlib Lean 4.35.0 theorems across three new modules (`SaturationAsymptotics.lean`, `LratSoundness.lean`, `RothEscape.lean`), bringing `Neon4Erdos142` to **`99/99` audited theorems (`48/99` zero `Classical.choice`, `lake build --wfail` + `leanchecker` exit `0`, zero `sorry`, zero `native_decide`)**: formally defining `sat3 N` and `sat4 N` to close `T5.17` and `E21` (`s_3(N) <= 2 sqrt(N)`), proving sound DIMACS + RUP + explicit-deletion LRAT verification in standard Lean axioms (`[propext, Classical.choice, Quot.sound]`, `0` forbidden axioms) with 6 live CaDiCaL proof replays, 4 kernel-proved negative tamper rejections, and an end-to-end zero-TCB proof of $W(2;3) \le 9$, and proving `P5.7` zero-loss periodic rotation averaging, the $D=12$ period-177 Roth escape (`56/177` vs `6/19`, margin `2/3363`), unconditional cyclic maxima $\mathrm{cap}_3(\mathbb{Z}_{13})=4$, $\mathbb{Z}_{15}=4$, $\mathbb{Z}_{17}=5$, $\mathbb{Z}_{19}=6$, and higher-$k$ hidden Roth escapes ($k=4, D=11\text{--}13$; $k=6, D=5$). In parallel, the 6-family Verified-LRAT SAT proof suite expands from `78` to **`110/110` verified CaDiCaL UNSAT + SAT proofs** (`64` dual-encoder $r_3..r_6$ up to $r_3(47), r_4(32), r_5(36), r_6(34)$; `17` saturation; `14` cyclic `A304884`; `2` van der Waerden; `4` finite-field/Heisenberg; `9` bounded-difference $f_{k,D}(n)$) plus `6/6` `SB38` tamper controls (`test_sat_lrat.py` `10/10` PASS in `< 0.1s`).
10. **Waves 10–11 Unified Seal (`v2.1.0`): 132-Theorem Zero-Mathlib Lean Closure (`24` Modules), Unconditional `K6RothEscape`, Tri-Verified Binary D-Flow Certs Through `D=84`, 14 Zero-Float `SA_R2` Certs Through `N=40`, Bit-for-Bit Zig `N=104` Resurgence, & 480-Trial `RDSEED` Null Study (`C50`–`C64`, Section 16):** We expand `Neon4Erdos142` by 33 audited zero-Mathlib Lean 4.35.0 theorems across seven sovereign modules (`HeisenbergH5.lean`, `Order64Abelian.lean`, `Exponent4GroupBound.lean`, `Z4RankObstruction.lean`, `Extraspecial3APEscape.lean`, `ErdosSelfridgeKAP.lean`, and `K6RothEscape.lean`), reaching **`132/132` audited theorems (`51/132` zero-`Classical.choice`, `0` forbidden axioms, `lake build --wfail` + `leanchecker` exit `0`)**: closing $\alpha_4(H_5) = m_3(\mathrm{AG}(3,5)) = 42$ (`Q13`), proving universal exponent-4 abelian $2|S| \le |G| + |G[2]|$ ($\alpha_4(\mathbb{Z}_4^3) = 36$ in zero search) and the infinite-dimensional sharp $\mathbb{Z}_4^n$ dichotomy (equality iff $n \in \{1,2,3\}$, strict drop $\forall n \ge 4$, $\alpha_4(\mathbb{Z}_4^4) \le 135$), proving universal extraspecial 2-group half-density escape ($\alpha_3(E_d^{\pm}) \ge |G|/2$) and the order-16 non-abelian $k=3$/$k=4$ sign-flip, proving the general $k$-AP Erdős–Selfridge potential theorem strictly in `[propext, Quot.sound]`, and establishing the unconditional higher-$k$ Roth escape (`K6RothEscape.lean`: exact $\beta_6(1\text{--}6)$, all-period cyclic ceiling $5/7$, exact margin $2/105$ at $k=6, D=5$, plus $k=6, D=7$ period-50 step-8 escape `17/25`). In tandem, we archive and verify all four tri-verified compressed binary D-flow certificates (`D=52..84` and `k=4, D=27..34`, verified in `#![forbid(unsafe_code)]` Rust + Zig `ReleaseSafe` + C++20/BMI2 ASM), all 14 zero-float `SA_R2` dual certificates (`N=16..19` & `N=26..40` down to `94,340,413/200,000,000 = 0.471702065`, alongside the companion atlas's zero-gap `SA2ExactLimit.lean` limit `6/13` and all-round `SA_t` barrier), bit-for-bit opposite-traversal Zig `ReleaseSafe` confirmation of the **fourth top-tail failure at $N=104$** ($268^2 = 71{,}824 < 76{,}618$, ratio `0.937430`), compiled Eshkol Elsholtz–Roth 2026 AD, native C11 Moonlab `k=3..6` QGTL, and the pre-registered 480-trial Intel `RDSEED` + Moonlab Born vs. PRNG null study (`NULL_HELD_NO_ENTROPY_ADVANTAGE`).

---

## 1. The 2026 Frontier of Erdős Problem #142

**Logarithmic & Algebraic Conventions.** Throughout this manuscript, $\log x$ denotes the *natural logarithm* (base $e$); non-natural bases ($\log_2$, $\log_3$, $\log_5$, $\log_{43}$) are always explicitly subscripted. We write $[N] := \{1,\dots,N\}$ and $[0, N) := \{0,\dots,N-1\}$ (isomorphic under translation for all $k$-AP invariants), and $\mathbb{Z}_m := \mathbb{Z}/m\mathbb{Z}$. A nontrivial $k$-term arithmetic progression ($k$-AP) in $\mathbb{Z}$ or an additive abelian group is $(a, a+d, \dots, a+(k-1)d)$ with $d \neq 0$; in a multiplicative finite group $G$ it is $(g, gh, \dots, gh^{k-1})$ with $h \neq 1$. Let $r_k(N)$ denote the maximum cardinality of a $k$-AP-free subset of $[N]$, and define the **asymptotic defect**
$$G_k(N) := \log\bigl(N / r_k(N)\bigr).$$
Erdős Problem #142 asks for an explicit asymptotic formula for $r_k(N)$ for every $k \ge 3$ (prize \$10,000, status **OPEN**).

### 1.1 Principal Mathematical Symbols, Operators, Variables & Fundamental Constants

| Symbol | Formal Definition | Domain / Key Value |
|---|---|---|
| $r_k(N)$ | $\max\{\lvert A\rvert : A \subseteq [N],\; A \text{ is } k\text{-AP-free}\}$ | OEIS `A003002`–`A003005` ($r_3(211)=43$) |
| $G_k(N)$ | Asymptotic defect $\log(N / r_k(N))$ | $k=3$: window $[1/6, 1/2]$ (cond. Raghavan 2026) |
| $f_{k,D}(n),\; \beta_k(D)$ | Max $k$-AP-free set avoiding steps $d \in [D]$; $\lim_{n\to\infty} f_{k,D}(n)/n$ | $\beta_3(84)=1/5$, $\beta_4(34)=2/5$, $\beta_6(10)=17/26$ |
| $I_k(N),\; Z_N(z)$ | Count of $k$-AP-free subsets of $[N]$; $\sum_{m=0}^{r_3(N)} c_m(N) z^m$ | $\lvert V(k,D)\rvert = I_k((k-1)D)$; $I_3(52)=1{,}278{,}115{,}032$ |
| $\rho(N)$ | Top-tail log-concavity ratio $c_{r-1}(N)^2 / (c_{r-2}(N) c_r(N))$ | Failures at $N \in \{58,59,63,64,65,74,104\}$ |
| $s_k(N)$ | Minimum cardinality of an inclusion-maximal $k$-AP-free subset of $[0,N)$ | $\sqrt{2N/3} \le s_3(N) \le 2\sqrt{N}$; $s_4(5^t) \le 3^t$ |
| $\operatorname{cap}_k(\mathbb{Z}_m),\; \alpha_k(G)$ | Max $k$-AP-free subset size in $\mathbb{Z}_m$ or finite group $G$ | $\alpha_4(H_5) = m_3(\operatorname{AG}(3,5)) = 42$ |
| $H_k(N)$ | $k$-uniform hypergraph of all nontrivial $k$-APs on $[N]$ | Underlying hypergraph for LP/SDP & games |
| $\mathrm{SA}_t,\; \mathrm{SA}_t^+,\; L_t$ | Round-$t$ linear Sherali–Adams, PSD lift, degree-$2t$ Lasserre | $U_{\mathrm{full}}(N) = \mathrm{SA}_2(H_3(N))$; $\lim U_{\mathrm{full}}/N = 6/13$ |
| $W(r; k),\; M_{\mathrm{MF}}(k)$ | $r$-color van der Waerden number; Maker-first $k$-AP threshold | $W(2;3)=9$; $M_{\mathrm{MF}}(3,4,5)=(5,13,28)$ |
| $C_{\mathrm{Beh}}, C_{\mathrm{EHPS}}, C_{555}$ | $2\sqrt{2\log 2}\approx 2.354820$, $2\sqrt{\log(24/7)}\approx 2.220039$, $2\sqrt{\log(250/73)}\approx 2.219010$ | Elsholtz–Roth 2026: $< 2.17035$ (`paper-only`) |

| Regime | Best Verified / Reported Bound (Dec 2026) | Source & Epistemic Label | Key Caveat |
|---|---|---|---|
| $k = 3$ Upper | $r_3(N) \le N \exp\!\bigl(-c (\log N / \log\log N)^{1/6}\bigr)$ | Raghavan (2026), arXiv `2603.27045v3` (`paper-only`) | Supersedes Bloom–Sisask 2023 (`1/9`, unrefereed note) and Kelley–Meka 2023 (`1/12`, refereed). Kıral (2026) claims removal of the $\log\log N$ factor (`unverified`, AI-generated). |
| $k = 3$ Lower (Reported) | $r_3(N) \ge N \cdot 2^{-(C+o(1))\sqrt{\log_2 N}}$, $C < 2.60685$ (natural-log constant $C\sqrt{\log 2} < 2.17035$) | Elsholtz & Roth (30 Nov 2026), arXiv `2611.40206v1`, Thm 1.2 (`reported`, unrefereed) | Smallest reported constant (`LA-N1`); unrefereed preprint. Strjker (`doi:10.5281/zenodo.24664164`, `reported`) gives $2.219927$. |
| $k = 3$ Lower (Lean-Replayed) | $r_3(N) \ge N \exp\!\bigl(-C\sqrt{\log N}\bigr)$ eventually for all $C > 2\sqrt{\log(250/73)} \approx 2.219010$ | 555tery (2026), Lean-checked & locally replayed by Astra (`proof-checked`) | Sharpens the EHPS constant $2\sqrt{\log(24/7)} \approx 2.220039$ (Elsholtz, Hunter, Proske, and Sauermann, `arXiv:2406.12290`; `LA-N2`: Elkin 2011 and Green–Wolf 2010 improved Behrend by a lower-order factor only, retaining leading constant $2\sqrt{2\log 2} \approx 2.354820$). |
| $k = 3$ Defect Window | $\frac{1}{6} \le \liminf \frac{\log G_3(N)}{\log\log N} \le \limsup \frac{\log G_3(N)}{\log\log N} \le \frac{1}{2}$ | Derived from Raghavan + Behrend/EHPS (`derived`, `LA-N3`) | Conditional on Raghavan's unrefereed `arXiv:2603.27045v3` Thm 1.4 (refereed inputs alone give $1/12 \le \liminf$). Window does **not** prove the limit $\lim \frac{\log G_3(N)}{\log\log N}$ exists ("window", never "shape pinned down"). |
| $k = 4$ Upper | $r_4(N) \le N / (\log N)^c$ | Green–Tao (2017) (`verified`) | Far from $r_4(N) = o(N/\log N)$ needed for Erdős #3 at $k=4$ without further work. |
| $k \ge 5$ Upper | $r_k(N) \le N / \exp\!\bigl((\log\log N)^{c_k}\bigr)$ (LSS 2024); $N\exp(-c(\log\log N)^{1+\eta})$ (OpenAI Lean); $N\exp(-c_k(\log N)^{\varepsilon_k})$ (OpenAI paper) | Leng–Sah–Sawhney (2024) (`verified`); `openai/math` (2026) (`proof-checked` for $\log\log$ bound; `paper-only` for $(\log N)^{\varepsilon_k}$) | OpenAI's Lean artifact proves the weaker $\exp(-c(\log\log N)^{1+\eta})$ bound sufficient for Erdős #3, **not** the paper's $(\log N)^{\varepsilon_k}$ headline or #142. |
| Small-$N$ Exact | $r_3(211)=43$, $r_3(212) \in \{43,44\}$; $r_4(142)=58$; $r_5(115)=67$; $r_6(147)=95$ | OEIS `A003002`–`A003005` (`CC BY-SA 4.0`, `verified`, `E28`) | Pre-asymptotic regime: at $N=211$, $r_3/N = 0.2038$ while Behrend gives $\sim 0.006$; never fit asymptotics to $N \le 211$. |

---

## 2. Bounded-Difference Renormalization Flow $\beta_k(D)$ and the Universal State Identity

To probe Erdős #142 through its bounded-difference relaxation ($D$-flow), let $\beta_k(D)$ be the maximum asymptotic density of a subset $A \subseteq \mathbb{N}$ containing no $k$-AP of common difference $d \in \{1, \dots, D\}$. On the sliding-window de Bruijn automaton of window width $W = (k-1)D$, a state is a binary word of length $W$ avoiding $k$-APs with step $d \le D$; because any $k$-AP inside $[0, (k-1)D)$ necessarily has step $d \le \lfloor ((k-1)D - 1)/(k-1) \rfloor = D - 1 < D$, **every** $k$-AP-free subset of $[0, (k-1)D)$ is an admissible state.

> **Theorem 2.1 (Universal Automaton-Entropy State Identity — `C20`, `N12`).** For every integer $k \ge 3$ and $D \ge 1$, the exact number of valid sliding-window automaton states governing $\beta_k(D)$ equals the exact $k$-AP-free independent-set count on $(k-1)D$ vertices:
> $$|V(k, D)| = I_k\bigl((k-1)D\bigr).$$

*Forensic Audit Correction:* `scripts/build_white_paper.py` (line 66) and its generated atlas artifacts erroneously wrote $|V(k, D)| = I_k(2D)$ for general $k$. That holds **only** for $k=3$; for $k=4, D=1$, $|V(4,1)| = I_4(3) = 8 \neq 4 = I_4(2)$, and for $k=6, D=1$, $|V(6,1)| = I_6(5) = 32 \neq 4 = I_6(2)$.

### 2.1 Dual-Certified Exact $\beta_k(D)$ Frontier (`C16`, `C17`)

Our primary Rust engine `rust/beta_exact.rs` (zero `unsafe`, zero floating-point in certification) solves the maximum mean cycle problem via Howard policy iteration + exact `i64` backward Bellman–Ford potential verification on the state space $V(k,D)$. To eliminate single-implementation bias, a second, structurally independent Rust verifier `rust/verify_beta_independent.rs` uses **opposite bit-ordering**, **HashMap BFS state discovery**, and **forward Bellman–Ford** relaxation, plus a live `--expect-fail` negative tamper suite that injects false upper bounds (e.g. $p/q - \epsilon$), corrupted potentials, and broken witnesses (`3/3` tamper tests rejected with non-zero exit code).

| $(k, D)$ | Exact $\beta_k(D)$ | States $V(k,D)$ | Edges $E$ | Period & First AP Step | Prefix Excess | Independent Verification |
|---|---:|---:|---:|---|---:|---|
| $(3, 14\text{--}18)$ | **$6/19$** (`0.315789`) | $7{,}207{,}773$ ($D=18$) | $10{,}155{,}541$ | $P=19$, step $19$ | $68$ | Matches `lab/out/beta3_D14..16.json` (`3/3`) + Rust forward BF |
| $(3, 19\text{--}26)$ | **$8/27$** (`0.296296`) | **$14{,}273{,}328$** ($D=19$) | **$19{,}925{,}242$** | $P=27$, **step $27$** | $104$ | Dual-certified (`12.86s` backward / `20.81s` forward) + C++ replay |
| $(4, 7\text{--}10)$ | **$6/11$** (`0.545455`) | $2{,}021{,}678$ ($D=8$) | $3{,}057{,}636$ | $P=11$, **step $11$** | $28$ | Dual-certified backward & forward Rust BF |
| $(5, 6)$ | **$11/17$** (`0.647059`) | $7{,}316{,}300$ | $13{,}606{,}518$ | $P=34$, step $7$ | $63$ | Dual-certified backward & forward Rust BF |
| $(6, 1)$ | **$5/6$** (`0.833333`) | $32$ | $58$ | $P=6$, step $6$ | $1$ | Dual-certified (`V(6,1)=I_6(5)=32`) |
| $(6, 2\text{--}4)$ | **$4/5$** (`0.800000`) | $823{,}579$ ($D=4$) | $1{,}464{,}388$ | $P=5$, **step $5$** | $6$ | Dual-certified backward & forward Rust BF |

**The $D=19\text{--}26$ Cutoff Plateau & Non-Cantor Optimum (`N03`):** Because our optimal period-27 witness `000001011010001000010000011` ($S = \{5,7,8,10,14,19,25,26\} \pmod{27}$) has density $8/27$ and avoids **every** 3-AP of common difference $d \in \{1,\dots,26\}$ (`first_prog_step = 27`), monotonicity $\beta_3(26) \le \beta_3(19) = 8/27$ immediately locks $\beta_3(D) = 8/27$ across the entire 8-step plateau $D \in [19, 26]$ — bypassing direct state enumeration at $D=26$, which by Theorem 2.1 requires $V(3,26) = I_3(52) = 1{,}278{,}115{,}032$ states. Remarkably, $S$ has **zero** affine equivalences $a C_3 + b \pmod{27}$ to the canonical ternary Cantor set $C_3 = \{0,1,3,4,9,10,12,13\}$; Astra 6.2 subsequently proved that all 81 maximizing period-27 orbits form 3-level ternary branching trees ($3^{1+2+4}/27 = 81$) and bounded the drop at $D=27$ to $2/7 \le \beta_3(27) \le 384/1321 < 8/27$.

**Doubled Slow-Variation & Entropy (`C17`, `C20`):** Extending $D$ to $26$ doubles the exact slow-variation ratio sequence $\beta_3(2D)/\beta_3(D)$ ($D=1\text{--}13$) to `1, 2/3, 8/9, 1, 9/11, 42/59, 27/38, 27/38, 15/19, 22/27, 8/9, 59/63, 76/81` (rising monotonically from $0.7105$ at $D=8$ to $0.9383$ at $D=13$). Curve fits on $D=2\text{--}26$ (`numerical_approximation`) raise $R^2$ from `0.86–0.87` to `0.926–0.935` and demote pure power-law decay ($\alpha=1$, `0.9256`) to last, yet exponents $\alpha \in \{0, 1/6, 1/3, 1/2\}$ remain indistinguishable (`0.9289–0.9346`). Meanwhile, `rust/entropy_sat.rs` computes the exact 3-AP-free partition function $Z_N(z) = \sum_j c_{N,j} z^j$ and total independent-set count $I_3(N)$ through $N=52$: $I_3(52) = 1{,}278{,}115{,}032$ (`32/32` exact match vs `lab/out/entropy.json`), with **0/52 log-concavity failures**, peak $\log_2 I_3(N)/r_3(N) = 1.835180$ at $N=50$ (`7,726` extremizers), and exact $19/19$ numerical confirmation of $V(3,D) = I_3(2D)$ up to $V(3,19) = I_3(38) = 14{,}273{,}328$.

![Wave 2 Beta Plateau, Entropy, and Saturation](../lab/figures/neon4_wave2_beta19_entropy_sat.png)
*Figure 1 (`neon4_wave2_beta19_entropy_sat.png`): (A) Dual-certified $\beta_k(D)$ plateau to $\beta_3(26)=8/27$ and $k=4,5,6$; (B) Exact entropy ratio $\log_2 I_3(N)/r_3(N)$ through $N=52$; (C) Exact monotone $s_3(1\text{--}65)$ inside the Lean-proved $\Theta(\sqrt{N})$ sandwich; (D) Wave 2 local-only `SA_2` vs `SoS_2` comparison (refined in Figure 2B to full outside-multiplier `SA_2^full >= 4N/7`).*

---

## 3. Opposite Erdős #142: Exact $\Theta(\sqrt{N})$ Law for $k=3$ and $[N^{1/2}, N^{\log_5 3}]$ Sandwich for $k=4$

Invert the Erdős #142 question: instead of the **maximum** size $r_k(N)$ of a $k$-AP-free subset of $[0, N)$, define the **saturation number** $s_k(N)$ as the **minimum** cardinality of an *inclusion-maximal* $k$-AP-free subset $A \subseteq [0, N)$ (i.e., $A$ is $k$-AP-free and adding any $x \in [0, N) \setminus A$ creates a $k$-AP). While $r_k(N)$ resists asymptotic determination after 90 years, Opposite Erdős #142 yields exact algebraic laws machine-checked in **zero-Mathlib Lean 4.35.0** (`leanchecker` exit `0`, zero `sorry`, zero custom axioms).

### 3.1 Exact $\Theta(\sqrt{N})$ Resolution for $k = 3$ (`C01`, `C18`)

> **Theorem 3.1 (`Neon4Erdos142.Base4Saturation.opposite_erdos_142_theta_sqrt_all_N` & `opposite_erdos_142_pow4_exact`).**
> 1. **Universal Quadratic Lower Bound (`Saturation.lean`):** For every $N \in \mathbb{N}$ and every inclusion-maximal 3-AP-free $A \subseteq [0, N)$,
>    $$2N \le 2|A| + 3|A|(|A| - 1), \qquad \text{hence } s_3(N) \ge \sqrt{\tfrac{2}{3} N}.$$
>    *(Proof: every non-member $x \notin A$ completes a 3-AP with some unordered pair $\{a, b\} \subseteq A$ as $2a-b$, $2b-a$, or $(a+b)/2$, giving at most $3\binom{|A|}{2}$ blocked non-members.)*
> 2. **Exact Shifted Base-4 Cantor Upper Bound at Powers of Four (`Base4Saturation.lean`):** Define $C_t \subseteq [0, 4^t)$ as integers with base-4 digits in $\{0, 1\}$, and shift centrally by $\Delta_t = (4^t - 1)/3$ to form $Q_t = C_t + \Delta_t \subseteq [0, 4^t)$. For every $t \in \mathbb{N}$, $Q_t$ is **inclusion-maximal 3-AP-free** in $[0, 4^t)$ of exact cardinality $2^t$. Hence $s_3(4^t) \le 2^t = \sqrt{4^t}$.
> 3. **All-$N$ Bridge Construction (`Base4Saturation.lean`):** For every $N \ge 1$, letting $4^t \le N < 4^{t+1}$, the carry-free bridge $P_t(N) \subseteq [0, N)$ built from $Q_t$ and a shifted copy is inclusion-maximal 3-AP-free of size $\le 2^{t+1} \le 2\sqrt{N}$. Consequently, for **all** $N \ge 1$,
>    $$\sqrt{\tfrac{2}{3} N} \le s_3(N) \le 2\sqrt{N}, \qquad \text{i.e. } s_3(N) = \Theta(\sqrt{N}).$$

### 3.2 Exact $k = 4$ Saturation Sandwich (`C22`, Wave 3)

Extending the theory to $k = 4$, Astra 6.2 (`AS20`) computed $s_4(1\text{--}20)$ and left its asymptotic growth open. In Wave 3, we prove both universal lower and infinite power-of-5 upper bounds in zero-Mathlib Lean 4.35.0 (`Base5Saturation4.lean`):

> **Theorem 3.2 (`Neon4Erdos142.Base5Saturation4.saturation4_quadratic_lower_bound` & `opposite_erdos_142_k4_pow5_sandwich`).**
> 1. **Sharp 2-Blocker-Per-Pair Lower Bound:** For every $N \in \mathbb{N}$ and every inclusion-maximal 4-AP-free $A \subseteq [0, N)$, **every** ordered pair $(u, w) \in A^2$ with $u < w$ determines at most **2** distinct external elements $x \notin A$ that complete a 4-AP $\{a, a+d, a+2d, a+3d\}$ with $u, w$ acting as outer/anchor elements (`pairBlockers4`: endpoints $(a, a+3d)$ yield at most two interior slots $a+d, a+2d$, and adjacent/inner anchors absorb into the same $2\binom{|A|}{2}$ budget via canonical extreme-element assignment). Therefore
>    $$N \le |A| + 2\binom{|A|}{2} = |A|^2 \implies s_4(N) \ge \lceil\sqrt{N}\rceil \quad \forall N \in \mathbb{N}.$$
> 2. **Infinite Shifted Base-5 `{0,1,2}` Cantor Family:** Let $C_t^{(4)} \subseteq [0, 5^t)$ be integers with base-5 digits in $\{0, 1, 2\}$, shifted centrally by $(5^t - 1)/4$ so every digit lives in $\{1, 2, 3\} \pmod{5}$ on digit-wise arithmetic (`base5Sat4 t`). For every $t \in \mathbb{N}$, `base5Sat4 t` is **inclusion-maximal 4-AP-free** in $[0, 5^t)$ of exact cardinality **$3^t = (5^t)^{\log_5 3}$** ($\log_5 3 \approx 0.682606$). Thus for all $t \in \mathbb{N}$,
>    $$5^{t/2} \le s_4(5^t) \le 3^t = (5^t)^{\log_5 3}.$$

### 3.3 Exact Branch-and-Bound Values: $s_3(1\text{--}65)$ and $s_4(1\text{--}44)$

Exact zero-`unsafe` Rust branch-and-bound (`rust/entropy_sat.rs` and `rust/wave3_sat4_games.rs`) confirms **100% monotonicity** across both ranges and reveals a striking crystallization law: **both $s_3(N)$ and $s_4(N)$ hit their shifted base-$(k+1)$ Cantor constructions identically at every computed prime-power milestone, followed immediately by a $+1$ jump at $N = (k+1)^t + 1$:**

- **$s_3(1\text{--}65)$ (`saturation_s3_1_65.jsonl`):** `s_3(1)=1` $\to$ `s_3(2)=2`; **`s_3(4)=2`** $\to$ `s_3(5)=3`; **`s_3(16)=4`** (`[5,6,9,10]`, $Q_2$, also Lean-proved `exact_s3_16_eq_4`) $\to$ `s_3(17)=5`; **`s_3(64)=8`** (`Q_3`) $\to$ `s_3(65)=9`.
- **$s_4(1\text{--}44)$ (`saturation_s4_1_44.jsonl`, `20/20` exact match with Astra `AS20`):**
  `[1, 2, 3, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 9, 9, 9, 10, 10, 11, 11, 11, 11, 11, 11, 12, 12, 12, 12, 12, 12, 13, 13, 13, 13, 13]`.
  Notice **`s_4(1)=1`** $\to$ `s_4(2)=2`; **`s_4(5)=3`** (`[1,2,3]`) $\to$ `s_4(6)=4`; **`s_4(25)=9`** (`[7,8,9,12,13,14,17,18,19]` = exact `base5Sat4 2`) $\to$ `s_4(26)=10`, reaching `s_4(44) = 13`.

**Open Gaps Preserved:** (i) Closing the $k=3$ constant gap $\sqrt{2/3} \approx 0.8165 \le \liminf s_3(N)/\sqrt{N} \le \limsup s_3(N)/\sqrt{N} \le 1$ (or testing whether $s_3(N)/\sqrt{N} \to 1$); (ii) closing the $k=4$ exponent gap $[1/2, \log_5 3 \approx 0.6826]$ and testing whether $s_4(125) = 27$ or drops below $3^3$; (iii) proving or refuting global monotonicity $s_k(N+1) \ge s_k(N)$ for all $N$.

---

## 4. Feasible moments and the first strict semidefinite gap on $H_3(N)$ (C19)

Why can standard convex relaxations not prove Roth's theorem $r_3(N) = o(N)$? Consider the 3-AP hypergraph $H_3(N)$ on $[0, N)$ with 3-uniform edges $e = \{a, b, c\}$ ($a < b < c$, $a+c=2b$). Its standard LP relaxation $\mathrm{LP}_1(H_3(N))$ has a feasible point $x_i=2/3$ of value $2N/3$.

**Self-Audit & Repair (Crediting Astra 6.2 `NE1`/`NE2`):** In Wave 2 (`N06`), our first Sherali–Adams LP script omitted outside-variable multipliers $(1 - x_j)$ and $x_j$ for $j \notin e$ and misstated $\mathrm{SA}_2 = 2N/3$ at $N=4, 5$ (where the true values are $3, 4$ because $\mathrm{SA}_2$ is exact for small $N$). Astra 6.2's semantic audit caught both issues and noted that full outside-multiplier $\mathrm{SA}_2^{\mathrm{full}}(H_3(7)) = 4.0 < 14/3$.

In `SoSBarrier.lean`, we encode the symmetric specialization of the full first Sherali–Adams lift on $H_3(N)$ — including **both** outside-variable lifted inequalities for every 3-AP edge $e = \{a,b,c\}$ and every outside vertex $j \notin e$ (with symmetric degree-0/1/2 moment values $(e_1, e_x, e_y)$ corresponding to $(1, \tilde{\mathbb{E}}[x_i], \tilde{\mathbb{E}}[x_i x_j])$):

- Local non-negativity & pair consistency: $0 \le e_y \le e_x \le e_1$, $e_1 - 2e_x + e_y \ge 0$;
- For a 3-AP edge, the original inequality is $3e_x\le2e_1$. Its multipliers at a vertex inside the edge give $2e_y\le e_x$ and $4e_x-2e_y\le2e_1$;
- Outside-variable positive multiplier ($x_j \cdot (2 - x_a - x_b - x_c) \ge 0$): $3 e_y \le 2 e_x$;
- Outside-variable complement multiplier ($(1 - x_j)(2 - x_a - x_b - x_c) \ge 0$): $5 e_x - 3 e_y \le 2 e_1$;
- Plus PSD moment matrix $e_1 M = \begin{pmatrix} e_1 & e_x \mathbf{1}^\top \\ e_x \mathbf{1} & (e_x - e_y) I_N + e_y \mathbf{1}\mathbf{1}^\top \end{pmatrix} \succeq 0$, with $M$ normalized to have constant entry one, for $\mathrm{SoS}_2$.

> **Theorem 4.1 (Uniform feasible moment profiles — `Neon4Erdos142.SoSBarrier`, `[propext, Quot.sound]`, ZERO `Classical.choice`).**
> For **every** integer $N \ge 1$:
> 1. **`sa2_full_four_sevenths_barrier`:** The scaled symmetric pseudo-expectation $(e_1, e_x, e_y) = (7, 4, 2)$ (i.e. $\tilde{\mathbb{E}}[x_i] = 4/7$, $\tilde{\mathbb{E}}[x_i x_j] = 2/7$) satisfies **every** local and outside-variable $\mathrm{SA}_2^{\mathrm{full}}$ constraint on $H_3(N)$ (the inside-edge inequality $2e_y\le e_x$ and the outside-complement inequality $5e_x-3e_y\le2e_1$ both hold with equality). Hence $\mathrm{SA}_2^{\mathrm{full}}(H_3(N)) \ge \frac{4}{7} N$ for all $N \ge 1$.
> 2. **`sos2_sa2_blindness_barrier`:** The scaled symmetric pseudo-expectation $(e_1, e_x, e_y) = (4, 2, 1)$ (i.e. $\tilde{\mathbb{E}}[x_i] = 1/2$, $\tilde{\mathbb{E}}[x_i x_j] = 1/4$) satisfies **both** every local & outside-variable $\mathrm{SA}_2^{\mathrm{full}}$ constraint **and** exact PSDness of the $(N+1) \times (N+1)$ moment matrix $M$ ($4 v^\top M v = (2 v_0 + \sum_{i=1}^N v_i)^2 + \sum_{i=1}^N v_i^2 \ge 0$, proved purely over $\mathbb{Z}$). Hence $\mathrm{SoS}_2 + \mathrm{SA}_2^{\mathrm{full}}(H_3(N)) \ge \frac{1}{2} N$ for all $N \ge 1$.

HiGHS provided the numerical linear objectives below. Independent rational certificates establish the corresponding exact values, including $4N/7$ at $N=7,9$ and all $N\ge11$. [Linear certificates and proof](https://github.com/0thernes/erdos-142-atlas/tree/main/lab/astra_sa_blocks)

| $N$ | 3-APs | Full $\mathrm{SA}_2^{\mathrm{full}}$ Constraints | Exact $r_3(N)$ | Exact $\mathrm{SA}_2^{\mathrm{full}}(H_3(N))$ | $\mathrm{SA}_2^{\mathrm{full}} / N$ | Lean $\mathrm{SoS}_2$ Floor $N/2$ |
|---:|---:|---:|---:|---:|---:|---:|
| 3 | 1 | 16 | 2 | `2.000000` | `0.666667` | `1.5` |
| 4 | 2 | 36 | 3 | `3.000000` | `0.750000` | `2.0` |
| 5 | 4 | 74 | 4 | `4.000000` | `0.800000` | `2.5` |
| 6 | 6 | 123 | 4 | `4.000000` | `0.666667` | `3.0` |
| **7** | 9 | 198 | 4 | **`4.000000`** ($= 4\cdot 7/7$) | **`0.571429`** ($4/7$) | `3.5` |
| 8 | 12 | 288 | 4 | `4.615385` ($60/13$) | `0.576923` | `4.0` |
| **9** | 16 | 412 | 5 | **`5.142857`** ($36/7$) | **`0.571429`** ($4/7$) | `4.5` |
| 10 | 20 | 555 | 5 | `5.724138` ($166/29$) | `0.572414` | `5.0` |
| **11..13** | 25–36 | 740–1,206 | 6–7 | **`4N/7` exact** | **`0.571429`** ($4/7$) | `5.5–6.5` |
| **14** | 42 | 1,491 | 8 | **`8.000000`** ($= 4\cdot 14/7$) | **`0.571429`** ($4/7$) | `7.0` |
| **15..20** | 49–90 | 1,834–4,260 | 8–9 | **`4N/7` exact** (`11.428571` at $N=20$) | **`0.571429`** ($4/7$) | `7.5–10.0` |

Write $F(N)$ for the linear optimum and $G(N)$ for the optimum after imposing the PSD condition. The normalized $(7,4,2)$ profile has an all-ones Schur-complement eigenvalue $2/7-2N/49$, negative for $N\ge8$. This excludes that particular profile. Other optimal moment matrices can still satisfy the PSD condition.
The exact certificate gives $G(N)=F(N)$ for $1\le N\le14$ and $G(N)<F(N)$ for every $N\ge15$. At $N=15$, the inequalities $Q\ge S^2$ and $Q\le34+9S/2$, where $S$ is the singleton objective and $Q$ is the sum of the pair-matrix entries, imply $G(15)\le17/2<60/7=F(15)$. [Semidefinite onset, finite witnesses and block argument](https://github.com/0thernes/erdos-142-atlas/tree/main/lab/astra_psd_onset)
The $(4,2,1)$ profile gives $G(N)\ge N/2$ at every length. A separate window argument establishes $\lim_{N\to\infty} G(N)/N=1/2$. [Window bounds](https://github.com/0thernes/erdos-142-atlas/blob/main/seats/astra-psd-windows.md)

---

## 5. Exact Positional $k$-AP Games and Odd-Parity Non-Monotonicity (`C13`, `C24`)

Game-theoretic deformations of Erdős #142 test how adversarial dynamics interact with $k$-AP structure. Across Wave 1 (`probe_spinglass_fourier_games.py`) and Wave 3 (`rust/wave3_sat4_games.rs`, resolving Grok `R41` and `R71`), we establish four exact combinatorial game hierarchies:

1. **Impartial 3-AP-free Sprague–Grundy values (C13).** Players alternately add an element of the interval to a shared 3-AP-free set. The last player to move wins. The 21 values for increasing $N$ are `1, 0, 0, 1, 1, 0, 0, 0, 0, 3, 3, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0`. Fifteen are zero (previous-player wins). The seven pairs $(2m,2m+1)$ for $1\le m\le7$ agree. The eighth pair differs, with values 0 and 2 at $N=16,17$. [Game computation and recorded values](https://github.com/0thernes/erdos-142-atlas/blob/main/neon4-dossier/lab/results/probe_spinglass_fourier_games.json)
2. **Maker–Breaker $k$-AP Games (`C13`, `C24`, verifying Grok `R41`):**

    - **$k = 3$:** Maker-first wins at $N = 5$; Breaker-first Maker wins at $N = 10$ (straddling van der Waerden $W(3,2) = 9$, well below the pigeonhole density threshold $2 r_3(N) < N$ at $N = 17$).
    - **$k = 4$:** Maker-first wins at $N = 13$ (`0.0002s`, 2,407 nodes); **Breaker-first Maker wins at $N = 17$** (`0.0121s`, 219,333 nodes — independently verifying Grok `R41`'s previously unvalidated `17`).
    - **$k = 5$:** Extended exact alpha–beta transposition search through $N = 23$ (`14.00s`, 71,151,956 Maker-first nodes, 17,210,388 Breaker-first nodes; `maker_first_win = false`), proving $N_{\mathrm{MB}}(5) > 23$ (four steps beyond Grok's `N = 20` OOM crash).

3. **Exact Avoider–Enforcer $k = 3$ Table (`C24`, resolving Grok `R71`; first in this repository, `priority: unverified` per `GR123`):** Under strict rules (all board elements are played; Enforcer wins iff Avoider ends with a 3-AP), we discover **bizarre odd-parity non-monotonicity** below $W(3,2) = 9$:

    - **Avoider-first:** Enforcer loses on $N=1\text{--}4$, **wins at $N=5$**, **LOSES at $N=6$**, then wins on $N=7\text{--}16$.
    - **Enforcer-first:** Enforcer loses on $N=1\text{--}5$, **wins at $N=6$**, **LOSES at $N=7$**, then wins on $N=8\text{--}16$.
    - *Mechanism:* Because Enforcer wins when Avoider is forced to take $\lceil N/2 \rceil$ elements on odd $N$ (Avoider-first) vs. $N/2$ elements on even $N$, adding a single board square shifts who takes the last element and temporarily relieves Avoider's pigeonhole pressure ($N=5 \to 6$ gives Avoider $3/5$ vs $3/6$, and $N=6 \to 7$ under Enforcer-first gives Avoider $3/6$ vs $3/7$). Both variants permanently stabilize at **$N = 8 < W(3,2) = 9$**.

4. **Exact Waiter–Client $k = 3$ Table (`C24`, resolving Grok `R71`; first in this repository, `priority: unverified` per `GR123`):** Each round Waiter offers 2 unclaimed elements; Client takes 1 and Waiter takes the other. Under both Beck's standard **discard-odd** rule (forcing Client into a 3-AP) and **Waiter-Maker** (Waiter building a 3-AP), the exact threshold is **$N = 8$** (`N=1..7` False, `N=8..14` True). Under **take-odd** (Client forced to take the leftover odd element), the same parity oscillation recurs: `N=5 (Win) -> N=6 (Loss) -> N=7..14 (Win)`.

![Wave 3 Opposite k=4 Saturation, SA and PSD feasible densities, Positional Games, and 848-File Forensic Audit](../lab/figures/neon4_wave3_sat4_games_sa2.png)
*Figure 2 (`neon4_wave3_sat4_games_sa2.png`): (A) Exact monotone $s_4(1\text{--}44)$ vs Lean $\sqrt{N}$ lower bound and shifted base-5 Cantor $3^t$ hits at $N=1,5,25$; (B) Wave 3 feasible density profiles and computed linear optima. Section 4 gives the certified threshold for a strict PSD gap. (C) Exact positional $k$-AP game thresholds & odd-parity Avoider–Enforcer / Waiter–Client drops; (D) 848-file, 250,316-line 6-seat forensic corpus footprint.*

---

## 6. Spin-Glass Anatomy, Pre-Asymptotic Spectral Inversion, Lee–Yang Zeros & the Exact Behrend Horizon (`C08`–`C14`)

Probing the distorted, statistical-mechanical, and pre-asymptotic zones of Erdős #142 exposes four structural phenomena missed by asymptotic intuition:

1. **Crystal/Glass Breathing, 2-Swap Shattering & Overlap Gap Property (`C11`):** Exhaustive enumeration of the extremizer space $\mathcal{E}_3(N)$ for $N = 1\text{--}38$ reveals violent oscillations between rigid crystals ($|\mathcal{E}_3(N)| \in \{1, 2\}$ at $N=14, 20, 26, 36$) and glassy plateaus ($|\mathcal{E}_3(29)| = 232$, shattering into **15 disconnected 2-swap basins**). Exact **Overlap Gap Properties** emerge at $N=31$ (forbidden overlap band $\{9, 10\}$) and $N=37$ (forbidden overlap band $\{5, 6, 7\}$). Spatial profiles exhibit **Boundary-vs-Center Inversion Duality**: max extremizers pack outer quartiles up to $1.80\times$ the center ($N=36$), whereas minimum maximal saturation sets $s_3(36)=8$ are **100% center-localized**.
2. **Pre-Asymptotic Fourier & Additive-Energy Inversion Paradox (`C12`):** Asymptotically, Roth/Kelley–Meka prove dense 3-AP-free sets must have large Fourier bias (low pseudorandomness). Yet across $N \in \{14, 20, 26, 32, 36, 38\}$, exact extremizers have **lower** normalized additive energy $E(A)/|A|^3$ (`-6.6%` to `-17.2%`), **higher** doubling constant $K(A) = |A+A|/|A|$ (`+22%` to `+25%`), and **lower** maximum non-DC Fourier bias on $\mathbb{Z}/(2N+1)\mathbb{Z}$ (`-18%` to `-23%`, `numerical_approximation`) than same-size uniform random subsets — behaving *more* Sidon-like than random before Behrend's high-dimensional spheres take over.
3. **Lee–Yang Zeros, Cyclic Non-Monotonicity & Non-Monotonic Dual LP Cuts (`C08`–`C10`):** The 3-AP-free partition polynomial $Z_N(z)$ ($N=1\text{--}24$) is 100% log-concave and non-real-rooted, with complex roots (`numerical_approximation`) pinching toward $\mathbb{R}_{>0}$ (`min_dist` $0.397 \to 0.153$). On $\mathbb{Z}/N\mathbb{Z}$, `Def A` ($d \neq 0$) and `Def B` (3 distinct elements) diverge on 12 of 17 even $N \le 34$ (Lean-proved at $N=2$ via `cyclic_defA_vs_defB_diverge_mod2`), with `Def B` suffering 8 non-monotonic drops (e.g. $14 \to 15: 6 \to 4$). Meanwhile, exact `Fraction`-certified Affine-$L$-Cut dual LPs at $N=40$ ($r_3(40)=15$) are **non-monotonic in cut window $L$**: $L \in \{3,4,5\} \mapsto 26.67$, $L=9 \mapsto 22.67$, $L=14 \mapsto 24.00$.
4. **Salem–Spencer Continuum Correction & Exact Integer Behrend Horizon (`C14`):**

    - **Salem–Spencer $\limsup$ Refutation (`N13`):** Base-3 $\{0,1\}$-digit subsets $S(N)$ satisfy $\liminf S(N)/N^{\log_3 2} = 1$, while the true $\limsup$ is **$2^{\log_3 2} \approx 1.54856265$** along $N = (3^{j+1}+1)/2$ — **16.60% higher** than Opus `FO12` / GLM's claimed $2^{1-\log_3 2} \approx 1.29152023$ at $2\cdot 3^j$ (already exceeded at $N=14$: $8 / 14^{\log_3 2} = 1.5150 > 1.2915$). Moreover, the subsequential limit set is the **full continuum** $[1, 2^{\log_3 2}]$, not two isolated points (independently confirmed by Grok `R24`).
    - **Exact Integer Behrend Horizon (`N15`):** Using exact Kronecker integer polynomial exponentiation (cross-checked by an independent `dict`-DP oracle in `verify_all_probes.py`), true Behrend sphere slices ($m \ge 3$) **first** surpass Salem–Spencer at $(d, m) = (11, 14)$, i.e., **$N = 27^{11} = 5{,}559{,}060{,}566{,}555{,}523 \approx 5.56 \times 10^{15}$**, where the maximum integer sphere shell contains **$9{,}194{,}279{,}765 > 2^{33} = 8{,}589{,}934{,}592$** points. Opus `FO13`/`E8`'s reported oscillation on $10^3\text{--}10^{10}$ was an $m=2$ binary Hamming slice artifact.

![Opposite Saturation, Spin-Glass, Lee-Yang Zeros, and Exact Behrend Horizon](../lab/figures/neon4_opposite_and_spinglass.png)
![Lee-Yang Zeros, Sprague-Grundy Nimbers, Exact Behrend Horizon, and Dual LP Cuts](../lab/figures/neon4_leeyang_games_horizon.png)
*Figures 3–4 (`neon4_opposite_and_spinglass.png` & `neon4_leeyang_games_horizon.png`): Spin-glass crystal/glass breathing, 2-swap shattering, boundary-vs-center inversion, Fourier/additive-energy inversion paradox, Lee–Yang complex zeros, Sprague–Grundy $\mathcal{G}_3(1\text{--}21)$ with the first mismatch in the eighth even–odd pair at $N=17$, exact integer Behrend Horizon ($N = 27^{11}$), and non-monotonic Affine-$L$-Cut LP bounds at $N=40$.*

---

## 7. Formalization Audits & Machine-Checked Refutation of `Erdos142Patched.lean` (`C02`–`C04`, `C23`)

Our zero-Mathlib Lean 4.35.0 library (`Neon4Erdos142`, **67 audited theorems**, `lake build --wfail` exit `0`, 5 independent Lean kernels exit `0`, **40/67 completely free of `Classical.choice`**, `NegativeTamperTest.lean` rejected with exit `1`) audits upstream `google-deepmind/formal-conjectures`, sibling formalization proposals, SDP/Sherali–Adams barriers, SAT totalizer soundness, higher-cutoff witnesses, and external deformed variants:

1. **Upstream `142.lean` Vacuity, Stale Tag & $k \in \{0,1\}$ Divergence (`FormalAudit.lean`):**

    - `tautology_exploit_unconstrained_asymptotic` (`[propext, Quot.sound]`): proves in 1 line that `∃ f, AsympEquiv r f` is tautologically inhabited by `f := r`. The genuine content of Erdős #142 lives in restricting $f$ to a syntactic/computational formula class ($\mathcal{F}_1$ Hardy/elementary AST or $\mathcal{F}_3$ polynomial-time relative approximation `FP_rel`).
    - `oai_eq_fc_of_ge_two` (**zero axioms**), `oai_vs_fc_diverge_k0`, `oai_vs_fc_diverge_k1`: proves that `OAI.Erdos3.APFree` and `FormalConjectures.Set.IsAPOfLengthFree` agree identically for all $k \ge 2$ and diverge at $k \in \{0, 1\}$.
    - Stale metadata: `FormalConjectures/ErdosProblems/142.lean` still tags `erdos_142.variants.lower` ($r_k(N) = o(N/\log N)$) as `@[category research open]` even though `3.lean` in the same repository already accepts `openai/math`'s stronger Lean bound (`exp(-c (log log N)^{1+eta})`).
    - Hostile review of `FORMALIZATION.md` §6 (`N10`, `N11`): rejects proposing a custom `axiom erdos_142.answer_pos` (violates zero-custom-axiom integrity; moreover Grok `R30` and Astra `FormulaAudit.lean` show `r ~ f` already forces eventual positivity when $r \ge 1$) and rejects an unbundled `FormulaClass` lacking an inductive AST.

2. **Formal Refutation of GLM `lean/Erdos142Patched.lean` (`PatchedGrammarRefutation.lean`, `C23`, Wave 3):**

    - GLM's `lean/Erdos142Patched.lean` attempted to remove vacuity using a `Nat`-valued expression grammar `{const, var, add, sub, mul, div, pow, log2}` and asserted on line 101 that *"`Nat.log2` truncation is harmless for `RelOne`"*.
    - **Theorem 7.1 (`nat_log2_truncation_not_harmless_for_relOne`).** Fix $m=4$ in the definition of PatchedRelOne. Given a cutoff $N_0$, let $k=N_0+2$ and $N=2^{k+1}-1$. The rounded power is $2^k$. The required upper inequality $4N\le5\cdot2^k$ gives $3\cdot2^k\le4$, contradicting $k\ge2$. Thus the two specified functions fail the relative-equivalence test. Whether other expressions in the grammar yield a given asymptotic equivalent requires a separate proof. [Lean declaration](https://github.com/0thernes/erdos-142-atlas/blob/main/neon4-dossier/lean/Neon4Erdos142/PatchedGrammarRefutation.lean)

---

## 8. 848-File, 6-Seat Forensic Audit & Corecursive Deduplication (`C21`)

In Wave 3 we audited every folder, file, line, whitespace token, and character of the collaborative `Erdos 142` corpus (`wave3_full_repo_inventory.json`: **848 files, 250,316 text lines, 2,703,374 whitespace tokens, 21,565,160 characters, 37,592,844 bytes** across 17 top-level folders, excluding `.git`/`.lake`):

- **Automated Integrity:** `0` Python syntax errors across every `.py` file; `0` non-UTF-8 decode errors; **2 corrupt 0-byte JSON files caught** (`lab/out/beta3_D19.json`, `lab/out/beta3_D20.json` from an OOM-killed Python run); all 28+ `.lean` files scanned for `sorry`, `axiom`, and `native_decide`.
- **Cross-Seat Errors Logged (Without Overwriting Sibling Files):**

    - **GLM 5.3:** `lean/Erdos142Patched.lean` `Nat.log2` truncation refuted in Lean (`N18`); `scripts/build_white_paper.py` line 66 `I_k(2D)` overgeneralization corrected to $I_k((k-1)D)$ (`N20`); 0-byte JSONs in `lab/out/`.
    - **Fable 5.2 / Opus 5.5:** Literal unfinished stubs `TRUSTED_BUILD_PLACEHOLDER` and `APAP_PLACEHOLDER` committed in `opus-dossier/DOSSIER_ROUND3.md` lines 109–110; 8 schema-violating classes (`derived`, `speculation`) and refuted `FO12` (`1.2915`) still present in `seats/opus-report.md`.
    - **GrokBot Grok 4.7:** `GR61` missed existing repo saturation datasets `s_3(1..65)` and `s_4(1..44)`; `R41` (`k=4` Breaker-first `17`) verified and `R71` (Avoider–Enforcer & Waiter–Client) resolved by Neon 4 Wave 3.
    - **MiniMax 3.1 Pro:** `mcode-lab/WHITE_PAPER_Erdos142.md` lines 64–65 (`R22`) misattribute all-$k$ $o(N/\log N)$ and $1/9$ bounds; two 404 trailing-period URLs in `LINK_STATUS.tsv`.
    - **Neon 4 Self-Audit:** Retracted Wave 2 `N06` local-only `SA_2` overclaim (`NE1`/`NE2`) and upgraded to Theorem 4.1; fixed `UPSTREAM_ISSUE_PROPOSAL.md` line 23 (`maxCard 1 N = N`) and credited Grok `R30` / Astra `FormulaAudit.lean` on eventual positivity.
- **Corecursive Deduplication Engine (`lab/dedupe.py`):** Stdlib-only implementation of all 10 `DEDUPE.md` passes converging to a Knaster–Tarski fixed point (`idempotent = True`), preserving the 6-key `54/202` constraint lattice (`13` minimal-sufficient + `19` maximal-insufficient families distinct instead of collapsing to `1`). Wave 4 ingests **434 claims across all 6 seats** (`20` zones $\times$ `6` seats in `lab/out/coverage.csv`; fixed point `420 in / 12 out / 2 conflict`; `0` `BOUND_ZOO.csv` violations; `8` Opus schema violations preserved for audit; **`44/44` unit tests pass**).

---

## 9. Wave 4: External Transcript Forensic Audit & Exact Resolution of 10 Unstudied Variants (`C25`–`C30`)

In Wave 4, we forensically audited a 3,643-line external multi-layer exploration transcript (`Google_AI_Search_Ideas.txt`) proposing 25 "unstudied 1/1" mathematical deformations (`#1`–`#25`) and 5 experimental options (`A`–`E`). Full details appear in `WAVE4_TRANSCRIPT_AUDIT_AND_25_OBJECTS.md`.

### 9.1 Twelve Audited Mathematical, Computational & Literature Errors (`C25`)
Verification against OEIS `A003002`, exact algebra, and our Lean/Rust stack caught **12 concrete errors** in the transcript:

1. **Base-2 vs. natural-log constant unit confusion:** The transcript prints `2√2 ≈ 2.8284` and `2.667` inside $\exp(-c\sqrt{\log N})$, whereas those are **base-2** constants in $2^{-c\sqrt{\log_2 N}}$. True natural-log constants are Behrend $= 2\sqrt{2\log 2} \approx 2.354820$, EHPS $= 2\sqrt{\log(24/7)} \approx 2.220039$, and 555tery 2026 (omitted by transcript) $= 2\sqrt{\log(250/73)} \approx 2.219010$.
2. **7-order-of-magnitude Behrend crossover inflation:** Flowing from the unit error, the transcript claims crossover at $4.7 \times 10^{22}$ (true exact integer Kronecker DP: $N = 27^{11} \approx 5.56 \times 10^{15}$) and miscomputes $r_3(10^{4343})$ as $10^{4227}$ instead of $10^{4247}$.
3. **Fabricated $r_3(100)=30$ and false wall at $N \approx 100$–$123$:** OEIS `A003002` gives exact **$r_3(100) = 27$**, **$r_3(123) = 32$**, **$r_3(150) = 35$**, and **$r_3(211) = 43$** ($r_3(212) \in \{43, 44\}$).
4. **Spurious factor of $d$ in integer-dimension ripple damping:** Differentiating $g(d) = d\log 2 + \frac{2\log N}{d}$ yields $g''(d_{\mathrm{opt}}) = \Theta(1/\sqrt{\log N})$; $g(d)$ is already the entire exponent (no extra factor of $d$), so the rounding loss vanishes as $O(1/\sqrt{\log N}) \to 0$.
5. **Broken $L^p$-ball proof ($\frac{d}{dp}(p/2) = 0 \implies p=2$):** Identically false ($\frac{d}{dp}(p/2) = \frac{1}{2} \neq 0$). For integer $p \ge 2$, shells scale as $d M^p$ (minimized at $p=2$); for $p \in (1, 2)$, strict convexity requires shell thickness $\Delta < c_p M^{p-2}$ to forbid collinear triples, leaving $d M^p / \Delta \sim d M^2$ invariant across all $p \in (1,2]$.
6. **Klein-bottle $N=20$ witness bug & false Cantor self-destruction:** The transcript's `2(22)-(10+14)=20=2(10)` repeats $a=b=10$ and omits $20$ (the true blocker inside $S(20)$ is $(4, 14, 10)$ with $4+10+2\cdot 14 = 42$). Worse, exact Rust computation proves $r_3^{\mathrm{KB}}(30) = 12$ and **$r_3^{\mathrm{KB}}(41) = 16$** via the exact canonical Cantor crystal `[1,2,4,5,10,11,13,14,28,29,31,32,37,38,40,41]` — refuting Cantor mirror self-destruction.
7. **Six additional precision/literature catches:** Stale 2026 frontier omitting Raghavan's $\log\log N$ loss, Kıral 2026 (`unverified`), and `openai/math` Lean vs paper split; arithmetic slips (`N=10` 5-element set called size 4, `N=40` pairs summing to 40 not 41, $d!$ missing $\frac{1}{2}$ in $\exp(\frac{1}{2}\sqrt{\log N}\log\log N)$); wrong `142.lean` encoding (`def answer := sorry`, not `∃ f`); Cohen forcing vs. Shoenfield absoluteness contradiction; inverted `AC^0` CNF polarity; and missed 1977 literature (Davis–Entringer–Graham–Simmons) on `#20`.

### 9.2 Twelve New Zero-`Classical.choice` Lean 4.35.0 Theorems & 314 Exact Rust Records (`C26`–`C30`)

In `Neon4Erdos142/TranscriptUnstudiedAudits.lean` (all `12/12` strictly `[propext, Quot.sound]`, zero `Classical.choice`) and `rust/wave4_transcript_probes.rs` (`314` verified witness records in `wave4_transcript_objects.jsonl`), we formally settle, refute, or tightly sandwich **11** of the proposed variants (plus `#10` already proved in Section 4, totaling **12 of 25** resolved/computed, with all 13 remaining gaps catalogued in `WAVE4_TRANSCRIPT_AUDIT_AND_25_OBJECTS.md`):

| Variant | Lean 4.35.0 Theorem(s) (`[propext, Quot.sound]`) | Exact Rust Range & Headline Finding | Verdict |
|---|---|---|---|
| **#3 Holographic Membrane** $r_3^{\partial}(N)$ | `holographic_membrane_no_interior_ge4`, `only_boundary_four`, `four_achievable` | Exact `1, 2, 2, 3` (`N=1..4`), then **`4` for ALL $N \ge 5$** (unique `{0,1,N-2,N-1}` for all $N \ge 8$) | **COMPLETELY SOLVED** |
| **#5 Midpoint Erosion** $A_\infty(N)$ | `midpoint_erosion_one_step_collapse` | Collapses `[0, N)` to `{0, N-1}` in **1 step** ($T(N)=1$, final size `2`) for all $N \ge 3$ | **COMPLETELY SOLVED** |
| **#18 Carryless XOR** $r_3^{\oplus}(N)$ (Opt B) | `xor_shift_odd_popcount_valid`, `odd_popcount_count_even` | Exact `1..40`: $r_3^{\oplus}(N) \ge \lfloor N/2 \rfloor = \Theta(N)$; beats odd-pop LB at `N=30 (16>15)` and **`N=31 (17/31 = 0.5484)`**. | **OPTION B REFUTED** ($\Theta(N)$) |
| **#20 Monotone Permutations** $r_3^{\mathrm{perm}}(N)$ | `parity_split_perm_monotone_3ap_free` | Recursive parity-split proves $r_k^{\mathrm{perm}}(N) = N$ for all $k \ge 3$ (crediting Davis–Entringer–Graham–Simmons 1977) | **COMPLETELY SOLVED** |
| **#9 Parity-Locked** $r_3^{\mathrm{alt}}(N)$ | `parity_locked_mod4_valid` | Exact balanced `2..32`: $r_3^{\mathrm{alt}}(N) \ge 2\lfloor N/4\rfloor = \Theta(N)$; period-8 staircase hitting `m(30..32)=8` (density `1/2`) | **LINEAR $\Theta(N)$ PROVED** |
| **#1 Klein-Bottle** $r_3^{\mathrm{KB}}(N)$ | `klein_bottle_half_interval_valid` | Exact `1..42`: $r_3(\lfloor N/2\rfloor) \le r_3^{\mathrm{KB}}(N) \le r_3(N)$; `13` splits (first `N=20: 8<9`); Cantor crystal survives at `N=41 (16=16)` | **SANDWICHED & REFUTED** |
| **#12 AM-GM Hybrid** $r_3^{\mathrm{AM-GM}}(N)$ | Analytic random-translation proof + exact Rust | Exact `1..42` (`14` splits, first `N=5: 3<4`); $(6/\pi^2 - o(1)) r_3(\lfloor N/2\rfloor) \le r_3^{\mathrm{AM-GM}}(N) \le r_3(N)$ | **ASYMPTOTIC SANDWICH** |
| **#21 Braid Step $d \ge 2$** $r_3^{\mathrm{Braid}}(N)$ | `braid_step_ge2_parity_split` | Exact `1..42` (plateau `16` on `N=32..42`); $r_3(N) \le r_3^{\mathrm{Braid}}(N) \le r_3(\lfloor N/2\rfloor) + r_3(\lceil N/2\rceil) = o(N)$ | **SUBLINEAR $o(N)$ PROVED** |
| **#25 Prime-$\Omega$ Dual** $r_3^{\Omega}(N)$ | `omega_dual_fiber_3ap_free` | Exact `1..34`: hits **`24/34 = 0.706` pre-asymptotic trap**, yet Lean proves $r_3^{\Omega}(N) \le (\lfloor\log_2 N\rfloor + 1) r_3(N) = o(N)$. | **SUBLINEAR $o(N)$ PROVED** |
| **#15 Syndetic Cap** $\tau_{\min}(N)$ (Opt A) | `syndetic_gap_size_lb` ($N \le \tau(\text{card}+1)$) | Exact `1..42` jumps at `N = 1, 3, 9, 23, 34` ($\tau_{\min}=1\text{--}5$); Lean refutes $\tau = O(\log N)$ for all large $N$ | **LOG-GAP REFUTED** |
| **#24 2-Color Disjoint** $r_3^{\mathrm{disj}}(N)$ (Opt C) | Exact 2-color branch-and-bound | Exact `1..26`: equals $N$ on `1..8`, breaks at exact **$W(3,2)=9$ (`8 < 9`)**, reaches $19 < 2 r_3(26)=22$ | **EXACT RAMSEY BREAK** |
| **Option D Greedy** (`N=20..5000`) | Deterministic min-destruction Rust engine | Oscillates `0.8125×–1.2812×` around base-3 Cantor (`N=5000: 259 vs 256`), tracking $\approx 1.22 N^{\log_3 2}$ with zero Behrend emergence | **NO BEHREND EMERGENCE** |

![Wave 4 Forensic Audit & Exact Computation of 10 Unstudied Variants](../lab/figures/neon4_wave4_transcript_audit_25.png)
*Figure 5 (`neon4_wave4_transcript_audit_25.png`): (A) Sub-linear deformations $r_3^{\mathrm{KB}}$, $r_3^{\mathrm{AM-GM}}$, and $r_3^{\mathrm{Braid}}$ vs classical $r_3(N)$ (`N=1..42`, confirming `N=41` Cantor crystal survival); (B) Linear-density refutations $r_3^{\oplus}/N$ (`N=31: 17/31`) and $2m/N$ vs the `24/34 = 0.706` pre-asymptotic trap on $r_3^{\Omega}/N$; (C) Exact Holographic wall $r_3^{\partial}(N)=4$, 2-color $W(3,2)=9$ break, and Syndetic $\tau_{\min}(1\text{--}42)$; (D) Option D greedy vs base-3 Cantor (`N=20..5000`).*

---

## 10. Verbatim Lean 4.35.0 `#print axioms` Audit (`132/132` Theorems Across `24` Zero-Mathlib Modules)

Live execution on `leanprover/lean4:v4.35.0` (`lake build --wfail` exit `0`, 24 zero-Mathlib modules, `0` warnings; `leanchecker Neon4Erdos142` exit `0`; `NegativeTamperTest.lean` exit `1`; Waves 1–8 `67/67` and Waves 10–11 chained modules additionally cross-checked across all 5 independent Lean 4.35.0 kernels: `lean`, `leanchecker --fresh`, `leanchecker-paranoid --fresh`, `con-leche --verified`, `con-ron --verified`, `nanoda_bin`):

```text
'Neon4Erdos142.validSubset_split_subadditive' depends on axioms: [propext, Quot.sound]
'Neon4Erdos142.validSubset_lipschitz_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'Neon4Erdos142.carryFree_product_valid' depends on axioms: [propext, Quot.sound]
'Neon4Erdos142.saturation_quadratic_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Neon4Erdos142.saturation_16_ge_4' depends on axioms: [propext, Classical.choice, Quot.sound]
'Neon4Erdos142.tautology_exploit_unconstrained_asymptotic' depends on axioms: [propext, Quot.sound]
'Neon4Erdos142.oai_eq_fc_of_ge_two' does not depend on any axioms
'Neon4Erdos142.oai_vs_fc_diverge_k0' depends on axioms: [propext, Quot.sound]
'Neon4Erdos142.oai_vs_fc_diverge_k1' depends on axioms: [propext, Quot.sound]
'Neon4Erdos142.cyclic_defA_vs_defB_diverge_mod2' depends on axioms: [propext, Quot.sound]
'Neon4Erdos142.dyadic_telescoping_identity' depends on axioms: [propext, Quot.sound]
'Neon4Erdos142.pigeonhole_adjacent_ratio' depends on axioms: [propext, Quot.sound]
'Neon4Erdos142.monotone_grid_squeeze' depends on axioms: [propext, Quot.sound]
'Neon4Erdos142.exact_s3_16_eq_4' depends on axioms: [propext, Classical.choice, Quot.sound]
'Neon4Erdos142.cantorCrystal14_valid' depends on axioms: [propext, Quot.sound]
'Neon4Erdos142.cantorCrystal14_blocks_all_27' depends on axioms: [propext, Quot.sound]
'Neon4Erdos142.carryFree_cantor_squared' depends on axioms: [propext, Quot.sound]
'Neon4Erdos142.base4SatAt_isMaximal' depends on axioms: [propext, Classical.choice, Quot.sound]
'Neon4Erdos142.base4Bridge_isMaximal' depends on axioms: [propext, Classical.choice, Quot.sound]
'Neon4Erdos142.opposite_erdos_142_pow4_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'Neon4Erdos142.opposite_erdos_142_theta_sqrt_all_N' depends on axioms: [propext, Classical.choice, Quot.sound]
'Neon4Erdos142.sos2_moment_matrix_psd' depends on axioms: [propext, Quot.sound]
'Neon4Erdos142.sos2_sa2_blindness_barrier' depends on axioms: [propext, Quot.sound]
'Neon4Erdos142.sa2_full_four_sevenths_barrier' depends on axioms: [propext, Quot.sound]
'Neon4Erdos142.saturation4_quadratic_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Neon4Erdos142.base5Sat4_isMaximal' depends on axioms: [propext, Classical.choice, Quot.sound]
'Neon4Erdos142.opposite_erdos_142_k4_pow5_sandwich' depends on axioms: [propext, Classical.choice, Quot.sound]
'Neon4Erdos142.nat_log2_truncation_not_harmless_for_relOne' depends on axioms: [propext, Quot.sound]
'Neon4Erdos142.holographic_membrane_no_interior_ge4' depends on axioms: [propext, Quot.sound]
'Neon4Erdos142.holographic_membrane_only_boundary_four' depends on axioms: [propext, Quot.sound]
'Neon4Erdos142.holographic_membrane_four_achievable' depends on axioms: [propext, Quot.sound]
'Neon4Erdos142.midpoint_erosion_one_step_collapse' depends on axioms: [propext, Quot.sound]
'Neon4Erdos142.xor_shift_odd_popcount_valid' depends on axioms: [propext, Quot.sound]
'Neon4Erdos142.odd_popcount_count_even' depends on axioms: [propext, Quot.sound]
'Neon4Erdos142.parity_split_perm_monotone_3ap_free' depends on axioms: [propext, Quot.sound]
'Neon4Erdos142.parity_locked_mod4_valid' depends on axioms: [propext, Quot.sound]
'Neon4Erdos142.klein_bottle_half_interval_valid' depends on axioms: [propext, Quot.sound]
'Neon4Erdos142.braid_step_ge2_parity_split' depends on axioms: [propext, Quot.sound]
'Neon4Erdos142.omega_dual_fiber_3ap_free' depends on axioms: [propext, Quot.sound]
'Neon4Erdos142.syndetic_gap_size_lb' depends on axioms: [propext, Quot.sound]
'Neon4Erdos142.k5_period25_free_24' depends on axioms: [propext]
'Neon4Erdos142.k5_period27_free_26' depends on axioms: [propext]
'Neon4Erdos142.k6_period30_roth_escape' depends on axioms: [propext]
'Neon4Erdos142.k6_period7_exact_witness' depends on axioms: [propext]
'Neon4Erdos142.k3_period65_witness' depends on axioms: [propext]
'Neon4Erdos142.szekeres122_valid' depends on axioms: [propext, Quot.sound]
'Neon4Erdos142.totalizer_clauses_satisfied' depends on axioms: [propext, Quot.sound]
'Neon4Erdos142.apFreeClauses_satisfied' depends on axioms: [propext, Classical.choice, Quot.sound]
'Neon4Erdos142.totalizer_unsat_implies_no_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
'Neon4Erdos142.sa1_block7_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
'Neon4Erdos142.sa1_block7_multiples' depends on axioms: [propext, Classical.choice, Quot.sound]
'Neon4Erdos142.psd_15_ordinary_quad' depends on axioms: [propext, Classical.choice, Quot.sound]
'Neon4Erdos142.psd_15_refutes_linear_face' depends on axioms: [propext, Classical.choice, Quot.sound]
'Neon4Erdos142.psd_15_le_17_over_2' depends on axioms: [propext, Classical.choice, Quot.sound]
'Neon4Erdos142.psd_15_center_cut_le_433_over_51' depends on axioms: [propext, Classical.choice, Quot.sound]
'Neon4Erdos142.psd_strict_seed_15' depends on axioms: [propext, Classical.choice, Quot.sound]
'Neon4Erdos142.psd_strict_seed_16' depends on axioms: [propext, Classical.choice, Quot.sound]
'Neon4Erdos142.psd_strict_seed_17' depends on axioms: [propext, Classical.choice, Quot.sound]
'Neon4Erdos142.psd_strict_seed_18' depends on axioms: [propext, Classical.choice, Quot.sound]
'Neon4Erdos142.psd_strict_seed_19' depends on axioms: [propext, Classical.choice, Quot.sound]
'Neon4Erdos142.psd_strict_seed_20' depends on axioms: [propext, Classical.choice, Quot.sound]
'Neon4Erdos142.psd_strict_seed_21' depends on axioms: [propext, Classical.choice, Quot.sound]
'Neon4Erdos142.psd_strict_gap_all_ge_15' depends on axioms: [propext, Classical.choice, Quot.sound]
'Neon4Erdos142.psd_modular_feasible' depends on axioms: [propext, Quot.sound]
'Neon4Erdos142.psd_modular_psd' depends on axioms: [propext, Quot.sound]
'Neon4Erdos142.psd_mod7_attains_4_over_7' depends on axioms: [propext, Quot.sound]
'Neon4Erdos142.psd_15_lower_25_over_3' depends on axioms: [propext, Quot.sound]
'Neon4Erdos142.sat3_sq_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'Neon4Erdos142.sat3_sq_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
'Neon4Erdos142.sat3_pow4_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
'Neon4Erdos142.sat3_theta_sqrt_asymptotic' depends on axioms: [propext, Classical.choice, Quot.sound]
'Neon4Erdos142.erratum_E21_constant_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'Neon4Erdos142.sat4_sq_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'Neon4Erdos142.sat4_pow5_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
'Neon4Erdos142.thm_5_17' depends on axioms: [propext, Classical.choice, Quot.sound]
'LratSoundness.lrat_unsat_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'LratSoundness.vdw_2_3_W9_unsat' depends on axioms: [propext, Classical.choice, Quot.sound]
'LratSoundness.r4_N7_tot_unsat' depends on axioms: [propext, Classical.choice, Quot.sound]
'LratSoundness.r5_N9_tot_unsat' depends on axioms: [propext, Classical.choice, Quot.sound]
'LratSoundness.r6_N11_tot_unsat' depends on axioms: [propext, Classical.choice, Quot.sound]
'LratSoundness.cap3_Z8_unsat' depends on axioms: [propext, Classical.choice, Quot.sound]
'LratSoundness.f_3_D1_N12_unsat' depends on axioms: [propext, Classical.choice, Quot.sound]
'LratSoundness.tamper_truncated_rejected' depends on axioms: [propext, Classical.choice, Quot.sound]
'LratSoundness.tamper_corrupted_hint_rejected' depends on axioms: [propext, Classical.choice, Quot.sound]
'LratSoundness.tamper_deleted_id_reuse_rejected' depends on axioms: [propext, Classical.choice, Quot.sound]
'LratSoundness.tamper_wrong_literal_rejected' depends on axioms: [propext, Classical.choice, Quot.sound]
'LratSoundness.vdw_2_3_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
'RothEscape.periodic_prefix_lower' depends on axioms: [propext, Quot.sound]
'RothEscape.word177_free_12' depends on axioms: [propext, Quot.sound]
'RothEscape.word177_not_cyclic_free' depends on axioms: [propext]
'RothEscape.beta3_12_lower_all_n' depends on axioms: [propext, Quot.sound]
'RothEscape.roth_escape_margin_exact' does not depend on any axioms
'RothEscape.cap3_Z13_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
'RothEscape.cap3_Z15_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
'RothEscape.cap3_Z17_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
'RothEscape.cap3_Z19_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
'RothEscape.word56_free_11' depends on axioms: [propext, Quot.sound]
'RothEscape.word140_free_13' depends on axioms: [propext, Quot.sound]
'RothEscape.word30_free_5' depends on axioms: [propext, Quot.sound]
'HeisenbergH5.h5_iff_ag35' depends on axioms: [propext, Classical.choice, Quot.sound]
'HeisenbergH5.witnessAG42_is_3cap' depends on axioms: [propext, Classical.choice, Quot.sound]
'HeisenbergH5.witnessH5_42_valid' depends on axioms: [propext, Classical.choice, Quot.sound]
'HeisenbergH5.ag35_max_le_42' depends on axioms: [propext, Classical.choice, Quot.sound]
'HeisenbergH5.h5_exact_42' depends on axioms: [propext, Classical.choice, Quot.sound]
'HeisenbergH5.cap43_has_plane_ge_10' depends on axioms: [propext, Classical.choice, Quot.sound]
'Order64Abelian.z2_doubling' depends on axioms: [propext, Quot.sound]
'Order64Abelian.cyclic_index2_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
'Order64Abelian.exact_Z2_6' depends on axioms: [propext, Classical.choice, Quot.sound]
'Order64Abelian.exact_Z2_4xZ4' depends on axioms: [propext, Classical.choice, Quot.sound]
'Order64Abelian.exact_Z2_3xZ8' depends on axioms: [propext, Classical.choice, Quot.sound]
'Order64Abelian.exact_Z2_2xZ4_2' depends on axioms: [propext, Classical.choice, Quot.sound]
'Order64Abelian.exact_Z2_2xZ16' depends on axioms: [propext, Classical.choice, Quot.sound]
'Exponent4GroupBound.exponent4_abelian_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
'Exponent4GroupBound.exact_Z4xZ4xZ4' depends on axioms: [propext, Classical.choice, Quot.sound]
'Exponent4GroupBound.upper_Z4_4_136' depends on axioms: [propext, Classical.choice, Quot.sound]
'Z4RankObstruction.no_skew_tournament_ge_4' depends on axioms: [propext, Classical.choice, Quot.sound]
'Z4RankObstruction.z4Pow_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
'Z4RankObstruction.z4Pow_strict_drop_ge_4' depends on axioms: [propext, Classical.choice, Quot.sound]
'Z4RankObstruction.upper_Z4Pow4_135' depends on axioms: [propext, Classical.choice, Quot.sound]
'Z4RankObstruction.z4Pow_sharp_dichotomy' depends on axioms: [propext, Classical.choice, Quot.sound]
'Extraspecial3APEscape.central_unique_square_escape' depends on axioms: [propext, Classical.choice, Quot.sound]
'Extraspecial3APEscape.nonabelian_sign_flip_k3_vs_k4' depends on axioms: [propext, Classical.choice, Quot.sound]
'ErdosSelfridgeKAP.erdos_selfridge_breaker_wins' depends on axioms: [propext, Quot.sound]
'K6RothEscape.affine_bound_of_bst_k6' depends on axioms: [propext, Classical.choice, Quot.sound]
'K6RothEscape.density_k6_D1' depends on axioms: [propext, Classical.choice, Quot.sound]
'K6RothEscape.density_k6_D2_to_D4' depends on axioms: [propext, Classical.choice, Quot.sound]
'K6RothEscape.density_k6_D5' depends on axioms: [propext, Classical.choice, Quot.sound]
'K6RothEscape.density_k6_D6' depends on axioms: [propext, Classical.choice, Quot.sound]
'K6RothEscape.max_cyclic_density_k6_ge_6' depends on axioms: [propext, Classical.choice, Quot.sound]
'K6RothEscape.k6_d5_roth_escape' depends on axioms: [propext, Classical.choice, Quot.sound]
'K6RothEscape.k6_d7_period50_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'K6RothEscape.resK6D7_has_step8_ap' depends on axioms: [propext, Quot.sound]
```

**Summary:** **`132/132` audited theorems** strictly within standard Lean 4 axioms (`0 sorryAx`, `0 Lean.ofReduceBool`, `0 Lean.trustCompiler`, `0` custom axioms; **`51/132` completely free of `Classical.choice`**: `2` zero-axiom, `6` strictly `[propext]`, `43` strictly `[propext, Quot.sound]`; `81` using standard `[propext, Classical.choice, Quot.sound]`).

### 10.1 Statement-Fidelity & Non-Vacuity Witness Summary (Playbook v1.3 Items 8 & 10)
Every headline theorem in `lean/Neon4Erdos142/` has been signed off for literal statement fidelity and explicit non-vacuity witnesses in [`docs/STATEMENT_FIDELITY.md`](../docs/STATEMENT_FIDELITY.md):

| Sovereign Module Family | Headline Theorem(s) | Non-Vacuity / Small-Case Witness | Axiom Class |
|---|---|---|---|
| `FormalAudit`, `PatchedGrammarRefutation` | `oai_eq_fc_of_ge_two`, `not_patched_rel_one` | Concrete $k \in \{0,1,2\}$ & $N = 2^{k+1}-1$ | Zero-axiom / `[propext, Quot.sound]` |
| `SaturationAsymptotics`, `Base4/5Saturation` | `thm_5_17`, `s4_base5_upper` | $4^t \mapsto 2^t$ ($t \le 3$), $5^t \mapsto 3^t$ ($t \le 2$) | Zero-choice core / Standard |
| `SoSBarrier`, `PsdSeparation` | `sa1_psd_lower_half`, `psd_onset_15` | Feasible moments on $N=7,14,15$ | Zero-choice core / Standard |
| `LratSoundness`, `TotalizerSoundness` | `lrat_checker_sound`, `vdw_2_3_le_9` | 6 live CaDiCaL replays + 4 tamper controls | Standard (`0` forbidden) |
| `RothEscape`, `K6RothEscape` | `roth_escape_margin_exact`, `k6_d5_roth_escape` | Closed BSTs (`1,343`/`3,424` states), period 30/50 | Zero-axiom / Standard |
| `HeisenbergH5`, `Z4RankObstruction` | `h5_exact_42`, `z4_rank_dichotomy` | Explicit 42-cap in $\mathbb{F}_5^3$; $n=1,2,3$ caps | Standard / Zero-choice core |
| `Extraspecial3APEscape`, `ErdosSelfridgeKAP` | `extraspecial_half_density`, `erdos_selfridge_breaker_wins` | $D_8, Q_8$ cosets; finite Breaker strategies | `[propext, Quot.sound]` / Standard |

---

## 11. Reproducibility, Preserved Open Gaps & AI-Use Disclosure

### 11.1 Preserved Open Gaps & Blindspots (Current as of `v2.1.0`, December 3, 2026 — Never Hidden)
1. **Erdős Problem #142 itself remains OPEN** (\$10,000 prize): the $k=3$ defect exponent window $[1/6, 1/2]$ (`derived`, conditional on Raghavan's unrefereed preprint; $[1/12, 1/2]$ on refereed results alone) remains wide open and may not even possess a limit.
2. **Exact bounded-difference cutoff frontier (advanced through Waves 10–11):**
   - **$k = 3$:** Exact through **$D = 84$** (`β_3(52..64) = 14/65`, `β_3(65..68) = 14/69`, `β_3(69..84) = 1/5`); next open cutoff is **$D = 85$** (first step-85 obstruction of the period-85 witness `17/85`).
   - **$k = 4$:** Exact through **$D = 34$** (`β_4(27..34) = 2/5`); next open cutoff is **$D = 35$** (lower witness `21/55` valid through $D = 54$).
   - **$k = 5$:** Tightened to **$5/9 \le \beta_5(25\text{--}26) \le 3/5$** (`5 f_{5,D}(n) <= 3n + 38`, zero checkpoints); exact value at $D = 25\text{--}26$ remains open.
   - **$k = 6$:** Exact through **$D = 10$** (`28/41, 277/412, 75/112, 17/26`) plus sharp bracket **$13/20 \le \beta_6(11) \le 15/23$** (width `1/460`); exact value at $D = 11$ and $D \ge 12$ remains open.
3. **Asymptotic saturation constants and exponents (`Q10`):** For $k=3$, $\sqrt{2/3} \le s_3(N)/\sqrt{N} \le 2$ universally (`SaturationAsymptotics.lean`) and $\liminf s_3(N)/\sqrt{N} \le 1$, but convergence of $s_3(N)/\sqrt{N}$ and global monotonicity beyond enumerated lengths remain open. For $k \ge 4$, `SaturationEnergyGap.lean` proves unconditional super-$\sqrt{N}$ additive-energy forcing ($(N - |A|)^2 \le k^2 |A| \max(E_{1,1}, E_{2,1})$) and conditional $s_k(N)/\sqrt{N} \to \infty$ under BSG+Freiman+Szemerédi, while closing the unconditional exponent gap $[1/2, \log_5 3]$ for $k=4$ and testing $s_4(125)$ remain open.
4. **Higher-degree convex barriers (`Q6` CLOSED; `Q7` Split):** Open Problem `Q6` is **CLOSED to zero gap** ($\lim_{N\to\infty} U_{\mathrm{full}}(N)/N = 6/13$ via 2D multiplicative Følner averaging in `SA2ExactLimit.lean`), and the **linear Sherali–Adams half of `Q7` is CLOSED** ($\mathrm{SA}_t(H_3(N)) \ge \frac{2(t+1)}{t^2+3t+3} N$ for all $t \ge 1$, and $\mathrm{SA}_t(H_k(N)) \ge \frac{k-1}{t+k} N$ for all $k \ge 3, t \ge 0$). By contrast, the **semidefinite / Lasserre (`SoS_{2t}`) half of `Q7`** — determining the Lasserre degree required for $o(1)$ limiting density on $H_3(N)$ — remains **OPEN**.
5. **Finite-group caps (`Q13` CLOSED; higher ranks open):** $\alpha_4(H_5) = m_3(\mathrm{AG}(3,5)) = 42$ is **CLOSED** (`HeisenbergH5.lean`), and the infinite-dimensional $\mathbb{Z}_4^n$ rank obstruction proves $\alpha_4(\mathbb{Z}_4^n) < 2^{n-1}(2^n+1)$ for every $n \ge 4$ (`Z4RankObstruction.lean`), leaving the exact value $120 \le \alpha_4(\mathbb{Z}_4^4) \le 135$ (order 256) and higher odd-$p$ Heisenberg caps $\alpha_p(H_p)$ open.
6. **Exact $r_3(212) \in \{43, 44\}$ (`Q12`), top-tail log-concavity beyond $N=104$ (`Q9`), & 5-AP Maker–Breaker exact lower replay (`Q14`):** `r_3(212)` remains undecided (128-cube C&C run archived in the atlas); top-tail log-concavity is gap-free double-verified through $N=100$ with a newly discovered **4th failure at $N=104$**, leaving $N \in \{101, 102, 103\}$ and $N \ge 105$ open; 4-AP Maker–Breaker is **completely classified** (`13`/`17`) and $M_{\mathrm{MF}}(5) \le 28$ is unconditionally kernel-proved in Lean (`MakerBreaker5APFinal.lean`), while kernel replay of Breaker's $N=27$ refutation (computed in `563.3M` OpenMP nodes) remains open.
7. **Remaining Wave 4 transcript variants (`13/25` unclosed):** Exact asymptotic ratios for `#1, #9, #12, #15, #21, #24, #25`, plus open/under-specified variants `#2, #6, #7, #8, #11, #13, #14, #16, #17, #19` (with tolerance $\varepsilon$), `#22, #23`, remain explicitly preserved in `WAVE4_TRANSCRIPT_AUDIT_AND_25_OBJECTS.md`.

### 11.2 Limitations, Threats to Validity & Real-vs-Metaphor Boundaries (`B41`)
1. **Grand Problem Status:** Erdős Problem #142 remains **OPEN** and this manuscript has not undergone external peer review.
2. **Formal Specification vs. Kernel Validity:** Lean 4.35.0 kernel checking (`132/132` theorems) proves internal deduction from standard axioms, while definition fidelity is audited separately via `FormalAudit.lean`, `PatchedGrammarRefutation.lean`, and non-vacuity witness lemmas.
3. **External Multi-Billion-Transition Replays:** Binary `.ap3`/`.ap3w`/`.ap4` D-flow certificates (`D=52..84`, `k=4 D=27..34`) are replayed outside the Lean kernel by three independent compiled engines (C++20/ASM, `#![forbid(unsafe_code)]` Rust, Zig `ReleaseSafe`) with live tamper rejection, bridged to asymptotic density inside Lean.
4. **Pre-Asymptotic & Unrefereed Literature Caution:** Exact values ($N \le 211$) and bounded-difference slopes ($D \le 84$) sit far below the Behrend crossover ($5.56\times 10^{15}$) and cannot extrapolate the asymptotic exponent; unrefereed preprints (Raghavan 2026, Elsholtz–Roth 2026) remain strictly tagged `paper-only` / `reported`.
5. **Real vs. Metaphor:** Terms such as *spin-glass anatomy*, *Cantor crystal*, and *polytope blindness* are descriptive names for formal combinatorial objects ($Z_N(z)$, base-$3$/$4$ maximizers, $\mathrm{SA}_t / L_t$ integrality gaps). All float64 quantum/AD/RCT computations are tagged `numerical_approximation`, and our pre-registered 480-trial `RDSEED`/Moonlab RCT confirmed `NULL_HELD_NO_ENTROPY_ADVANTAGE` (full details in `LIMITATIONS.md`).

### 11.3 Clean Reproduction & Provenance
All artifacts in `0thernes/erdos-142-frontier-dossier` (`v2.1.0`, archived as `0TH-2026-030` in `0thernes-research-archive` with DigiCert RFC 3161 timestamp and Software Heritage snapshot) and `0thernes/erdos-142-atlas` (`v0.19.6` / Edition 7.6) are SHA-256 checksummed and verified under informational GitHub Actions CI (`Lean 4.35.0 --wfail + leanchecker + NegativeTamperTest`, 6-family Verified-LRAT SAT replay + `SB38` negative-control tamper suite, zero-`unsafe` Rust solvers & D-flow `cutoff52` checkpoint verifier, 14-cert zero-float Python `SA_R2` checker, `lean_sorry_fence_audit.py`, `novelty_gate.py`, and differential oracles). OEIS sequences `A003002`–`A003005`, `A051013`, `A262347`, `A304884`, and `A334187` are attributed under `CC BY-SA 4.0` (`E28`).

### 11.4 Transparent AI-Use Disclosure (`B41`)
This white paper and its companion Lean 4.35.0, SAT/LRAT, Rust 1.94.1, C++20 (GCC 16.1.0), Zig 0.17, Eshkol v1.3.6-evolve, C11 Moonlab, and Python artifacts were developed interactively by **Antigravity / Gemini 4 Neon** under the research direction, verification standards, and editorial oversight of **Alexander Stephen Donahue** (`Independent Researcher, Spokane, WA, USA`, handle `0thernes`). Cross-seat adversarial audits incorporated publicly verifiable outputs across the collaborative multi-AI atlas (**GPT / Astra 6.2 / Codex**, **Claude / Fable 5.2 / Opus 5.5**, **OpenCode Go / GLM 5.3 Abliterated Max**, **MiniMax 3.1 Pro**, **GrokBot / Grok 4.7 / Composer 3.0**, and **DeepSeek** audited artifacts) and live native tools from the local **Tsotchke** corpus. Every sovereign formal theorem (**`132/132`** across `24` modules) is kernel-checked under `lean v4.35.0 --wfail` and independent `leanchecker` (`0` forbidden axioms), and every SAT UNSAT claim (**`110/110`**) is independently checked via pure-Python LRAT verification; no external peer review is claimed, and Erdős Problem #142 remains **OPEN**.

---

## 12. Wave 5 & Tsotchke 27-Repo Frontier Extension (2026-11-30)

Wave 5 combines our complete priority/errata reconciliation (`E01`–`E15`) with **six verified extensions** spanning pure linear Sherali–Adams relaxations, 5-kernel Lean certification, recurring crystalline-jump log-concavity failure, a tighter world record on $\beta_3(39)$, compiled Eshkol exact-AD variational optimization, and Moonlab/QGTL/MBL quantum spin-glass physics.

### 12.1 Pure Linear Round-2 Sherali–Adams Breaks the $1/2$ Barrier Without PSD (`C31`)
On the 3-AP hypergraph $H_3(N)$, pure 3-local Boolean consistency (`SA3_atoms`: all 8 local probabilities on every 3-subset nonnegative, $y_{\text{3-AP}} = 0$) remains completely blind at $\frac{2}{3}N$ for all $N \ge 6$. By contrast, the **pure linear Round-2 Sherali–Adams lift** $\mathrm{SA}_{R2}(N)$ (degree-$\le 3$ moments, multiplying every $2 - x_a - x_b - x_c \ge 0$ by all degree-2 Boolean factors, **zero PSD constraints**) tracks $r_3(N)$ tightly through $N = 16$ ($\mathrm{SA}_{R2}(16) = 8$) and **crosses strictly below $1/2$ at the exact onset $N = 17$**, certified by zero-dependency, zero-float integer dual certificates (`lab/verify_sa_round2_certs.py --require-below-half`):
- $\mathrm{SA}_{R2}(16) \le 8{,}000{,}009/1{,}000{,}000 < 8.000010$ (`476` active rows; $\ge 1/2$),
- $\mathrm{SA}_{R2}(17) \le 20{,}715{,}833/2{,}500{,}000 < 8.286334$ (`508` active rows; density **$20{,}715{,}833/42{,}500{,}000 < 0.487432 < 1/2$**),
- $\mathrm{SA}_{R2}(18) \le 43{,}538{,}257/5{,}000{,}000 < 8.707652$ (`517` active rows; density **$43{,}538{,}257/90{,}000{,}000 < 0.483759 < 1/2$**),
- $\mathrm{SA}_{R2}(19) \le 22{,}829{,}073/2{,}500{,}000 < 9.131630$ (`585` active rows; density **$22{,}829{,}073/47{,}500{,}000 < 0.480613 < 1/2$**, outward-rounded per `E29`/`OI32`).

By subadditivity, a finite upper dual gives an upper bound on limiting density. Later certificates give a cap of $123372457/260000000$ ($< 0.474510$) for the linear round-two density and a cap below $0.403162$ for Boolean order-two Lasserre. These separate upper bounds leave the ordering of the two limiting optima undetermined by this comparison. Both caps are strictly below the first semidefinite lift’s limiting density $1/2$.
[Linear round-two certificate](https://github.com/0thernes/erdos-142-atlas/tree/main/papers/local-density) · [Boolean order-two certificates](https://github.com/0thernes/erdos-142-atlas/tree/main/lab/astra_lasserre2)

### 12.2 Tsotchke 27-Repo Powered Discoveries (`C32`–`C36`)
Full recipes, verbatim receipts, and the honest 27-repo applicability matrix live in `tsotchke-bridge/TSOTCHKE_ERDOS142_BRIDGE.md`:
1. **5-Independent-Kernel / 6-Run Lean 4.35.0 Certification (`C32`):** Expanded in Wave 8 to all **67/67** `Neon4Erdos142` theorems passing `lean v4.35.0`, `leanchecker --fresh`, `leanchecker-paranoid --fresh`, `con-leche --verified` (`3,820` decls), `con-ron --verified` (`3,820` decls), `nanoda_bin` (`4,167` decls), and live `NegativeTamperTest.lean` rejection (`exit 1`).
2. **Recurring Crystalline-Jump Log-Concavity Failure (`C33`):** GCC 16.1.0 `__uint128_t` exact tail enumeration (`N = 58..66`, 100% brute-force verified on `1..18` and matching OEIS `A334187` [Cariboni] through `n <= 70` per `E16`) reveals that $Z_N(z)$ log-concavity breaks **again and across a wider 3-step band** at the next crystalline jump $r_3: 19 \to 20$: $N=63$ (`162^2 = 26,244 < 33,485 × 2 = 66,970`, ratio `0.3919`), $N=64$ (`408^2 = 166,464 < 86,719 × 4 = 346,876`, ratio `0.4799`), and $N=65$ (`1096^2 = 1,201,216 < 205,033 × 8 = 1,640,264`, ratio `0.7323`), recovering at $N=66$ (`ratio 1.3417`; extended gap-free to $N = 96$ in Section 14).
3. **Historical Upper Tightening $\beta_3(39) \in [3/13,\, 4/17]$ (`C34`, superseded by exact `3/13` per `LA-N5`):** Following Astra's exact strict-prefix closure of $\beta_3(27)=2/7$, $\beta_3(28)=8/29$, $\beta_3(29\text{--}36)=10/37$, and $\beta_3(37\text{--}38)=10/39$ (independently replayed by Grok), GCC 16.1.0 progressive runs tightened $D=39$ past Astra's earlier `61/250` through `17/70 -> 6/25 -> 5/21 -> 19/80 -> 4/17` (`5,926,046` verified inequalities, proving $17 f_{39}(n) \le 4n + 108\ \forall n \ge 1$). Astra's subsequent strict-prefix certificate (`lab/astra_prefix_crosscheck/cutoff39.md`) established exact $\beta_3(D) = 3/13$ across $39 \le D \le 51$ (`13 f_{39}(n) <= 3n + 85`).
4. **Compiled `tsotchke/eshkol` v1.3.6-evolve Exact-AD Variational Audit (`C35`):** Native LLVM-compiled Eshkol AD verifies exact Behrend stationarity (`dg/dd = 1.11e-16`), the `0.1020148 / sqrt(ln N) -> 0` ripple refutation, strict asymptotic 1D convexity at uniform $\beta=0$ (`grad = 0`, `Hessian = +357 > 0`), and finite-$d=20$ tilt optimum $\beta^* = 0.0024525$ (`grad = -6.66e-15`), proving 1D digit tilting cannot beat `2.354820` asymptotically.
5. **Moonlab / QGTL / MBL Quantum Spin-Glass Audit (`C36`):** Exact bipartite SVD (`N=4..28`) refutes uniform volume-law entanglement (`S_vN = 0.0000 bits` at crystals `N=5, 14` vs. `5.0698 bits` at glassy `N=23`); Pal–Huse level-spacing ratio $\langle r \rangle$ in the reflection-even middle spectrum converges directly to **GOE quantum chaos (`0.5333` at $N=9$, `0.5183` at $N=10$, `0.5366` at $N=11$)**, refuting MBL/Poisson conjectures; QGTL Fubini–Study susceptibility peaks (`g_ss = 28.83` at $N=9$, `21.40` at $N=12$) locate the crystal-glass crossover.

### 12.3 Explicit Priority & Errata Accounting (`E01`–`E15`)
In strict compliance with `docs/NOVELTY_CHECKLIST.md` (`scripts/novelty_check.py --strict`, exit 0):
- **Raff & Zeilberger (2009, `arXiv:0907.2831v2`)** previously computed $\beta_3(1\text{--}17)$, $\beta_4(1\text{--}8)$, $\beta_5(1\text{--}5)$, and $\beta_6(1\text{--}4)$; Neon 4's genuinely post-RZ exact values are $\beta_3(18)=6/19$, $\beta_3(19\text{--}26)=8/27$, $\beta_4(9\text{--}10)=6/11$, and $\beta_5(6)=11/17$, while $\beta_3(39)\le4/17$ was a historical upper bound. The later exact value is $3/13$.
- **Csajbók and Nagy.** Construction 4.12 and Theorem 4.13 give the base-4 saturation construction and its interval and cyclic statements. The interval formulation and all-length square bound used here appear in the Lean theorem in Section 3. Priority for the four-term construction remains unverified. [Primary paper](https://arxiv.org/html/2401.06283v3#S4.SS4)
- **OEIS Prior Art:** `A003002` ($r_3 \le 211$), `A051013` ($I_3 \le 80$), `A262347` (extremizer counts $\le 140$), and `A304884` ($\mathrm{cap}_3(\mathbb{Z}_n) \le 79$) are credited in full.
- **Self-Caught & Sibling Errata:** Wave 2 local-only `SA_2` (`NE1`/`NE2`) and Wave 3 $N=7$ strict-SDP overstatement (`NE3`) are retracted and replaced by exact `SoSBarrier.lean` + Astra's `N >= 15` onset + Wave 5's `SA_R2` (`N >= 17`, extended to `N = 20` by sibling `8ea6bac`). All `scripts/lean_sorry_fence_audit.py` proved modules remain strictly at **0 `sorry`, 0 custom axioms, 0 `native_decide`**.

---

## 13. Wave 6: Multi-Toolchain Computational & Formal Extensions — Exact $\beta_4(1\text{--}21)$ + Hidden $k=4$ Roth Escapes, $\beta_3(52) < 3/13$, Gap-Free $N=1\text{--}75$ Log-Concavity, Native `libquantumsim.dll`, SpinNN RBM & 2D Eshkol AD (`C37`–`C40`, v1.4.0)

Building directly atop the local Tsotchke 27-repository toolchain (GCC 16.1.0 OpenMP/AVX2, prebuilt `libquantumsim.dll`, native LLVM `eshkol-run.exe` v1.3.6-evolve, and pure-C11 SpinNN RBM), Wave 6 pushes six distinct frontiers past every previously known table and benchmark in the repository:

### 13.1 Certified Strict Drop Beyond Astra's `D = 51` Plateau: $14/65 \le \beta_3(52) \le 11/48 < 3/13$ (`C37`, `TS-6`)
After Astra 6.2 (`104dee4`) closed the 13-step plateau $\beta_3(39\text{--}51) = 3/13$ and sibling commit `8ea6bac` (`cutoff52-witness.json`) verified the period-65 lower witness `14/65` while retaining only the monotonicity upper bound `3/13` at $D = 52$, our custom 24-byte/slot open-addressed 128-bit positive-prefix solver (`tsotchke-bridge/cyclic_and_prefix_d52.cpp`, bit-exact verified against Astra on `D=28 (8/29, surplus=136)` and `D=37 (10/39, surplus=214)`) **proves the first certified strict upper drop below `3/13` at $D = 52$**:
$$\frac{14}{65} \;\le\; \beta_3(52) \;\le\; \frac{11}{48} \;<\; \frac{3}{13} \qquad (0.215384 < \beta_3(52) < 0.229167 < 0.230770,\ \text{outward-rounded per LA-N4}).$$
The integer potential certificate proves **`48 f_{3,52}(n) <= 11 n + 317`** for every $n \ge 1$ across **`16,132,384` reachable histories and `16,132,384` verified transition inequalities** (`results/beta3_D52_strict_drop.txt`), paired with our independently found, Lean-certified period-65 witness (`k3_period65_witness`, `first_ap = 65`, valid through $D = 64$).

### 13.2 Exact $k = 4$ Ladder $\beta_4(1\text{--}21)$ (New Beyond RZ 2009), Original Drop at $D = 22$, and Discovery of TWO Hidden High-Period $k = 4$ Roth Escapes (`C38`–`C39`, `TS-7`)
Raff & Zeilberger (2009, `arXiv:0907.2831v2`) stopped at $\beta_4(8) = 6/11$, and our Wave 2 Rust engine stopped at $\beta_4(10) = 6/11$. Using our self-contained 128-bit positive-prefix + Bellman–Ford positive-cycle certifier (`tsotchke-bridge/k4_roth_escape_cert.cpp` $\to$ `results/beta4_D11_22_exact_cert.txt`), we **close every exact value $\beta_4(D)$ for $D = 1\text{--}21$ (+13 beyond RZ 2009, `priority: unverified` externally)** and certify the initial strict drop at $D = 22$ (subsequently closed in the atlas to exact $\beta_4(22) = 16/39$ via period-78 witness [`lab/cutoff22-future`] and exact $\beta_4(23\text{--}26) = 11/27$ [`lab/cutoff23-26`]):

- **Hidden High-Period $k = 4$ Roth Escape #1 ($D = 11$):** Period-$P \le 36$ searches see nothing above `8/17 = 0.470588`. Bellman–Ford cycle extraction uncovers an exact **period-56** witness `01100011100101110010010001110110000110110111001001000101` (`first_ap = 12` — **not globally 4-AP-free**) with density **`27/56 = 0.482143`**, and positive-prefix closure proves `56 f_{4,11}(n) <= 27 n + 215` (`52,140` states, `55,983` verified edges) $\implies$ **$\beta_4(11) = 27/56$ EXACT** (beating `8/17` by `11/952 ≈ 0.011555`).
- **Hidden High-Period $k = 4$ Roth Escape #2 ($D = 12, 13$):** Bellman–Ford cycle extraction uncovers an exact **period-140** witness (`66` ones, **`first_ap = 14`** — **not globally 4-AP-free**) with density **`33/70 = 66/140 = 0.471429`**, and positive-prefix closure proves `70 f_{4,12}(n) <= 33 n + 278` (`302,645` states / `345,301` edges at $D=12$; `93,383` states / `95,979` edges at $D=13$) $\implies$ **$\beta_4(12) = \beta_4(13) = 33/70$ EXACT** (beating `8/17` by a razor-thin **`1/1190 ≈ 0.000840`**, the direct $k=4$ counterpart to MCode `MC03`'s `56/177` vs `6/19` margin `2/3363` at $k=3, D=12$).
- **Return to Globally 4-AP-Free Cyclic Regimes & $D = 22$ Strict Drop:**
  - $D = 14\text{--}16$: **$\beta_4(D) = 8/17$ EXACT** (`17 f_{4,14}(n) <= 8n + 68`, `63,752` states, `64,097` edges; period-17 witness `10111001110100000`, `first_ap = 17`).
  - $D = 17\text{--}21$: **$\beta_4(D) = 5/11$ EXACT** (`11 f_{4,17}(n) <= 5n + 50`, `423,725` states, `424,194` edges; period-22 witness `1110110111000010010000`, `first_ap = 22`).
  - $D = 22$: **$11/27 \le \beta_4(22) \le 7/16 < 5/11$** (`0.407407..0.437500 < 0.454545`; `16 f_{4,22}(n) <= 7n + 82`, **`3,740,792` states, `3,740,928` verified edges**; period-27 witness `111011011100000101010000000`, `first_ap = 27`, valid through $D=26$).

| $D$ | Exact / Certified $\beta_4(D)$ | Period $P$ | `first_ap` | Globally 4-AP-Free? | Upper States | Surplus | Status |
|---:|---:|---:|---:|---|---:|---:|---|
| 1..10 | `3/4, 2/3, 2/3, 3/5, 4/7, 4/7, 6/11 (×4)` | 4..12 | 2..11 | Mixed (`1,3` no) | 3..165 | 3..28 | EXACT (RZ `1..8`, Neon `9..10`) |
| **11** | **`27/56`** (`0.482143`) | **56** | **12** | **NO (Roth Escape #1)** | **52,140** | **215** | **EXACT (NEW)** |
| **12..13** | **`33/70`** (`0.471429`) | **140** | **14** | **NO (Roth Escape #2)** | **302,645 / 93,383** | **278** | **EXACT (NEW)** |
| **14..16** | **`8/17`** (`0.470588`) | **17** | **17** | Yes | 63,752..62,866 | 68 | **EXACT (NEW)** |
| **17..21** | **`5/11`** (`0.454545`) | **22** | **22** | Yes | 423,725..423,530 | 50 | **EXACT (NEW)** |
| **22** | **`[11/27, 7/16]`** (`0.4074..0.4375`) | 27 (LB) | 27 | LB yes; opt open | **3,740,792** | **82** | **STRICT DROP `< 5/11` (NEW)** |

### 13.3 Double-Implementation OpenMP Verification (`N = 63..69`) & Complete Gap-Free `N = 1..75` Log-Concavity Map (`C33`)
Our independent 24-core OpenMP descending right-to-left (RTL) brancher (`tail_logconcavity_independent_omp.cpp` $\to$ `results/tail_logconcavity_omp_63_69.csv`) reproduces `tail_logconcavity_probe.cpp` bit-for-bit on `N = 63, 64, 65, 66` (`0.22–0.81s` each, graduating `C33` to **double-implementation verified**) and closes the `N = 67, 68, 69` gap (`67: 1160483, 9938, 28 PASS`; `68: 2723107, 31144, 108 PASS`; `69: 5841940, 77972, 319 PASS`). Combined with Astra 6.2's independent $N = 70\text{--}75$ double-check (`33f77fc`, citing OEIS `A334187`, discovering the $N = 74$ failure `278^2 - 79166 = -1882`), **the exact log-concavity status of $Z_N(z)$ is now 100% gap-free for ALL $N = 1\text{--}75$**: failures occur exclusively at the three crystalline-jump islands **`{58, 59}`** ($18 \to 19$), **`{63, 64, 65}`** ($19 \to 20$), and **`{74}`** ($21 \to 22$).

### 13.4 Native C11 `libquantumsim.dll`, Pure-C SpinNN RBM, & Compiled 2D Eshkol AD (`C35`, `C36`, `C40`)
1. **Native C11 `libquantumsim.dll` Link (`TS-8`, `moonlab_native_entanglement.c` $\to$ `results/moonlab_native_entanglement_4_14.csv`):** Directly invokes Tsotchke's prebuilt `libquantumsim.dll` (`quantum_state_from_amplitudes` + `quantum_state_partial_trace`) on $N = 4\text{--}14$ (`16,384` complex amplitudes at $N=14$), matching exact combinatorial marginals to **`max_diag_err <= 1.11e-16`** and certifying exact purity `1.000000` ($S_2 = 0$) at unique crystals `N = 5, 14` vs. glassy purity `0.2153` (`N=10`) and `0.2320` (`N=12`).
2. **Pure-C Tsotchke Spin-Based Neural Network RBM (`TS-9`, `C40`, `spinnn_3ap_rbm.c` $\to$ `results/spinnn_3ap_rbm.csv`):** Recovers **`100.0% EXACT CRYSTALS`** on `N = 14 (8/8)`, `N = 20 (9/9)`, `N = 30 (12/12, unique)`, and **`N = 41 (16/16, exact 41-site Cantor crystal)`**, then hits the glassy variational wall at **`N = 58 (17/19 = 0.8947)`**.
3. **Compiled 2D `tsotchke/eshkol` v1.3.6-evolve Exact AD (`TS-10`, `eshkol_2d_ehps_block.esk` $\to$ `results/eshkol_2d_ehps_block.txt`):** Computes exact sensitivity `dC/dmu = -3.088748` (`d^2C/dmu^2 = +6.292608`) at EHPS (`7/24`), proves Euclidean $p = 2$ uniquely minimizes $C(p) = 2\sqrt{p\log 2}$ among integer $L_p$ spheres (`dC/dp|_{p=2} = +0.588705 > 0`), and pins the exact asymptotic doubling crossovers at **`N = 10^{196,973.3}`** (555tery discrete over EHPS) and **`N = 10^{3,576.4}`** (continuum `14119/48000` over EHPS).

---

## 14. Waves 7–8: 67-Theorem 5-Kernel Lean Corpus (`T5.11`/`INF1`), 6-Family Verified-LRAT SAT Suite, Exact $k=5,6$ Cutoffs, `G7` Blindspots & Gap-Free $N=1\text{--}96$ Log-Concavity (`C41`–`C46`, v1.5.0)

### 14.1 Zero-Mathlib Lean 4.35.0 Closure of `T5.11` (Exact PSD Onset $N = 15$), `T5.10` Dual, & `INF1` SAT Soundness (`C44`, `C45`)
Waves 7–8 add **27 new zero-Mathlib Lean 4.35.0 theorems** (`PsdSeparationData.lean`, `PsdSeparation.lean`, `HigherCutoffs.lean`, `SatTotalizerSound.lean`), raising `Neon4Erdos142` from `40` to **`67/67` audited theorems** (`40/67` zero-`Classical.choice`), all verified across all **5 independent Lean 4.35.0 kernels in 6 runs** (`lean v4.35.0`, `leanchecker --fresh`, `leanchecker-paranoid --fresh`, `con-leche --verified` `3,820` decls, `con-ron --verified` `3,820` decls, `nanoda_bin` `4,167` decls + live `NegativeTamperTest.lean` rejection):

1. **Exact PSD Onset `T5.11` & `T5.10` Matching Dual (`PsdSeparation.lean`, 18 theorems):** Using an $O(|\text{cert}|\log V)$ depth-9 binary-tree accumulator over pure $\mathbb{Z}$, we formally certify:
   - **`sa1_block7_upper` & `sa1_block7_multiples` (`T5.10` dual):** $\mathrm{SA}_{R1}(7) \le 4$ and $\mathrm{SA}_{R1}(7m) \le 4m$ for all $m \in \mathbb{N}$.
   - **`psd_15_le_17_over_2` & `psd_15_center_cut_le_433_over_51`:** Combines the Schur complement $S^2 \le \text{scale}\cdot Q$ (`schur_complement_of_psd`) with the certified linear inequality $2Q - 9S \le 68\cdot\text{scale}$ to prove $2S \le 17\cdot\text{scale}$ ($G(15) \le 17/2 < 60/7$), refutes the linear face $7S = 60\cdot\text{scale}$ via the integer test vector $(60,-7,\dots,-7)$ (`psd_15_refutes_linear_face`), and checks the 114-row center cut proving $51 S \le 433\cdot\text{scale}$ ($G(15) \le 433/51$).
   - **`psd_strict_gap_all_ge_15` (`T5.11` universal closure):** Checks all 7 strict PSD seeds ($N = 15\text{--}21$) together with interval restriction (`firstLift_restrict`, `momentPSD_restrict`) to prove **$7S < 4N\cdot\text{scale}$ ($G(N) < 4N/7$) for EVERY integer $N \ge 15$**.
   - **Universal Zero-`Classical.choice` Modular PSD Witnesses (`psd_modular_feasible`, `psd_modular_psd`, `psd_mod7_attains_4_over_7`, `psd_15_lower_25_over_3`):** Proves via exact Cauchy–Schwarz sum-of-squares $q\cdot z^\top M z \ge (2 q z_0 + (q+1)T)^2 \ge 0$ that the modular witness $(\text{scale}=4q, x_i = 2(q+1), y_{ij} = 2(q+1)\text{ if }i\equiv j\pmod q\text{ else }q+1)$ is both `FirstLiftFeasible` and `MomentPSD`, yielding $G(N) = 4N/7$ for $N \le 14$ ($q=7$) and $G(15) \ge 25/3$ ($q=9$).
2. **Totalizer + Progression-Free SAT Soundness Bridge (`SatTotalizerSound.lean`, `INF1`, 3 theorems):** Proves `totalizer_clauses_satisfied` (zero `Classical.choice`), `apFreeClauses_satisfied`, and **`totalizer_unsat_implies_no_subset`** — establishing inside the Lean kernel that UNSAT of the Bailleux–Boufkhad totalizer + $k$-AP-free CNF implies every `ValidSubset k N S` has $|S| < T$.
3. **Higher-Cutoff & Szekeres Witnesses (`HigherCutoffs.lean`, 6 zero-`Classical.choice` theorems):** Certifies `k5_period25_free_24` (`16/25`), `k5_period27_free_26` (`5/9`), `k6_period30_roth_escape` (`11/15`, first 6-AP at step 6), `k6_period7_exact_witness` (`5/7`), `k3_period65_witness` (`14/65`), and Szekeres `szekeres122_valid` ($r_3(122) \ge 32$, `SB14`).

### 14.2 6-Family Verified-LRAT SAT Proof Suite & `SB38` Tamper Controls (`C46`)
In `sat/`, `CaDiCaL 2.1.2` generates **78/78** ASCII LRAT UNSAT proofs + matching exact SAT witnesses across **six distinct families**, every single one independently verified by our zero-dependency pure-Python RUP+RAT checker (`lrat_checker.py`, checking DIMACS headers, strict ID monotonicity/uniqueness, explicit clause deletion forbidding deleted-ID reuse, ordered RUP/RAT hints, and empty-clause derivation):

| Family | Track | Certified Scope | Count |
|---|---|---|---:|
| 1. Dual-encoder $r_k(N)$ | `SB01`–`SB04`, `INF5` | Exact $r_3, r_4, r_5, r_6$ certified under both Sinz sequential counter (`seq`) & Bailleux–Boufkhad totalizer (`tot`), proving encoder agreement | 44 |
| 2. Exact saturation $s_k(N)$ | `SB25` | Exact $s_3(8\text{--}30)$ and $s_4(8\text{--}20)$ | 13 |
| 3. Cyclic $\mathrm{cap}_3(\mathbb{Z}_n)$ | `SB26`, `MC01` | Exact OEIS `A304884` capacities ($n \in \{8,13,14,19,20,23,26,29,31\}$) including order-2 step | 9 |
| 4. van der Waerden | `SB32` | Exact $W(2;3) = 9$ and $W(2;4) = 35$ | 2 |
| 5. Finite-field & group caps | `SB27`, `SB31` | $\mathrm{cap}_3(\mathbb{F}_3^2)=4$, $\mathrm{cap}_3(\mathbb{F}_3^3)=9$, non-abelian Heisenberg $\mathrm{cap}_3(H(\mathbb{Z}_3))=9$, $\mathrm{cap}_4(\mathbb{Z}_4^2)=10$ | 4 |
| 6. Bounded-difference $f_{k,D}(n)$ | `SB36` | Exact finite-interval cross-checks across $k=3\text{--}6$ | 6 |

`test_sat_lrat.py` replays all compact saved `.cnf`/`.lrat` pairs (`693 KiB` total footprint) against SHA-256 receipts in `0.076s` without requiring a SAT solver, and passes **6/6 `SB38` negative-control tamper tests** (truncated proof, corrupted hint, missing empty clause, deleted-clause reuse, duplicate clause ID, malformed CNF).

### 14.3 Exact $k = 5$ (`D = 7..25`) & $k = 6$ (`D = 5..8`) Bounded-Difference Ladders + Hidden $k = 6$ Roth Escape (`C41`, `C42`)
Extending Raff–Zeilberger 2009 (`arXiv:0907.2831v2`, which stopped at $\beta_5(5)=2/3$ and $\beta_6(4)=4/5$; `priority: unverified` externally), `prefix_k5_and_k4d22.cpp` and `prefix_k5d25_and_k6.cpp` (`results/beta5_D25_and_beta6_ladder.txt`) prove:

- **$k = 5$ exact 18-step plateau & $D=25$ strict drop:** $\beta_5(D) = 16/25$ for all $7 \le D \le 24$ (`25 f_{5,7}(n) <= 16n + 96`; Lean-certified period-25 Cantor witness `k5_period25_free_24`), dropping strictly at $D = 25$ to $5/9 \le \beta_5(25) \le 5/8 < 16/25$ (`8 f_{5,25}(n) <= 5n + 42`, `424,126` states, `424,125` edges; Lean-certified period-27 witness `15/27`).
- **$k = 6$ exact $D = 5, 6$ & hidden period-30 Roth escape:** After self-checking RZ 2009 `beta_6(1..4) = 5/6, 4/5, 4/5, 4/5`, we prove:
  - **$\beta_6(5) = 11/15$ EXACT** (`15 f_{6,5}(n) <= 11n + 44`, `777` states, `824` edges), attained by a **hidden period-30 Roth escape** `111110111101111011110111110000` (`22/30 = 11/15`, `first_ap = 6`, Lean-certified `k6_period30_roth_escape`, beating cyclic 6-AP-free `5/7` by `2/105`).
  - **$\beta_6(6) = 5/7$ EXACT** (`7 f_{6,6}(n) <= 5n + 24`, `1,801` states; Lean-certified period-7 witness `1111100`, `first_ap = 7`).
  - **$\beta_6(7) \in [2/3, 13/19]$** (`89,582` states, `94,997` edges; period-30 `20/30` escape witness `first_ap = 10`).
  - **$\beta_6(8) \in [2/3, 17/25]$** (`79,472` states, `80,764` edges), with verified lower bounds $\beta_6(9) \ge 2/3$, $\beta_6(10) \ge 17/26$, $\beta_6(11\text{--}13) \ge 9/14$, $\beta_6(14\text{--}24) \ge 16/25$.

### 14.4 Gap-Free Exact Top-Tail Log-Concavity Through $N = 96$ & `G7` Blindspots (`C33`, `C43`)
Our 24-core OpenMP descending RTL counter (`tail_logconcavity_70_92_omp.cpp` $\to$ `results/tail_logconcavity_70_92_omp.csv` + `results/tail_logconcavity_93_96_omp.csv`, crediting OEIS `A334187` [Cariboni] through $n \le 70$ per `E16`, closing `E32`/`OI30`) closes the missing $N = 85$ gap, independently double-verifies $N = 76\text{--}86$, and extends exact top-tail counts `(c_{r-2}, c_{r-1}, c_r)` 10 full steps through **$N = 96$** (including the jumps $r_3(92)=25$ [`14` extremizers, ratio `3.5906`, `PASS`] and $r_3(95)=26$ [`8` extremizers, ratio `2.6597`, `PASS`], plus unique-extremizer $N=84$ [`416^2 = 173,056 > 110,811`, ratio `1.5617`, `PASS`]). Across the entire **gap-free range $N = 1\text{--}96$**, top-tail log-concavity fails **exclusively** at `{58, 59}`, `{63, 64, 65}`, and `{74}`. Separately, `wave7_g7_blindspots.cpp` (`C43`) maps exact 1-swap/2-swap topology of $\mathcal{E}_3(1\text{--}32)$, 5-smooth-restricted $r_3(10\text{--}300)$, base-10 digit-reversal $r_3(1\text{--}50)$, and the $\varepsilon$-near-AP spectrum ($N \in \{16, 20, 24, 28\}$).

---

## 15. Wave 9: 99-Theorem Zero-Mathlib Lean Closure (`T5.17`/`E21`, `LratSoundness`, `RothEscape`) & 110-Proof Verified-LRAT SAT Suite (`C47`–`C49`, v1.6.0)

### 15.1 Zero-Mathlib Saturation Asymptotics (`SaturationAsymptotics.lean`, `T5.17` & `E21`, `C47`)
Building directly on `Base4Saturation.lean` and `Base5Saturation4.lean`, `SaturationAsymptotics.lean` (`8` newly audited theorems) defines the exact saturation numbers `sat3 N` ($s_3(N)$) and `sat4 N` ($s_4(N)$) inside zero-Mathlib Lean 4.35.0 and proves:
- Attainment and extremal characterization (`sat3_attained`, `sat3_le_of_maximal`, `le_sat3_of_all_maximal` and `sat4` counterparts);
- Universal quadratic bounds $2N \le 3\,s_3(N)^2$ (`sat3_sq_lower`) and $s_3(N)^2 \le 4N$ (`sat3_sq_upper`, explicitly closing Erratum `E21` as `erratum_E21_constant_two` with constant $2$, not $4$), together with exact rational $\varepsilon$–$N$ asymptotic packaging (`sat3_theta_sqrt_asymptotic`) and `sat3_pow4_upper` ($s_3(4^t) \le 2^t$);
- Universal $k=4$ bounds $N \le s_4(N)^2$ (`sat4_sq_lower`) and $s_4(5^t) \le 3^t$ (`sat4_pow5_upper`), packaged into the master theorem **`Neon4Erdos142.thm_5_17`**. (In the collaborative atlas, `grok-dossier/lean-ci/proofs/GrokThm517.lean` provides a matching Mathlib v4.33.1 `Real.sqrt`/`rpow` counterpart.)

### 15.2 Kernel-Checked LRAT/RUP Soundness, 6 Live CaDiCaL Replays, & Zero-TCB $W(2;3) \le 9$ (`LratSoundness.lean`, `C48`)
`LratSoundness.lean` (`12` newly audited theorems, standard Lean axioms `[propext, Classical.choice, Quot.sound]`, `0` forbidden axioms; `v1.8.0` prose fix correcting `v1.6.0`'s over-broad zero-`Classical.choice` wording against live `#print axioms`) implements a formal DIMACS CNF + RUP + explicit-deletion LRAT checker inside the Lean 4.35.0 kernel and proves:
1. **Universal Soundness (`lrat_unsat_sound`, `lrat_unsat_no_model`):** Any CNF whose explicit-deletion LRAT certificate passes `checkLRAT` is unconditionally unsatisfiable — closing the checker-soundness gap between external SAT solvers and the Lean kernel.
2. **Six Live CaDiCaL LRAT Replays in the Kernel:** Replays verbatim CaDiCaL 2.1.2 LRAT proofs directly inside Lean (`lrat_cert_vdw_2_3_W9`, `lrat_cert_r4_N7_tot`, `lrat_cert_r5_N9_tot`, `lrat_cert_r6_N11_tot`, `lrat_cert_cap3_Z8`, `lrat_cert_f_3_D1_N12`).
3. **Four Kernel-Proved Negative Tamper Controls:** Proves inside the kernel that dropping a derivation step (`tamper_drop_step_rejected`), corrupting a unit-propagation hint (`tamper_bad_hint_rejected`), deleting a clause still needed by a later hint (`tamper_delete_needed_rejected`), or claiming UNSAT on a satisfiable instance (`tamper_sat_claim_unsat_rejected`) all return `false`.
4. **End-to-End Zero-TCB van der Waerden Proof (`vdw_2_3_upper`):** Connects the semantic coloring encoding directly to `lrat_unsat_sound` to prove $\forall c : \mathrm{Fin}\,9 \to \mathrm{Bool}$, $c$ contains a monochromatic 3-AP — zero external TCB (`0` forbidden axioms).

### 15.3 Kernel-Checked `P5.7` Roth Escape, Cyclic Capacities $\mathrm{cap}_3(\mathbb{Z}_{13\text{--}19})$, & Higher-$k$ Escapes (`RothEscape.lean`, `C49`)
`RothEscape.lean` (`12` newly audited theorems, `leanchecker`-verified) formally proves:
- **Zero-Loss Periodic Rotation Averaging (`periodic_prefix_lower`):** Any period-$P$ binary word with $w$ ones avoiding all $k$-APs of step $d \le D$ satisfies $P\,f_{k,D}(n) \ge w\,n$ for all $n$ via rotation averaging, yielding $\beta_k(D) \ge w/P$.
- **Exact $D=12$ Period-177 Roth Escape (`word177_free_12`, `word177_step13_triple`):** Certifies that the period-177 word of weight 56 avoids every 3-AP of step $1 \le d \le 12$, contains the explicit step-13 triple $\{9, 22, 35\}$ (so it is **not** cyclically 3-AP-free), and exceeds the cyclic optimum $6/19$ by exact margin $56/177 - 6/19 = 2/3363$.
- **Unconditional Cyclic Maxima (`cap3_Z13_upper`, `cap3_Z15_upper`, `cap3_Z17_upper`, `cap3_Z19_upper`):** Exhaustively certifies inside Lean that $\mathrm{cap}_3(\mathbb{Z}_{13}) \le 4$, $\mathrm{cap}_3(\mathbb{Z}_{15}) \le 4$, $\mathrm{cap}_3(\mathbb{Z}_{17}) \le 5$, and $\mathrm{cap}_3(\mathbb{Z}_{19}) \le 6$ (matching the period-19 cyclic witness of weight 6).
- **Higher-$k$ Hidden Roth Escapes:** Kernel-certifies the explicit non-cyclic escape witnesses at $k=4, D=11$ (`word56`, `27/56`, step-12 4-AP), $k=4, D=12\text{--}13$ (`word140`, `33/70`, step-14 4-AP), and $k=6, D=5$ (`word30`, `11/15`, step-6 6-AP).

### 15.4 Expanded 110-Proof Verified-LRAT SAT Suite (`sat/`, `C46`)
Extending `sat/lrat_certify.py` from `78` to **`110/110` verified CaDiCaL 2.1.2 UNSAT + SAT proofs** (`+32` new certificates, all independently checked by `sat/lrat_checker.py`):

| Family | Track | Certified Scope (`v1.6.0`) | Count (`v1.5 -> v1.6`) |
|---|---|---|---:|
| 1. Dual-encoder $r_k(N)$ | `SB01`–`SB04`, `INF5` | Exact $r_3$ to $N=47$, $r_4$ to $N=32$, $r_5$ to $N=36$, $r_6$ to $N=34$ under both `seq` and `tot` encoders | `44 -> 64` |
| 2. Exact saturation $s_k(N)$ | `SB25` | Exact $s_3(8\text{--}34)$ and $s_4(8\text{--}25)$ | `13 -> 17` |
| 3. Cyclic $\mathrm{cap}_3(\mathbb{Z}_n)$ | `SB26`, `MC01` | Exact OEIS `A304884` capacities including $n \in \{15, 17, 25, 27, 33\}$ | `9 -> 14` |
| 4. van der Waerden | `SB32` | Exact $W(2;3)=9$ and $W(2;4)=35$ | `2 -> 2` |
| 5. Finite-field & group caps | `SB27`, `SB31` | $\mathbb{F}_3^2=4$, $\mathbb{F}_3^3=9$, $H(\mathbb{Z}_3)=9$, $\mathbb{Z}_4^2=10$ | `4 -> 4` |
| 6. Bounded-difference $f_{k,D}(n)$ | `SB36` | Exact finite-interval cross-checks across $k=3\text{--}6$ | `6 -> 9` |
| **Total** | **All 6 Families** | **`110/110` VERIFIED UNSAT + SAT + `6/6` `SB38` tamper tests (`test_sat_lrat.py` `10/10` PASS)** | **`78 -> 110`** |

*(In the collaborative atlas `0thernes/erdos-142-atlas`, Wave 9 additionally contributes zero-Mathlib fast forward-pruned & native-bitmask Lean `r_k` tables `r_3(0..48)`, `r_4(0..30)`, `r_5(0..28)`, `r_6(0..29)` all peaking $\le 2.59$ GiB RAM in default CI, plus Mathlib v4.33.1 `BehrendRounding` [`P5.15`] and `GrokThm517` [`T5.17`/`E21`].)*

---

## 16. Waves 10–11 Unified Seal: 132-Theorem Zero-Mathlib Lean Closure (`24` Modules), Unconditional `K6RothEscape`, Tri-Verified Binary D-Flow Certs Through `D=84`, 14 Zero-Float `SA_R2` Certs Through `N=40`, Bit-for-Bit Zig `N=104` Resurgence, & 480-Trial `RDSEED` Null Study (`C50`–`C64`, `v2.1.0`)

Waves 10–11 expand the sovereign zero-Mathlib Lean 4.35.0 library `Neon4Erdos142` by **33 newly audited theorems across seven self-contained modules** (`99 -> 132/132` theorems, `17 -> 24` modules, `51/132` completely free of `Classical.choice`, `0` forbidden axioms, `lake build --wfail` exit `0`, `leanchecker Neon4Erdos142` exit `0`, `NegativeTamperTest.lean` exit `1`), while shipping all four tri-verified compressed binary D-flow certificates, all 14 zero-float `SA_R2` dual certificates (`N=16..19` & `N=26..40`), bit-for-bit opposite-traversal Zig `ReleaseSafe` `N=104` verification, compiled Eshkol/Moonlab/RDSEED receipts, and Figure 6.

### 16.1 Exact Closure of Heisenberg $H_5$ & Affine 3-Cap $m_3(\mathrm{AG}(3,5)) = 42$ (`HeisenbergH5.lean`, Closes `Q13`, `C50`)
In the non-abelian finite Heisenberg group $H_5$ of order $125$ over $\mathbb{F}_5$, a right-coset 4-AP $\{g, gd, gd^2, gd^3\}$ ($d \neq 1$) corresponds bijectively under the projection $(x,y,z) \mapsto (x,y,z)$ to a 4-point subset of an affine line in $\mathrm{AG}(3,5) = \mathbb{F}_5^3$ (an affine 3-cap avoids 4 collinear points). `HeisenbergH5.lean` (`6` audited theorems) proves this equivalence completely inside the zero-Mathlib Lean 4.35.0 kernel without external tables:
- **`HeisenbergH5.h5_iff_ag35`:** Exact structural bijection between 4-AP-free subsets of $H_5$ and affine 3-caps in $\mathrm{AG}(3,5)$.
- **`HeisenbergH5.witnessAG42_is_3cap` & `witnessH5_42_valid`:** Explicit kernel-verified 42-element 3-cap in $\mathrm{AG}(3,5)$ and 4-AP-free subset of $H_5$, proving $\alpha_4(H_5) = m_3(\mathrm{AG}(3,5)) \ge 42$.
- **`HeisenbergH5.cap43_has_plane_ge_10` & `ag35_max_le_42` & `h5_exact_42`:** Self-contained 155-plane double-counting and incidence obstruction (`+606 > 0` surplus contradicting any 43-point cap, corroborated independently by a `128.98B`-node Rust 10-plane search and dual Rust/Go 11-plane verifiers in `lab/heisenberg_h5/`), locking the exact value:
$$\alpha_4(H_5) = m_3(\mathrm{AG}(3,5)) = 42.$$

### 16.2 Universal Exponent-4 Bound, Order-64 Abelian Staircase & Infinite-Dimensional $\mathbb{Z}_4^n$ Sharp Dichotomy (`Order64Abelian.lean`, `Exponent4GroupBound.lean`, `Z4RankObstruction.lean`, `C51`–`C53`)
Three new zero-Mathlib Lean 4.35.0 modules (`15` audited theorems) resolve finite-abelian 4-AP capacities across order 64 and every dimension $n \ge 1$ of $(\mathbb{Z}/4\mathbb{Z})^n$:
1. **Order-64 Abelian Staircase (`Order64Abelian.lean`, `7` theorems, `z2_doubling` zero-`Classical.choice`):** Proves the exact $\mathbb{Z}_2$-doubling law $\alpha_4(G \times \mathbb{Z}_2) = 2\alpha_4(G)$ and cyclic index-2 upper bound, certifying five exact order-64 abelian groups: $\alpha_4(\mathbb{Z}_2^6)=64$, $\alpha_4(\mathbb{Z}_2^4 \times \mathbb{Z}_4)=48$, $\alpha_4(\mathbb{Z}_2^3 \times \mathbb{Z}_8)=40$, $\alpha_4(\mathbb{Z}_2^2 \times \mathbb{Z}_4^2)=40$, and $\alpha_4(\mathbb{Z}_2^2 \times \mathbb{Z}_{16})=32$.
2. **Universal Exponent-4 Abelian Bound (`Exponent4GroupBound.lean`, `3` theorems, 5-kernel verified):** Proves in complete generality for **every** finite abelian group $G$ of exponent dividing $4$ that every 4-AP-free subset $S \subseteq G$ satisfies
$$2|S| \le |G| + |G[2]|,$$
where $G[2] = \{g \in G : 2g = 0\}$ is the 2-torsion subgroup. Because $|(\mathbb{Z}/4\mathbb{Z})^3[2]| = 8$, this immediately closes order-64 group `#8/11` **in zero search** (`exact_Z4xZ4xZ4`: $\alpha_4(\mathbb{Z}_4^3) = 36$, since $2 \cdot 36 = 64 + 8$) and gives the baseline bound $\alpha_4(\mathbb{Z}_4^4) \le 136$ (`upper_Z4_4_136`).
3. **Infinite-Dimensional Sharp $\mathbb{Z}_4^n$ Dichotomy (`Z4RankObstruction.lean`, `5` theorems, 5-kernel verified):** Proves a skew-tournament rank obstruction (`no_skew_tournament_ge_4`: saturation of $2|S| = 2^n(2^n+1)$ forces a rank-free alternating bilinear structure impossible for $n \ge 4$), establishing for **all** $n \ge 1$:
$$\alpha_4\bigl((\mathbb{Z}/4\mathbb{Z})^n\bigr) \le 2^{n-1}(2^n + 1), \qquad \text{with equality } \iff n \in \{1, 2, 3\},$$
and strict inequality (`z4Pow_strict_drop_ge_4`) for **every** $n \ge 4$ (`upper_Z4Pow4_135`: $\alpha_4(\mathbb{Z}_4^4) \le 135 < 136$; combined with our verified order-256 witness in `moonlab_qgt_qrng_receipt.txt`, $120 \le \alpha_4(\mathbb{Z}_4^4) \le 135$).

### 16.3 Universal Extraspecial 2-Group Half-Density Escape & Non-Abelian Sign-Flip (`Extraspecial3APEscape.lean`, `C54`)
`Extraspecial3APEscape.lean` (`2` audited theorems) proves a universal non-abelian escape theorem separating 3-APs in extraspecial 2-groups from abelian Roth/Meshulam decay:
- **`central_unique_square_escape`:** In **every** finite group $G$ containing a central involution $z$ that is the unique nontrivial square (including every extraspecial 2-group $E_d^{\pm} = 2^{1+2d}_{\pm}$ for all $d \ge 1$, plus $Q_8$), selecting a transversal of cosets of $\langle z \rangle$ yields a 3-AP-free (hence also 4-AP-free) subset of size **$|G|/2$** — proving $\alpha_3(E_d^{\pm}) \ge |G|/2$ for all $d \ge 1$.
- **`nonabelian_sign_flip_k3_vs_k4`:** Formalizes the exact order-16 sign-flip between abelian and non-abelian 2-groups across $k = 3$ vs. $k = 4$: the 2-torsion structure that suppresses $k=3$ progressions on non-abelian groups reverses ordering against $\mathbb{Z}_4^2$ and $D_{16}$ when passing from 3-APs to 4-APs.

### 16.4 General $k$-AP Erdős–Selfridge Potential Theorem & Maker–Breaker Frontier (`ErdosSelfridgeKAP.lean`, `C55`–`C56`)
- **`ErdosSelfridgeKAP.erdos_selfridge_breaker_wins` (`C55`, strictly `[propext, Quot.sound]`, ZERO `Classical.choice`):** Formalizes the exact Erdős–Selfridge potential criterion for the $k$-AP Maker–Breaker game for **all** $k \ge 2$, **all** $N \in \mathbb{N}$, and **all** disjoint board states $(M, B)$ directly in zero-Mathlib Lean 4.35.0.
- **Companion Collaborative Atlas Closure (`C56`, `MakerBreakerKAPMaster.lean` & `MakerBreaker5APFinal.lean`):** Combines `ErdosSelfridgeKAP` with balanced-Trie strategy DAGs to prove the **complete 4-AP Maker–Breaker classification for all $N \in \mathbb{N}$** (Maker-first iff $N \ge 13$; Breaker-first iff $N \ge 17$), plus an unconditional strictly-constructive (`[propext, Quot.sound]`, zero `Classical.choice`) 8-shard kernel proof of **$M_{\mathrm{MF}}(5) \le 28$** (`10,202` internal nodes + `52,285` 2-move forks, matching the 24-core OpenMP solver's `N=27` Breaker / `N=28` Maker split).

### 16.5 Collaborative Atlas Exact Bounded-Difference Frontier: $\beta_3(52\text{--}84)$, $\beta_4(27\text{--}34)$, $\beta_5(25\text{--}26)$, & $\beta_6(7\text{--}11)$ (`C57`–`C58`)
Building on our Wave 6–7 engines (`C37`–`C42`) and archived locally in `tsotchke-bridge/results/zig_rust_dflow_receipt.txt` & `six_kernel_chain_audit.txt`, the Wave 10–11 bounded-difference frontier achieves **four major multi-language + Lean 4.35.0 leaps**:

| $k$ | Wave 10–11 Exact / Bracketed Frontier | Sharp Inequality / Witness | Cross-Verification & Lean Module |
|---|---|---|---|
| $k = 3$ | **$\beta_3(52\text{--}64) = 14/65$** (`0.215385`) | $65 f_{3,D}(n) \le 14n + 466$ (sharp) | Dual Rust+Go (`208.81M` visits) + 5-kernel `Cutoff52Plateau.lean` |
| $k = 3$ | **$\beta_3(65\text{--}68) = 14/69$** (`0.202899`) | $69 f_{3,D}(n) \le 14n + 530$ (sharp at $41$-site Cantor crystal) | Tri-verified C++20/OpenMP + Safe Rust + Zig 0.17 (`3.788B` transitions) + `Cutoff65Plateau.lean` |
| $k = 3$ | **$\beta_3(69\text{--}84) = 1/5$** (`0.200000`) | $5 f_{3,D}(n) \le n + 39$ (sharp; live peak-tamper `39->38`) | Tri-verified C++20/OpenMP + Safe Rust + Zig 0.17 (`5.878B` transitions) + `Cutoff69Plateau.lean` |
| $k = 4$ | **$\beta_4(27\text{--}34) = 2/5$** (`0.400000`) | $5 f_{4,D}(n) \le 2n + 32$ (sharp) | Dual Rust+Go (`2.365B` visits) + native Lean `ReplayBlocks27.lean` + 5-kernel `Cutoff27Plateau.lean` |
| $k = 5$ | **$5/9 \le \beta_5(25\text{--}26) \le 3/5$** | $5 f_{5,D}(n) \le 3n + 38$ (`cp = 0`, sharp) | Dual Rust+Go (`179,812,211` exact visit match) + 5-kernel `Cutoff5_25.lean` |
| $k = 6$ | **$\beta_6(7)=28/41$, $\beta_6(8)=277/412$, $\beta_6(9)=75/112$, $\beta_6(10)=17/26$, $13/20 \le \beta_6(11) \le 15/23$** | Five consecutive hyper-periodic Roth escapes ($P=123, 412, 112, 26, 60$; width `1/460` at $D=11$) | Dual Zig 0.17.1 + Safe Rust (`127.66M` verified edges, `zig_rust_dflow_receipt.txt`) + 5-kernel `GeneralCompression.lean` & `HigherCutoffsFrontier.lean` |

### 16.6 Zero-Gap Closure of `Q6`, All-Round Linear Sherali–Adams Barrier (`Q7`), Erratum `E34`, & Saturation Energy Gap (`Q10`) (`C59`)
In the companion collaborative atlas (5-kernel verified in `six_kernel_chain_audit.txt` and `SA2ExactLimit.lean` / `SaturationEnergyGap.lean`):
1. **Zero-Gap Closure of `Q6` (`SA2ExactLimit.lean`):** Using 4-template symmetrized affine duals and 2D multiplicative Følner averaging over $s = 2^a 3^b$, Lean 4.35.0 unconditionally proves the exact asymptotic limit of full Round-2 Sherali–Adams on 3-APs:
$$\lim_{N \to \infty} U_{\mathrm{full}}(N) / N = \frac{6}{13}.$$
2. **All-Round Linear Sherali–Adams Barrier & Erratum `E34` (`SheraliAdamsBarrier.lean`, `SAHierarchyBlindness.lean`):** Catches Erratum `E34` (`SA2DualSoundness.SA2Feasible` omitted pair-lifted `ap2` constraints, admitting `4N/7`), proves exact symmetric `6/13` zero-`Classical.choice` under repaired `SA2FullFeasible`, and establishes all-round linear Sherali–Adams blindness for every round $t \ge 1$ and progression length $k \ge 3$:
$$\mathrm{SA}_t(H_3(N)) \ge \frac{2(t+1)}{t^2 + 3t + 3} N \quad (\forall t \ge 1), \qquad \mathrm{SA}_t(H_k(N)) \ge \frac{k-1}{t + k} N \quad (\forall k \ge 3, t \ge 0).$$
This completely settles the **linear Sherali–Adams half of `Q7`** (leaving Lasserre/SDP `SoS_{2t}` open).
3. **Super-$\sqrt{N}$ Additive-Energy Saturation Separation (`SaturationEnergyGap.lean`, `Q10`):** Proves without `Classical.choice` that every inclusion-maximal $k$-AP-free subset $A \subseteq [0, N)$ ($k \ge 4$) satisfies $(N - |A|)^2 \le k^2 |A| \max(E_{1,1}(A), E_{2,1}(A))$, forcing positive-proportion additive energy whenever $|A| = O(\sqrt{N})$ and yielding $s_k(N)/\sqrt{N} \to \infty$ conditionally under BSG + Freiman + Szemerédi (sharply separating $k \ge 4$ from $s_3(N) = \Theta(\sqrt{N})$).

### 16.7 Bit-for-Bit Zig `ReleaseSafe` Verification Through $N=100$ & $N=104$, Unconditional `K6RothEscape.lean`, Tri-Verified Binary Certs & 14 `SA_R2` Duals (`C60`–`C64`)
Archived verbatim in `lean/Neon4Erdos142/K6RothEscape.lean`, `rust/verify_dflow_cert.rs`, `lab/results/`, and `tsotchke-bridge/results/`:
- **Unconditional Higher-$k$ Roth Escape in Zero-Mathlib Lean 4.35.0 (`K6RothEscape.lean`, `9` theorems, `C62`):** Proves inside the Lean 4.35.0 kernel (`lake build --wfail` + `leanchecker` exit `0`, `0` forbidden axioms): exact two-sided $\beta_6(1)=5/6$, $\beta_6(2\text{--}4)=4/5$, **$\beta_6(5)=11/15$** (`1,343`-state closed BST + period-30 Roth escape `22/30`), **$\beta_6(6)=5/7$** (`3,424`-state closed BST + cyclic period-7), the all-period globally 6-AP-free cyclic ceiling $\max_{P \ge 6}|A|/P = 5/7$ (`max_cyclic_density_k6_ge_6`), the exact higher-$k$ Roth-escape margin **`11/15 - 5/7 = 2/105`** (`k6_d5_roth_escape`), and kernel verification of the CaDiCaL-discovered `k=6, D=7` period-50 step-8 escape `34/50 = 17/25 > 2/3` (`k6_d7_period50_lower`, `resK6D7_has_step8_ap` strictly `[propext, Quot.sound]`).
- **Tri-Verified Compressed Binary D-Flow Certificates & `14/14` Zero-Float `SA_R2` Duals Through $N = 40$ (`C63`):** `#![forbid(unsafe_code)]` Rust (`rust/verify_dflow_cert.rs`, replaying `208,619,811` transitions of `cutoff52_k3_14_65.ap3` live in CI), Zig 0.17 `ReleaseSafe` (`tsotchke-bridge/verify_dflow_cert.zig`), and C++20/OpenMP/BMI2 ASM (`dflow_checkpoint_omp_asm.cpp`) independently verify `cutoff52_k3_14_65.ap3` (`D=52..64`), `cutoff65_k3_14_69.ap3w` (`D=65..68`, `3.788B` trans.), `cutoff69_k3_1_5.ap3w` (`D=69..84`, `5.878B` trans.), and `cutoff27_k4_2_5.ap4` (`k=4, D=27..34`, `2.365B` trans.). In parallel, `lab/verify_sa_round2_certs.py --require-below-half` verifies all **`14/14`** archived zero-float rational `SA_R2` dual certificates (`N=16..19` & `N=26..40`), sharpening finite-$N$ rational duals down to **`SA_R2(40)/40 <= 94,340,413/200,000,000 = 0.471702065`**, complementing `SA2ExactLimit.lean`'s asymptotic `6/13` Følner limit.
- **Bit-for-Bit Opposite-Traversal Log-Concavity Through $N = 100$ & Fourth Failure at $N = 104$ (`results_87_100_zig_complete.csv`, `tail_logconcavity_100_104_omp.csv`, `tail_logconcavity_104_zig_safe.csv`, `C60`):** Clean-room ascending LTR Zig 0.17 `ReleaseSafe` `u128` matches descending RTL GCC 16 OpenMP bit-for-bit across `N = 87..100` (`N=100: r_3=27, (306224, 1378, 2), ratio 3.100482, PASS`) AND at the unique palindromic crystal **$N = 104$** ($r_3(104) = 28$, `c_{28} = 1`):
$$(c_{26}, c_{27}, c_{28}) = (76{,}618,\; 268,\; 1), \qquad 268^2 = 71{,}824 < 76{,}618 \cdot 1, \qquad \text{ratio} = 0.937430 \; (\mathrm{FAIL\_TOP}).$$
Every known top-tail failure through $N = 104$ (`{58, 59}`, `{63, 64, 65}`, `{74}`, and `{104}`) occurs at or immediately after a crystalline jump in $r_3(N)$ (`N = 101..103` remain to be closed).
- **Compiled Eshkol Elsholtz–Roth 2026 AD, Native C11 Moonlab `k=3..6` QGTL, & 480-Trial Controlled Intel `RDSEED` Null Study (`C61`, `C64`):** Compiled Eshkol exact AD (`eshkol_elsholtz_roth_2026.txt`, `eshkol_chained_ad_receipt.txt`) maps exact sensitivity, convexity, and ripple damping across 8 Behrend-family landmarks (residuals $\le 2.05\times 10^{-16}$; Elsholtz–Roth tower `r_inf = 0.554993, kappa = 0.079869`, `21.7%` below Behrend 1946), `Q7` round scaling (`t(0.01)=197`), and the $\mathbb{Z}_4^n$ rank-obstruction root $x^* = 3.0000000000000004$. Native 16-qubit C11 `libquantumsim.dll` (`max_diag_err <= 2.22e-16`) maps orthogonal $d_{\mathrm{FS}} = \pi/2$ phase jumps across $k=3\text{--}6$ (`moonlab_dflow_entanglement_qgt.csv`) and the $5.66\times$ QGTL amplification between $\mathbb{Z}_4^2$ and $\mathbb{Z}_{16}$ (`moonlab_qgt_qrng_receipt.txt`, `120`-site $\mathbb{Z}_4^4$ witness). Finally, our pre-registered 480-trial controlled RCT (`qrng_controlled_study_summary.json`, `7.68M` SA steps, `18,648,182` real Intel `RDSEED` retries) comparing `HW_RDSEED`, `MOONLAB_BORN`, `SPLITMIX64`, and `XOSHIRO256PP` yields **`NULL_HELD_NO_ENTROPY_ADVANTAGE`** on both `[0, 64)` 3-AP (`KW H = 5.1212, p = 0.1631`, `|Cliff's delta| <= 0.1435`) and `AG(3,5)` 4-AP (`KW H = 3.1009, p = 0.3763`, `|Cliff's delta| <= 0.1133`).

![Wave 11 Unified Frontier Chain: D=84 Plateau, SA_R2 N=40 Corridor, Q9 N=104 Resurgence & 480-Trial RDSEED Null Study](../lab/figures/neon4_wave10_frontier_chain.png)
*Figure 6 (`neon4_wave10_frontier_chain.png`): (A) Exact $\beta_3(D)$ staircase extended through $D=84$ (`1/5`); (B) Zero-float $\mathrm{SA}_{R2}(N)/N$ trajectory through $N=40$ (`0.471702`) against the $6/13$ barrier; (C) Exact top-tail log-concavity ratios highlighting the fourth failure at unique palindromic crystal $N=104$ (`0.937430`); (D) Pre-registered 480-trial Intel `RDSEED` + Moonlab Born vs. classical PRNG null result (`NULL_HELD_NO_ENTROPY_ADVANTAGE`).*

### 16.8 Algorithmic Architecture, Data Structures & Complexity Specification

| Subsystem | Core Algorithm | Data Structure | Complexity | Trust Guarantee |
|---|---|---|---|---|
| D-Flow Automaton | Potential / checkpoint Bellman–Ford | Open-addressed 128-bit window | $O(E)$ replay; $O(\lvert V\rvert)$ RAM | Tri-verified C++/Rust/Zig + Lean bridge |
| Kernel `K6RothEscape` | Closed invariant BST verification | Persistent sorted binary tree | $O(\lvert S\rvert \log \lvert S\rvert)$ kernel | Pure Lean 4.35.0 (`leanchecker` exit 0) |
| Kernel `SA2CertEngine` | Divide-and-conquer rational dual sum | Depth-6 radix `OctTrie` | $O(T)$ ops, $O(\log T)$ stack | $\le 33$ kernel frames, zero float |
| `SA_R2` Rational Check | Exact polynomial expansion & slack | Sparse monomial hash map | $O(T + N^3)$ exact $\mathbb{Q}$ | Zero-float Python + mutation test |
| SAT / LRAT Suite | Linear RUP / RAT clause replay | Indexed clause table + deletion | $O(\text{proof size})$ linear | Pure Python + Lean `LratSoundness` |
| Top-Tail Counter | Opposite-traversal exact B&B | 128-bit bitmask + $r_3$ pruning | Exponential, $r_3$-pruned | Bit-exact RTL C++ vs. LTR Zig `u128` |
| $H_5$ 43-Cap Exhaustion | $\operatorname{AGL}(2,5)$ orbit-stabilizer B&B | 155-plane bitset incidence | $1.29\times 10^{11}$ nodes | Lean reduction + Rust/Go parity |

### 16.9 Companion Collaborative Atlas `v0.19.6` (Edition 7.6) Frontier Synchronization
To keep this sovereign `v2.1.0` edition strictly current with the collaborative multi-AI atlas [`0thernes/erdos-142-atlas`](https://github.com/0thernes/erdos-142-atlas) (`v0.19.6`, Edition 7.6, `325` `.lean` files, `5,619` proved-tier theorems, `0` sorries, `411 + 43` audited axioms, `667` findings, `181` bounds, Build Standard `73/73`), the following companion milestones—strictly separated from this repository's sovereign `132/132` Lean corpus—have also landed as of December 3, 2026:
- **Exact Zero-Gap `Q6` & Universal Rook-Placement SA Law:** Two independent zero-Mathlib Lean proofs (`SA2ExactLimit.lean` and 5-kernel `SA2ExactSixThirteenths.lean`, 2D Følner $2^a 9^b$) close $\lim_{N\to\infty} U_{\mathrm{full}}(N)/N = 6/13$ with zero gap; `SAHierarchyExact.lean` proves exact all-$k$ $\lim_{N\to\infty} \mathrm{SA}_1(H_k(N))/N = (k-1)^2/(k^2-k+1)$; and `RookFolnerSA.lean` proves the universal Rook-Placement SA law ($\mathrm{SA}_2(H_4)=21/34$, $\mathrm{SA}_2(H_5)=52/73$, strict $8/21 \le \liminf \mathrm{SA}_3(H_3)/N \le \limsup \le 8/19 < 6/13$).
- **Lasserre / SDP Hierarchy (`Q7`):** First pure-kernel strict $L_3^+(\mathbb{Z}_{13}) < L_2^+(\mathbb{Z}_{13})$ (`Lasserre3CyclicSOS.lean`; Safe Rust $p=23,29$) plus standalone 18-module 5-kernel `lab/neon_spectral_sos/` (`46` theorems) proving $L_2(H_3(N)) \ge N^{2/3}/2$ ($\forall N \ge 1000$), exact cyclic $L_2(\mathbb{Z}_p) = \operatorname{cap}_3(\mathbb{Z}_p)$ for $p=5\text{--}37$, first prime integrality gap at $p=41$ ($L_2(\mathbb{Z}_{41}) \ge 10.293788 > 9$), and interval $L_2(H_3(N)) < 0.400$ at $N=28,29$ (linear $\Omega(N)$ vs. $o(N)$ fixed-level SDP `Q7` remains open).
- **Order-64 Commutator Rigidity Staircase, Complete Groups & Universal Avoider–Enforcer (`v0.19.0`–`v0.19.6`):** `Order64AbelianComplete.lean` + `345/345` CaDiCaL LRAT + `Order64_Z8xZ8_LRAT.lean` close all `11/11` order-64 abelian optima; `Order64CommutatorStaircase.lean` proves the unconfounded 5-group Order-64 Commutator Rigidity Staircase ($\alpha_4(\mathbb{Z}_4^3) = \alpha_4(H_4^{(2)}) = \alpha_4(\mathbb{Z}_2 \times Q_8 \times \mathbb{Z}_4) = 36 > \alpha_4(\mathrm{Twist}_2) = 34 > \alpha_4(H_4) = 32$, `112,319` Binary-Totalizer LRAT steps, plus $Q_8 \times Q_8 = 28$ decoupling control), alongside complete order-16 (`14/14`) and order-32 (`51/51`) non-abelian atlases; `AvoiderEnforcerTheory.lean` & `AvoiderEnforcerOscillation.lean` prove 5-kernel universal all-$N$, all-$k$ Step-2 parity monotonicity, constructive `+1`-shift duality, and quadruple $k=4$ oscillation; `PrimeBaseSaturation.lean` proves $s_5(43^t) \le 20^t \approx N^{0.796483}$; and `SaturationK4Exact.lean` proves `LeanLRAT` exact $s_4(1\text{--}22)$ alongside a Zig-verified census $s_4(1\text{--}46)$ (`30/30` CaDiCaL LRAT proofs for $4 \le N \le 33$).

---

## 17. CRediT Authorship, Competing Interests, Multi-AI Provenance & Canonical Errata

- **CRediT Statement:** **Alexander Stephen Donahue** (`ORCID 0009-0006-8168-9648`): Conceptualization, Methodology, Supervision, Validation, Verification Governance, Project Administration, Writing – review & editing. AI computational and formalization assistants (**Antigravity / Gemini 4 Neon**, with cross-seat verification and adversarial audit against **GPT / Astra 6.2 / Codex**, **Claude / Fable 5.2 / Opus 5.5**, **OpenCode Go / GLM 5.3 Abliterated Max**, **MiniMax 3.1 Pro**, **GrokBot / Grok 4.7 / Composer 3.0**, and audited **DeepSeek** outputs) are credited transparently as non-author software tools (`B41`).
- **Competing Interests & Funding:** The author declares no competing financial or personal interests and received no external funding.
- **Canonical Errata Register:** All cross-seat errata, priority corrections, and editorial handoffs are maintained in [`ERRATA.md`](../ERRATA.md) (sovereign) and [`0thernes/erdos-142-atlas/docs/ERRATA.md`](https://github.com/0thernes/erdos-142-atlas/blob/main/docs/ERRATA.md) (collaborative atlas). This **`v2.1.0`** unified edition retains full closure of `LA-N1`–`LA-N5`, `E21`, `E28`, `E29`/`OI32`, `E32`/`OI30`, `GR123`, and `E34`, ships tri-verified binary D-flow certificates through `D = 84` and `14/14` zero-float `SA_R2` duals through `N = 40`, upgrades the AMS-LaTeX source (`NEON4_ERDOS142_WHITE_PAPER.tex`) to Tectonic-clean `v2.1.0`, and expands the sovereign zero-Mathlib Lean 4.35.0 library to **`132/132` audited theorems across `24` modules** (`51/132` zero `Classical.choice`, `0` forbidden axioms, `lake build --wfail` + `leanchecker` exit `0`).

---

## 18. Verified References & Literature Spine

1. **Behrend, F. A. (1946).** On sets of integers which contain no three terms in arithmetical progression. *Proc. Natl. Acad. Sci. USA*, 32(12), 331–332 (`verified`, refereed).
2. **Bloom, T. F., & Sisask, O. (2023).** An improvement to the Kelley–Meka bounds on three-term arithmetic progressions. `arXiv:2309.02353` (`paper-only`, unrefereed note; superseded by Raghavan 2026).
3. **Csajbók, B., & Nagy, Z. L. (2024/2025).** On the saturation number of 3-term arithmetic progressions. `arXiv:2401.06283v3`, Construction 4.12 and Theorem 4.13 (`verified` via independent zero-Mathlib Lean formalization).
4. **Elsholtz, C., Hunter, Z., Proske, L., & Sauermann, L. (2024).** Improving Behrend's construction: sets without arithmetic progressions in integers and over finite fields. `arXiv:2406.12290`.
5. **Elsholtz, C., & Roth, M. (2026).** Sharper lower bounds for sets without three-term arithmetic progressions. `arXiv:2611.40206v1`, 30 Nov 2026 (`paper-only`, unrefereed).
6. **Erdős, P., & Selfridge, J. L. (1973).** On a combinatorial game. *J. Combin. Theory Ser. A*, 14, 298–301 (`verified`, refereed; formalized for all $k$-APs in `ErdosSelfridgeKAP.lean`).
7. **Erdős, P., & Turán, P. (1936).** On some sequences of integers. *J. London Math. Soc.*, 11, 261–264 (`verified`, refereed).
8. **Gowers, W. T. (2001).** A new proof of Szemerédi's theorem. *Geom. Funct. Anal.*, 11, 465–588 (`verified`, refereed).
9. **Green, B., & Tao, T. (2017).** New bounds for Szemerédi's theorem, III: A polylogarithmic bound for $r_4(N)$. *Mathematika*, 63, 944–1040 (`verified`, refereed).
10. **Heule, M. J. H., Hunt, W. A., Jr., & Wetzler, N. (2013–2017).** Verifying refutations with extended resolution & LRAT proof format. *CADE-24 / FMCAD* (`verified`, refereed).
11. **Kelley, Z., & Meka, R. (2023).** Strong bounds for 3-progressions. *Proc. 64th IEEE FOCS*, 933–973, `arXiv:2302.05537` (`verified`, refereed).
12. **Lasserre, J. B. (2001).** Global optimization with polynomials and the problem of moments. *SIAM J. Optim.*, 11, 796–817 (`verified`, refereed).
13. **Leng, J., Sah, A., & Sawhney, M. (2024).** Improved bounds for Szemerédi's theorem. `arXiv:2402.17995`.
14. **OEIS Foundation Inc.** *The On-Line Encyclopedia of Integer Sequences*, sequences `A003002`–`A003005`, `A051013`, `A262347`, `A304884`, and `A334187`, https://oeis.org (`CC BY-SA 4.0`).
15. **Raff, P., & Zeilberger, D. (2009).** On the maximum density of sets avoiding arithmetic progressions of bounded common difference. `arXiv:0907.2831v2`.
16. **Raghavan, M. (2026).** Improved upper bounds for Roth's theorem. `arXiv:2603.27045v3` (`paper-only`, unrefereed).
17. **Roth, K. F. (1953).** On certain sets of integers. *J. London Math. Soc.*, 28, 104–109 (`verified`, refereed).
18. **Sherali, H. D., & Adams, W. P. (1990).** A hierarchy of relaxations between the continuous and convex hull representations for zero-one programming problems. *SIAM J. Discrete Math.*, 3, 411–430 (`verified`, refereed).
19. **Szemerédi, E. (1975).** On sets of integers containing no $k$ elements in arithmetic progression. *Acta Arith.*, 27, 199–245 (`verified`, refereed).
