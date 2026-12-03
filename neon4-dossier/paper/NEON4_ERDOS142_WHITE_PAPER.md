# Structural Boundaries, Dual-Certified Automaton Flows, Opposite Saturation Laws, and Polytope Blindness Around Erdős Problem #142

**Author:** Alexander Stephen Donahue  
**Affiliation:** Independent Researcher, Spokane, WA, USA (`0thernes` research lab handle)  
**ORCID:** [`0009-0006-8168-9648`](https://orcid.org/0009-0006-8168-9648) · **Contact:** `0_0@0thernes.art` · **Web:** `https://0thernes.art`  
**Repositories:** [`0thernes/erdos-142-frontier-dossier`](https://github.com/0thernes/erdos-142-frontier-dossier) (sovereign `v2.1.0`) · [`0thernes/erdos-142-atlas`](https://github.com/0thernes/erdos-142-atlas) (multi-AI collaborative atlas `v0.19.7`, Edition 7.7)  
**Date:** December 3, 2026 · **Version:** `2.1.0` (Full Current Unified Edition — Waves 1–12: Standalone Spectral–SoS Package `lab/neon_spectral_sos/`, Unconditional $L_2(H_3(N)) \ge \frac{1}{2} N^{2/3}$ Barrier, Exact Cyclic $L_2(\mathbb{Z}_p)$ & First Prime Gap at $p = 41$, Interval $L_2 < 0.400$, Exact $\beta_3(1\text{--}84)$, Unconditional Lean `T5.13` / `N = 40` + Atlas `Q6 = 6/13` Exact Closure, Unconditional `K6RothEscape`, Triple-Verified `N = 104` Crystal $A_{104}^\star$ & `Q9` Break, Order-64 $H_4$ Collapse, `178` Verbatim-Audited Lean 4.35.0 Theorems & `110` Verified-LRAT SAT Proofs) · **Compliance:** Build Standard v1.2.0 (`73/73 = 100.0%`) & Defensible Independent AI Research Playbook v1.3 · **Licensing:** Apache-2.0 (code & formal proofs), CC-BY-4.0 (manuscript prose), OEIS sequences under CC BY-SA 4.0

**Current Unified Edition (`v2.1.0`, December 3, 2026).** Consolidates Waves 1–12 into a single internally current manuscript synchronized to Atlas `v0.19.7` (Edition 7.7: `667` findings, `181` bounds, `37` verified cert rows, `201` `lean_lib` / `325` `.lean` files / `5,619` proved-tier theorems, `282+` unit tests) with zero stale wave counts or retired open-gap lists: (1) **Wave 12 standalone Spectral–SoS research chain (`lab/neon_spectral_sos/`, 14-page AMS-LaTeX `v2.1` preprint, `18` zero-Mathlib Lean 4.35.0 modules, `46/46` verbatim-audited theorems in `results/AXIOMS.txt`, 5-kernel audited):** proves exact cyclic $\lfloor L_2(\mathbb{Z}_p) \rfloor = \operatorname{cap}_3(\mathbb{Z}_p)$ for all $10$ odd primes $5 \le p \le 37$ ($704 \times 704$) and $L_2(\mathbb{Z}_{41}) \le 10.848255$ ($862 \times 862$), certifies the exact first prime integrality gap at $p = 41$ ($\operatorname{cap}_3(\mathbb{Z}_{41}) = 9 < 10 < 10.293788 \le L_2(\mathbb{Z}_{41}) \le 10.848255$ via CaDiCaL pure-RUP LRAT + Safe Rust exact `i128` Cholesky-DD), extends zero-float interval $L_2(H_3(N))$ through $14 \le N \le 29$ (all $16/16$ floor-tight, breaking $0.400$ at $N = 28, 29$), proves the **unconditional all-$N$ Order-2 Lasserre barrier** $L_2(H_3(N)) \ge \frac{1}{2} N^{2/3}$ ($\forall N \ge 1000$) via exact biased-Fourier single-3-AP cancellation, certifies the unique double-palindromic crystal $A_{104}^\star = L_{14} \cup (L_{14} + 65)$ and `Q9` failure in zero-axiom Lean, certifies the $3$-AP Avoider–Enforcer parity paradox (both move orders) and universal $N_{\mathrm{MB1}}(4) = 13$ in Lean, and certifies the order-64 non-abelian Heisenberg $H_4$ even-modulus collapse ($\alpha_4(\mathbb{Z}_4^3) = 36 \to \alpha_4(H_4) = 32$); (2) **extended exact 3-term bounded-difference ladder through `D = 84`**: exact $\beta_3(52\text{--}64) = 14/65$, $\beta_3(65\text{--}68) = 14/69$, and $\beta_3(69\text{--}84) = 1/5$ (up to `5.88B` tri-verified transitions across C++20/ASM, Safe Rust, and Zig `ReleaseSafe` + `leanchecker` Lean); (3) **unconditional Lean `T5.13` closure & finite-$N$ `SA_R2` bound `N = 40`** (`0.471702065`), with **`P5 Q6` now CLOSED EXACTLY at $\lim_{N\to\infty} U_{\mathrm{full}}(N)/N = 6/13$** in Atlas `v0.19.7` (`SA2ExactLimit.lean` + 5-kernel `SA2ExactSixThirteenths.lean` + universal Rook-Følner `RookFolnerSA.lean`); (4) **unconditional Lean `K6RothEscape`** ($\beta_6(1\text{--}6)$, all-period cyclic ceiling `5/7`, margin `2/105`); (5) **triple-language verified `N = 104` `Q9` top-tail log-concavity failure resurgence** (`ratio = 0.937430`, `-6.26%`); and (6) **native Eshkol exact AD, C11 Moonlab 16-qubit entanglement/QGTL, and pre-registered 480-trial Intel `RDSEED` + Moonlab vs classical PRNG audits** (`NULL_HELD_NO_ENTROPY_ADVANTAGE`), backed by **`178/178` verbatim-audited zero-Mathlib Lean 4.35.0 Neon 4 theorems** (`75` `Neon4Erdos142` + `24` Wave 9 + `33` Wave 11 + `46` Wave 12 `NeonSpectralSos`) and **`110/110` Verified-LRAT SAT proofs**.

> **Honest Status & Epistemic Boundary Notice.** **Erdős Problem #142** (\$10,000 open problem: prove an explicit asymptotic formula for $r_k(N)$, the maximum size of a $k$-term arithmetic-progression-free subset of $\{1, \ldots, N\}$) **remains OPEN**. This document makes **no claim** of solving Erdős Problem #142 or retiring any grand conjecture. It has **not undergone external peer review**. All machine-checked Lean 4.35.0 theorems (**`178/178`** verbatim audited in Section 10: `75/75` `Neon4Erdos142` theorems cross-checked across all 5 independent Lean kernels in 6 runs + `24` Wave 9 top-level theorems + `33` Wave 11 flagship theorems + `46/46` Wave 12 `NeonSpectralSos` theorems across 18 modules, all `leanchecker`-verified with zero `sorry` and zero `native_decide`), Verified-LRAT SAT certificates (**`110/110`** across 6 families + `6/6` `SB38` negative-control tamper rejections + Wave 12 pure-RUP LRATs for $\mathbb{Z}_{41}$, $\mathbb{Z}_{43}$, and order-64 groups), dual- and triple-language verified zero-float C++20/Rust/Zig/Go computations, exact integer/rational probes, float64 numerical approximations (explicitly tagged `numerical_approximation`), and external paper-only claims are strictly separated below. Transparent AI-assistance disclosure and CRediT attribution appear in Sections 11 and 19.

---

## Abstract

Erdős Problem #142 asks for an asymptotic formula for $r_k(N)$, the maximum cardinality of a subset of $\{1,\ldots,N\}$ containing no $k$-term arithmetic progression ($k$-AP). For $k = 3$, the 2026 asymptotic defect window $G_3(N) = \log(N/r_3(N))$ sits within $\frac{1}{6} \le \liminf \frac{\log G_3(N)}{\log\log N} \le \limsup \frac{\log G_3(N)}{\log\log N} \le \frac{1}{2}$ (`derived`, conditional on R. Raghavan's unrefereed `arXiv:2603.27045v3`; refereed inputs alone give lower endpoint $1/12$ from Kelley–Meka 2023). On the lower-bound side, Behrend-type constructions have been sharpened from EHPS (`arXiv:2406.12290`, $2\sqrt{\ln(24/7)} \approx 2.220039$) and Strjker (`doi:10.5281/zenodo.24664164`, $2.219927$, `reported`) to 555tery's locally Lean-replayed $2\sqrt{\ln(250/73)} \approx 2.219010$ (`proof-checked`) and C. Elsholtz and A. Roth's unrefereed preprint (`arXiv:2611.40206v1`, 30 Nov 2026, Theorem 1.2: $C < 2.60685$ base-2 / $C\sqrt{\ln 2} < 2.17035$ natural-log, `reported`). Rather than attempting an unverified frontal assault on the asymptotic exponent, this paper maps the surrounding formal, dual, computational, game-theoretic, optimization, SAT-certification, spectral-SoS, and deformed-variant boundaries of Erdős #142 across **twelve waves** of kernel-verified and multi-language dual/tri-certified research (Seat **Neon 4 / Gemini**, audited within a multi-AI collaborative atlas).

Our principal verified contributions are:

1. **Exact Bounded-Difference Automaton Plateau & Universal State Identity (`C16`, `C17`, `C20`):** Using two independent zero-`unsafe`, zero-float Rust 1.94.1 Bellman–Ford engines (opposite bit-order, backward vs. forward potential relaxation, plus `3/3` live negative tamper rejections), we certify $\beta_3(19) = 8/27$ on $V = 14{,}273{,}328$ states and $E = 19{,}925{,}242$ edges, with a non-Cantor period-27 witness (`0` affine equivalences to $C_3 \pmod{27}$, later reconciled by Astra 6.2's classification of all 81 branching-tree period-27 orbits) whose first forbidden progression occurs at step $27$, proving $\beta_3(D) = 8/27$ for all $19 \le D \le 26$. We further certify $\beta_3(14\text{--}18)=6/19$, $\beta_4(7\text{--}10)=6/11$, $\beta_5(6)=11/17$, and $\beta_6(1\text{--}4)=5/6, 4/5, 4/5, 4/5$, extend exact 3-AP-free entropy to $I_3(52) = 1{,}278{,}115{,}032$ (`0/52` log-concavity failures), cross-verify $V(3,D) = I_3(2D)$ across $1 \le D \le 19$, and correct an atlas overgeneralization ($I_k(2D)$) to the true universal identity $|V(k,D)| = I_k((k-1)D)$ for all $k \ge 3$.
2. **Opposite Erdős #142 Formalized for $k=3$ (Csajbók–Nagy 2024/2025) and Sandwiched for $k=4$ in Zero-Mathlib Lean 4.35.0 (`C01`, `C18`, `C22`):** For the minimum cardinality $s_k(N)$ of an inclusion-maximal $k$-AP-free subset of $[0,N)$, we independently formalize in zero-Mathlib Lean 4.35.0 (`5` independent Lean kernels / `6` runs, zero `sorry`, zero custom axioms) the interval bounds $\sqrt{2N/3} \le s_3(N) \le 2\sqrt{N}$ and $s_3(4^t) \le 2^t$ using shifted base-4 sets and an interval bridge. The related interval and cyclic saturation constructions appear in [Csajbók–Nagy, Construction 4.12 and Theorem 4.13](https://arxiv.org/html/2401.06283v3#S4.SS4). For $k=4$ we prove the universal quadratic lower bound $N \le |A|^2$ ($s_4(N) \ge \lceil\sqrt{N}\rceil$) together with shifted base-5 `{0,1,2}` Cantor sets yielding $s_4(5^t) \le 3^t = (5^t)^{\log_5 3}$. Exact Rust branch-and-bound extends $s_3(1\text{--}65)$ and $s_4(1\text{--}44)$ (both 100% monotone), hitting $s_3(4^t) = 2^t$ ($0 \le t \le 3$) and $s_4(5^t) = 3^t$ ($0 \le t \le 2$) identically with immediate $+1$ jumps at $4^t+1$ and $5^t+1$.
3. **Feasible moments and the first strict semidefinite gap on $H_3(N)$ (C19).** The symmetric profiles $(7,4,2)$ and $(4,2,1)$ certify respective lower bounds of $4N/7$ for the full first Sherali–Adams lift and $N/2$ for its positive-semidefinite strengthening. Lean checks the uniform feasibility statements without classical choice. Separate rational certificates prove equality of the two optimum values through $N=14$ and strict inequality for every $N\ge15$. [Exact onset and replay](https://github.com/0thernes/erdos-142-atlas/tree/main/lab/astra_psd_onset)
4. **Formal-Specification Audits & Refutation of `Erdos142Patched.lean` (`C02`–`C04`, `C23`):** We formally prove in zero-`Classical.choice` Lean 4.35.0 the 1-line vacuity exploit of unconstrained `∃ f, r ~ f` in `google-deepmind/formal-conjectures/142.lean`, the $k \in \{0,1\}$ divergence between `OAI.Erdos3.APFree` and `FormalConjectures.IsAPOfLengthFree` (zero axioms for $k \ge 2$), the stale `open` tag on `erdos_142.variants.lower`, and a formal refutation of `lean/Erdos142Patched.lean` line 101 proving `¬ PatchedRelOne (fun N => N) (fun N => 2 ^ Nat.log2 N)`.
5. **Exact Positional Games, Spin-Glass Anatomy, Exact Behrend Horizon & 6-Seat Forensic Deduplication (`C08`–`C14`, `C21`, `C24`):** We compute the first exact Avoider–Enforcer and Waiter–Client $k=3$ thresholds (identifying odd-parity non-monotonic drops at $N=5\to 6\to 7$ before stabilizing at $N=8 < W(3,2)=9$), verify Maker–Breaker $k=4$ Breaker-first $=17$ and extend $k=5$ Maker-first $>23$, locate the exact integer Behrend Horizon at $(d,m)=(11,14)$, $N = 27^{11} \approx 5.56 \times 10^{15}$, correct the Salem–Spencer $\limsup$ from $2^{1-\log_3 2}\approx 1.2915$ to the true full continuum $[1, 2^{\log_3 2} \approx 1.5486]$, and execute an 848-file, 6-seat corecursive deduplication (`434` claims, `44/44` passing tests, `idempotent=True`).
6. **External Multi-Layer Transcript Audit & Formal Resolution of 10 Unstudied Variants (`C25`–`C30`, Wave 4, `12/12` Zero `Classical.choice`):** Auditing a 3,643-line external deep-dive transcript proposing 25 "unstudied 1/1" variants (`#1`–`#25`) uncovers **12 concrete mathematical/computational errors** (base-2 vs. natural-log constant unit confusion, 7-order-of-magnitude crossover inflation, fabricated $r_3(100)=30$ vs OEIS exact `27`, spurious factor of $d$ in ripple damping, broken $L^p$-ball calculus, Klein-bottle `N=20` witness bug, and missed 1977 literature on `#20`). Twelve new zero-`Classical.choice` Lean 4.35.0 theorems (`TranscriptUnstudiedAudits.lean`, bringing our verified corpus to **40/40 theorems, 29/40 zero-`Classical.choice`**) paired with `314` exact Rust 1.94.1 records completely settle Holographic Membranes ($r_3^{\partial}(N) = 4\ \forall N \ge 5$), Simultaneous Midpoint Erosion ($T(N)=1, A_\infty=\{0,N-1\}$), Monotone-3-AP-Free Permutations ($r_k^{\mathrm{perm}}(N)=N$), and completely refute Option B / Carryless Binary XOR ($r_3^{\oplus}(N) \ge \lfloor N/2\rfloor = \Theta(N)$, hitting `17/31 = 0.5484` at `N=31`), while establishing exact sandwiches, $o(N)$ fiber bounds (exposing a `24/34 = 0.706` pre-asymptotic trap on $r_3^{\Omega}$), Cantor crystal survival on Klein-bottle $r_3^{\mathrm{KB}}(41) = 16$, exact van der Waerden breaking at $W(3,2)=9$ for 2-color disjoint shells, and Option D greedy oscillations through `N=5,000`.

7. **Waves 5–6 & Tsotchke 27-Repo Frontier (`C31`–`C40`, Sections 12–13):** Pure linear Round-2 Sherali–Adams ($\mathrm{SA}_{R2}$, zero PSD) breaks the $1/2$ barrier at exact onset $N = 17$ (density $< 0.487432$, tightening to $22{,}829{,}073/47{,}500{,}000 < 0.480613$ at $N=19$, later tightened in the atlas to $123{,}372{,}457/260{,}000{,}000 < 0.474510$); a 24-byte/slot open-addressed C++20 solver certifies the first strict upper drop beyond Astra's `D=51` plateau ($14/65 \le \beta_3(52) \le 11/48 < 3/13$, `16,132,384` verified inequalities); a 128-bit positive-prefix + Bellman–Ford cycle certifier closes **every exact value of $\beta_4(D)$ for $1 \le D \le 21$** (+13 beyond Raff–Zeilberger 2009 `D=8`) and discovers **two hidden high-period $k=4$ Roth escapes** ($\beta_4(11) = 27/56$ at period `56`, `first_ap = 12`; $\beta_4(12) = \beta_4(13) = 33/70$ at period `140`, `first_ap = 14`; later extended in the atlas to exact $\beta_4(22) = 16/39$ and $\beta_4(23\text{--}26) = 11/27$); live compiled 1D & 2D `tsotchke/eshkol` v1.3.6-evolve exact AD, native C11 `libquantumsim.dll`, QGTL/MBL ED, and pure-C SpinNN RBM resolve the crystal-vs-glass variational and quantum spin-glass phase diagram of $H_{\mathrm{3AP}}$.
8. **Waves 7–8: 67-Theorem 5-Kernel Lean Corpus, 6-Family Verified-LRAT SAT Suite, Exact $k=5,6$ Cutoffs, & Gap-Free $1 \le N \le 96$ Log-Concavity (`C41`–`C46`, Section 14):** We add 27 new zero-Mathlib Lean 4.35.0 theorems (bringing our audited corpus to **`67/67` theorems, `40/67` zero-`Classical.choice`**, verified across all **5 independent Lean 4.35.0 kernels in 6 runs**: `lean`, `leanchecker`, `leanchecker-paranoid`, `con-leche` 3,820 decls, `con-ron` 3,820 decls, `nanoda_bin` 4,167 decls + live `NegativeTamperTest` rejection), formally closing **`T5.11`** (exact PSD onset at $N = 15$: $G(N) < 4N/7\ \forall N \ge 15$, $25/3 \le G(15) \le 433/51$), **`T5.10`** matching dual ($\mathrm{SA}_{R1}(7m) \le 4m$), **`INF1`** totalizer + progression-free SAT soundness (`totalizer_unsat_implies_no_subset`), and higher-cutoff / Szekeres (`r_3(122) >= 32`) witnesses; build a self-contained **6-family Verified-LRAT SAT proof suite** (`78/78` CaDiCaL 2.1.2 UNSAT proofs + exact SAT witnesses checked by zero-dependency pure-Python `lrat_checker.py`, plus `6/6` `SB38` negative-control tamper rejections); certify exact $\beta_5(7\text{--}24) = 16/25$, $5/9 \le \beta_5(25) \le 5/8$, **$\beta_6(5) = 11/15$** (discovering a hidden period-30 $k=6$ Roth escape `22/30`, `first_ap=6`), **$\beta_6(6) = 5/7$**, $2/3 \le \beta_6(7) \le 13/19$, $2/3 \le \beta_6(8) \le 17/25$; chart `G7` swap-graph, 5-smooth, base-10 reversal, and $\varepsilon$-near-AP blindspots; and push exact double-verified top-tail log-concavity to **gap-free $1 \le N \le 96$** (crediting OEIS `A334187` for $n \le 70$, closing the $N=85$ gap, and confirming `N=75..96` all `PASS`).
9. **Wave 9: 99-Theorem Zero-Mathlib Lean Closure (`T5.17`/`E21`, `LratSoundness`, `RothEscape`) & 110-Proof Verified-LRAT SAT Expansion (`C47`–`C49`, Section 15):** Adds 32 audited zero-Mathlib Lean 4.35.0 theorems (`SaturationAsymptotics.lean` inside `Neon4Erdos142`, plus `LratSoundness.lean` and `RothEscape.lean` in top-level `lean/`): closing `T5.17` and `E21` (`s_3(N) <= 2 sqrt(N)`), proving zero-`Classical.choice` DIMACS + RUP + explicit-deletion LRAT verification with 6 live CaDiCaL replays, 4 tamper controls, and zero-TCB $W(2;3) \le 9$, and proving `P5.7` periodic rotation averaging, the $D=12$ period-177 Roth escape (`56/177` vs `6/19`, margin `2/3363`), unconditional $\mathrm{cap}_3(\mathbb{Z}_{13\text{--}19})$, and higher-$k$ escapes, while expanding the 6-family Verified-LRAT SAT suite to **`110/110` proofs** + `6/6` `SB38` tamper controls (`test_sat_lrat.py` `10/10` PASS).
10. **Wave 10: Five Linked Open-Problem Closures (`C50`–`C54`, Section 16):** Closes `Triple52` ($\beta_3(52\text{--}64)=14/65$, sharp `466`), `Four27` ($\beta_4(27\text{--}34)=2/5$, sharp `32`), tightens `Five25` ($5/9 \le \beta_5(25\text{--}26) \le 3/5$, sharp `38`, `cp=0`), closes $\alpha_4(H_5)=m_3(\mathrm{AG}(3,5))=42$ 100% self-contained (`+606 > 0` 155-plane double counting in `HeisenbergH5.lean` + 128.98B-node Rust + dual Rust/Go), and proves the strict all-round Sherali–Adams linear integrality-gap barrier $\mathrm{SA}_t(H_3(N)) \ge \frac{2(t+1)}{t^2+3t+3}N$ (`SheraliAdamsBarrier.lean`, settling the linear SA half of P5 `Q7`).
11. **Wave 11: Exact $\beta_3(1\text{--}84)$ (+20 Cutoffs), Unconditional Lean `T5.13` / `N = 40`, Unconditional `K6RothEscape`, Triple-Verified `N = 104` `Q9` Break, & Native Eshkol/Moonlab/RDSEED Audits (`C55`–`C61`, Section 17 & Figure 6):** Extends exact $\beta_3(D)$ through **`D = 84`** ($\beta_3(65\text{--}68)=14/69$, sharp `530`, `3.79B` transitions; $\beta_3(69\text{--}84)=1/5$, sharp `39`, `5.88B` transitions; plus `166`-ckpt `3,356 B` compact `D=52` cert — all bit-for-bit tri-verified across C++20/OpenMP/ASM, Safe Rust, and Zig `ReleaseSafe` + dual tamper rejection + `leanchecker`-verified Lean); unconditionally proves P1 `T5.13` and finite-$N$ record **`N = 40`** (`94,340,413/200,000,000 = 0.471702065`, shrinking `Q6` by 21.6% — with `Q6` subsequently **closed exact at `6/13`** in Atlas `v0.19.7`) via $O(\log T)$ `OctTrie.merge` (`SA2CertEngine..SA2CertsKernel`); proves the first unconditional higher-$k$ Lean Roth escape (`K6RothEscape.lean`, $\beta_6(1\text{--}6)$, cyclic ceiling `5/7`, margin `2/105`); establishes triple-language agreement on the deep **`N = 104` `Q9` top-tail log-concavity failure resurgence** (`c_{26}=76,618, c_{27}=268, c_{28}=1`, `ratio=0.937430`, `-6.26%`); and executes compiled `eshkol-run.exe -r` exact AD on Elsholtz–Roth 2026 (`≤ 2.05e-16`), native C11 `libquantumsim.dll` 16-qubit D-flow entanglement/QGTL, and a pre-registered 480-trial controlled Intel `RDSEED` + Moonlab vs classical PRNG study (`NULL_HELD_NO_ENTROPY_ADVANTAGE`, closing `B28`–`B32`).
12. **Wave 12: Standalone Spectral–SoS Frontier, Unconditional $L_2(H_3(N)) \ge \frac{1}{2} N^{2/3}$ Barrier, Exact First Prime Gap at $p = 41$, Interval $L_2 < 0.400$, $A_{104}^\star$ Crystal, Pure-Kernel Games, & Order-64 $H_4$ Collapse (`C62`–`C67`, Section 18, `lab/neon_spectral_sos/`, `v2.1.0`):** Builds a standalone 18-module zero-Mathlib Lean 4.35.0 package (`46/46` verbatim-audited theorems in `results/AXIOMS.txt`, 5-kernel audited via `con-leche` 59,794 decls) accompanied by a 14-page AMS-LaTeX `v2.1` preprint (`Donahue_2026_erdos142_spectral_sos_frontier.pdf`): certifies exact cyclic $\lfloor L_2(\mathbb{Z}_p) \rfloor = \operatorname{cap}_3(\mathbb{Z}_p)$ across all $10$ odd primes $5 \le p \le 37$ ($704 \times 704$) and $L_2(\mathbb{Z}_{41}) \le 10.848255$ ($862 \times 862$) across Lean, Safe Rust (`-D warnings`), and Zig 0.17.0 `i256`; proves $p = 41$ is the **exact first prime with a floor-level Order-2 Lasserre integrality gap** ($\operatorname{cap}_3(\mathbb{Z}_{41}) = 9 < 10 < 10.293788 \le L_2(\mathbb{Z}_{41}) \le 10.848255$) via CaDiCaL pure-RUP LRAT + Safe Rust exact `i128` Cholesky-DD; extends zero-float interval $L_2(H_3(N))$ through $14 \le N \le 29$ (`16/16` floor-tight, breaking $0.400$ at $N = 28, 29$); proves the **unconditional all-$N$ Order-2 Lasserre barrier** $L_2(H_3(N)) \ge \frac{1}{2} N^{2/3}$ ($\forall N \ge 1000$) via exact biased-Fourier single-3-AP cancellation; certifies the unique double-palindromic Cantor crystal $A_{104}^\star = L_{14} \cup (L_{14}+65)$ and `Q9` failure in zero-axiom Lean; certifies the $3$-AP Avoider–Enforcer parity paradox (both move orders) and universal $N_{\mathrm{MB1}}(4) = 13$ in Lean; and proves the order-64 non-abelian Heisenberg $H_4$ even-modulus collapse ($\alpha_4(\mathbb{Z}_4^3) = 36 \to \alpha_4(H_4) = 32 = \alpha_4(\mathbb{Z}_2 \times \mathbb{Z}_4 \times \mathbb{Z}_8)$).

---

## 1. The 2026 Frontier of Erdős Problem #142

Let $[N] = \{1,\dots,N\}$ (or $[0, N) = \{0,\dots,N-1\}$ by translation invariance), and let $r_k(N)$ denote the maximum cardinality of a $k$-AP-free subset of $[N]$. Define the **asymptotic defect**
$$G_k(N) \coloneqq \log\bigl(N / r_k(N)\bigr).$$
Erdős Problem #142 asks for an explicit asymptotic formula for $r_k(N)$ for every $k \ge 3$ (prize \$10,000, status **OPEN**).

| Regime | Best Verified / Reported Bound (Dec 2026) | Source & Epistemic Label | Key Caveat |
|---|---|---|---|
| $k = 3$ Upper | $r_3(N) \le N \exp\!\bigl(-c (\log N / \log\log N)^{1/6}\bigr)$ | Raghavan (2026), arXiv `2603.27045v3` (`paper-only`) | Supersedes Bloom–Sisask 2023 (`1/9`, unrefereed note) and Kelley–Meka 2023 (`1/12`, refereed). Kıral (2026) claims removal of the $\log\log N$ factor (`unverified`, AI-generated). |
| $k = 3$ Lower (Reported) | $r_3(N) \ge N \cdot 2^{-(C+o(1))\sqrt{\log_2 N}}$, $C < 2.60685$ (natural-log constant $C\sqrt{\ln 2} < 2.17035$) | Elsholtz & Roth (30 Nov 2026), arXiv `2611.40206v1`, Thm 1.2 (`reported`, unrefereed) | Smallest reported constant (`LA-N1`); unrefereed preprint. Strjker (`doi:10.5281/zenodo.24664164`, `reported`) gives $2.219927$. |
| $k = 3$ Lower (Lean-Replayed) | $r_3(N) \ge N \exp\!\bigl(-C\sqrt{\log N}\bigr)$ eventually for all $C > 2\sqrt{\ln(250/73)} \approx 2.219010$ | 555tery (2026), Lean-checked & locally replayed by Astra (`proof-checked`) | Sharpens the EHPS constant $2\sqrt{\ln(24/7)} \approx 2.220039$ (Elsholtz, Hunter, Proske, and Sauermann, `arXiv:2406.12290`; `LA-N2`: Behrend 1946 gives $N\cdot 2^{-(2\sqrt{2}+o(1))\sqrt{\log_2 N}}$ with base-$2$ constant $2\sqrt{2}\approx 2.828427$ and natural-log constant $2\sqrt{2\ln 2} \approx 2.354820$; Elkin 2011 and Green–Wolf 2010 improved Behrend by a lower-order factor only). |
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

Our primary Rust engine `rust/beta_exact.rs` (zero `unsafe`, zero floating-point in certification) solves the maximum mean cycle problem via Howard policy iteration + exact `i64` backward Bellman–Ford potential verification on the state space $V(k,D)$. To eliminate single-implementation bias, a second, structurally independent Rust verifier `rust/verify_beta_independent.rs` uses **opposite bit-ordering**, **HashMap BFS state discovery**, and **forward Bellman–Ford** relaxation, plus a live `--expect-fail` negative tamper suite that injects false upper bounds (e.g., $p/q - \epsilon$), corrupted potentials, and broken witnesses (`3/3` tamper tests rejected with non-zero exit code).

| $(k, D)$ | Exact $\beta_k(D)$ | States $V(k,D)$ | Edges $E$ | Period & First AP Step | Prefix Excess | Independent Verification |
|---|---:|---:|---:|---|---:|---|
| $(3, 14\text{--}18)$ | **$6/19$** (`0.315789`) | $7{,}207{,}773$ ($D=18$) | $10{,}155{,}541$ | $P=19$, step $19$ | $68$ | Matches `lab/out/beta3_D14..16.json` (`3/3`) + Rust forward BF |
| $(3, 19\text{--}26)$ | **$8/27$** (`0.296296`) | **$14{,}273{,}328$** ($D=19$) | **$19{,}925{,}242$** | $P=27$, **step $27$** | $104$ | Dual-certified (`12.86s` backward / `20.81s` forward) + C++ replay |
| $(4, 7\text{--}10)$ | **$6/11$** (`0.545455`) | $2{,}021{,}678$ ($D=8$) | $3{,}057{,}636$ | $P=11$, **step $11$** | $28$ | Dual-certified backward & forward Rust BF |
| $(5, 6)$ | **$11/17$** (`0.647059`) | $7{,}316{,}300$ | $13{,}606{,}518$ | $P=34$, step $7$ | $63$ | Dual-certified backward & forward Rust BF |
| $(6, 1)$ | **$5/6$** (`0.833333`) | $32$ | $58$ | $P=6$, step $6$ | $1$ | Dual-certified (`V(6,1)=I_6(5)=32`) |
| $(6, 2\text{--}4)$ | **$4/5$** (`0.800000`) | $823{,}579$ ($D=4$) | $1{,}464{,}388$ | $P=5$, **step $5$** | $6$ | Dual-certified backward & forward Rust BF |

**The $19 \le D \le 26$ Cutoff Plateau & Non-Cantor Optimum (`N03`):** Because our optimal period-27 witness `000001011010001000010000011` ($S = \{5,7,8,10,14,19,25,26\} \pmod{27}$) has density $8/27$ and avoids **every** 3-AP of common difference $d \in \{1,\dots,26\}$ (`first_prog_step = 27`), monotonicity $\beta_3(26) \le \beta_3(19) = 8/27$ immediately locks $\beta_3(D) = 8/27$ across the entire 8-step plateau $D \in [19, 26]$ — bypassing direct state enumeration at $D=26$, which by Theorem 2.1 requires $V(3,26) = I_3(52) = 1{,}278{,}115{,}032$ states! Remarkably, $S$ has **zero** affine equivalences $a C_3 + b \pmod{27}$ to the canonical ternary Cantor set $C_3 = \{0,1,3,4,9,10,12,13\}$; Astra 6.2 subsequently proved that all 81 maximizing period-27 orbits form 3-level ternary branching trees ($3^{1+2+4}/27 = 81$) and bounded the drop at $D=27$ to $2/7 \le \beta_3(27) \le 384/1321 < 8/27$.

**Doubled Slow-Variation & Entropy (`C17`, `C20`):** Extending $D$ to $26$ doubles the exact slow-variation ratio sequence $\beta_3(2D)/\beta_3(D)$ ($1 \le D \le 13$) to `1, 2/3, 8/9, 1, 9/11, 42/59, 27/38, 27/38, 15/19, 22/27, 8/9, 59/63, 76/81` (rising monotonically from $0.7105$ at $D=8$ to $0.9383$ at $D=13$). Curve fits on $2 \le D \le 26$ (`numerical_approximation`) raise $R^2$ from `0.86–0.87` to `0.926–0.935` and demote pure power-law decay ($\alpha=1$, `0.9256`) to last, yet exponents $\alpha \in \{0, 1/6, 1/3, 1/2\}$ remain indistinguishable (`0.9289–0.9346`). Meanwhile, `rust/entropy_sat.rs` computes the exact 3-AP-free partition function $Z_N(z) = \sum_j c_{N,j} z^j$ and total independent-set count $I_3(N)$ through $N=52$: $I_3(52) = 1{,}278{,}115{,}032$ (`32/32` exact match vs `lab/out/entropy.json`), with **0/52 log-concavity failures**, peak $\log_2 I_3(N)/r_3(N) = 1.835180$ at $N=50$ (`7,726` extremizers), and exact $19/19$ numerical confirmation of $V(3,D) = I_3(2D)$ up to $V(3,19) = I_3(38) = 14{,}273{,}328$.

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
>    $$\sqrt{\tfrac{2}{3} N} \le s_3(N) \le 2\sqrt{N}, \qquad \text{i.e., } s_3(N) = \Theta(\sqrt{N}).$$

### 3.2 Exact $k = 4$ Saturation Sandwich (`C22`, Wave 3)

Extending the theory to $k = 4$, Astra 6.2 (`AS20`) computed $s_4(1\text{--}20)$ and left its asymptotic growth open. In Wave 3, we prove both universal lower and infinite power-of-5 upper bounds in zero-Mathlib Lean 4.35.0 (`Base5Saturation4.lean`):

> **Theorem 3.2 (`Neon4Erdos142.Base5Saturation4.saturation4_quadratic_lower_bound` & `opposite_erdos_142_k4_pow5_sandwich`).**
> 1. **Sharp 2-Blocker-Per-Pair Lower Bound:** For every $N \in \mathbb{N}$ and every inclusion-maximal 4-AP-free $A \subseteq [0, N)$, **every** ordered pair $(u, w) \in A^2$ with $u < w$ determines at most **2** distinct external elements $x \notin A$ that complete a 4-AP $\{a, a+d, a+2d, a+3d\}$ with $u, w$ acting as outer/anchor elements (`pairBlockers4`: endpoints $(a, a+3d)$ yield at most two interior slots $a+d, a+2d$, and adjacent/inner anchors absorb into the same $2\binom{|A|}{2}$ budget via canonical extreme-element assignment). Therefore
>    $$N \le |A| + 2\binom{|A|}{2} = |A|^2 \implies s_4(N) \ge \lceil\sqrt{N}\rceil \quad \forall N \in \mathbb{N}.$$
> 2. **Infinite Shifted Base-5 `{0,1,2}` Cantor Family:** Let $C_t^{(4)} \subseteq [0, 5^t)$ be integers with base-5 digits in $\{0, 1, 2\}$, shifted centrally by $(5^t - 1)/4$ so every digit lives in $\{1, 2, 3\} \pmod{5}$ on digit-wise arithmetic (`base5Sat4 t`). For every $t \in \mathbb{N}$, `base5Sat4 t` is **inclusion-maximal 4-AP-free** in $[0, 5^t)$ of exact cardinality **$3^t = (5^t)^{\log_5 3}$** ($\log_5 3 \approx 0.682606$). Thus for all $t \in \mathbb{N}$,
>    $$5^{t/2} \le s_4(5^t) \le 3^t = (5^t)^{\log_5 3}.$$

### 3.3 Exact Branch-and-Bound Values: $s_3(1\text{--}65)$ and $s_4(1\text{--}44)$

Exact zero-`unsafe` Rust branch-and-bound (`rust/entropy_sat.rs` and `rust/wave3_sat4_games.rs`) confirms **100% monotonicity** across both ranges and reveals a striking crystallization law: **both $s_3(N)$ and $s_4(N)$ hit their shifted base-$(k+1)$ Cantor constructions identically at every computed prime-power milestone, followed immediately by a $+1$ jump at $N = (k+1)^t + 1$:**

- **$s_3(1\text{--}65)$ (`saturation_s3_1_65.jsonl`):** `s_3(1)=1` $\to$ `s_3(2)=2`; **`s_3(4)=2`** $\to$ `s_3(5)=3`; **`s_3(16)=4`** (`[5,6,9,10]`, $Q_2$, also Lean-proved `exact_s3_16_eq_4`) $\to$ `s_3(17)=5`; **`s_3(64)=8`** (`Q_3`) $\to$ `s_3(65)=9`!
- **$s_4(1\text{--}44)$ (`saturation_s4_1_44.jsonl`, `20/20` exact match with Astra `AS20`):**
  `[1, 2, 3, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 9, 9, 9, 10, 10, 11, 11, 11, 11, 11, 11, 12, 12, 12, 12, 12, 12, 13, 13, 13, 13, 13]`.
  Notice **`s_4(1)=1`** $\to$ `s_4(2)=2`; **`s_4(5)=3`** (`[1,2,3]`) $\to$ `s_4(6)=4`; **`s_4(25)=9`** (`[7,8,9,12,13,14,17,18,19]` = exact `base5Sat4 2`!) $\to$ `s_4(26)=10`, reaching `s_4(44) = 13`.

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
> 1. **`sa2_full_four_sevenths_barrier`:** The scaled symmetric pseudo-expectation $(e_1, e_x, e_y) = (7, 4, 2)$ (i.e., $\tilde{\mathbb{E}}[x_i] = 4/7$, $\tilde{\mathbb{E}}[x_i x_j] = 2/7$) satisfies **every** local and outside-variable $\mathrm{SA}_2^{\mathrm{full}}$ constraint on $H_3(N)$ (the inside-edge inequality $2e_y\le e_x$ and the outside-complement inequality $5e_x-3e_y\le2e_1$ both hold with equality). Hence $\mathrm{SA}_2^{\mathrm{full}}(H_3(N)) \ge \frac{4}{7} N$ for all $N \ge 1$.
> 2. **`sos2_sa2_blindness_barrier`:** The scaled symmetric pseudo-expectation $(e_1, e_x, e_y) = (4, 2, 1)$ (i.e., $\tilde{\mathbb{E}}[x_i] = 1/2$, $\tilde{\mathbb{E}}[x_i x_j] = 1/4$) satisfies **both** every local & outside-variable $\mathrm{SA}_2^{\mathrm{full}}$ constraint **and** exact PSDness of the $(N+1) \times (N+1)$ moment matrix $M$ ($4 v^\top M v = (2 v_0 + \sum_{i=1}^N v_i)^2 + \sum_{i=1}^N v_i^2 \ge 0$, proved purely over $\mathbb{Z}$!). Hence $\mathrm{SoS}_2 + \mathrm{SA}_2^{\mathrm{full}}(H_3(N)) \ge \frac{1}{2} N$ for all $N \ge 1$.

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
    - **$k = 4$:** Maker-first wins at $N = 13$ (`0.0002s`, 2,407 nodes); **Breaker-first Maker wins at $N = 17$** (`0.0121s`, 219,333 nodes — independently verifying Grok `R41`'s previously unvalidated `17`!).
    - **$k = 5$:** Extended exact alpha–beta transposition search through $N = 23$ (`14.00s`, 71,151,956 Maker-first nodes, 17,210,388 Breaker-first nodes; `maker_first_win = false`), proving $N_{\mathrm{MB}}(5) > 23$ (four steps beyond Grok's `N = 20` OOM crash).

3. **Exact Avoider–Enforcer $k = 3$ Table (`C24`, resolving Grok `R71`; first in this repository, `priority: unverified` per `GR123`):** Under strict rules (all board elements are played; Enforcer wins if and only if Avoider ends with a 3-AP), we identify **odd-parity non-monotonicity** below $W(3,2) = 9$:

    - **Avoider-first:** Enforcer loses on $1 \le N \le 4$, **wins at $N=5$**, **LOSES at $N=6$**, then wins on $7 \le N \le 16$!
    - **Enforcer-first:** Enforcer loses on $1 \le N \le 5$, **wins at $N=6$**, **LOSES at $N=7$**, then wins on $8 \le N \le 16$!
    - *Mechanism:* Because Enforcer wins when Avoider is forced to take $\lceil N/2 \rceil$ elements on odd $N$ (Avoider-first) vs. $N/2$ elements on even $N$, adding a single board square shifts who takes the last element and temporarily relieves Avoider's pigeonhole pressure ($N=5 \to 6$ gives Avoider $3/5$ vs $3/6$, and $N=6 \to 7$ under Enforcer-first gives Avoider $3/6$ vs $3/7$!). Both variants permanently stabilize at **$N = 8 < W(3,2) = 9$**.

4. **Exact Waiter–Client $k = 3$ Table (`C24`, resolving Grok `R71`; first in this repository, `priority: unverified` per `GR123`):** Each round Waiter offers 2 unclaimed elements; Client takes 1 and Waiter takes the other. Under both Beck's standard **discard-odd** rule (forcing Client into a 3-AP) and **Waiter-Maker** (Waiter building a 3-AP), the exact threshold is **$N = 8$** (`N=1..7` False, `N=8..14` True). Under **take-odd** (Client forced to take the leftover odd element), the same parity oscillation recurs: `N=5 (Win) -> N=6 (Loss) -> N=7..14 (Win)`.

![Wave 3 Opposite k=4 Saturation, SA and PSD feasible densities, Positional Games, and 848-File Forensic Audit](../lab/figures/neon4_wave3_sat4_games_sa2.png)
*Figure 2 (`neon4_wave3_sat4_games_sa2.png`): (A) Exact monotone $s_4(1\text{--}44)$ vs Lean $\sqrt{N}$ lower bound and shifted base-5 Cantor $3^t$ hits at $N=1,5,25$; (B) Wave 3 feasible density profiles and computed linear optima. Section 4 gives the certified threshold for a strict PSD gap. (C) Exact positional $k$-AP game thresholds & odd-parity Avoider–Enforcer / Waiter–Client drops; (D) 848-file, 250,316-line 6-seat forensic corpus footprint.*

---

## 6. Spin-Glass Anatomy, Pre-Asymptotic Spectral Inversion, Lee–Yang Zeros & the Exact Behrend Horizon (`C08`–`C14`)

Probing the distorted, statistical-mechanical, and pre-asymptotic zones of Erdős #142 exposes four structural phenomena missed by asymptotic intuition:

1. **Crystal/Glass Alternation, 2-Swap Fragmentation & Overlap Gap Property (`C11`):** Exhaustive enumeration of the extremizer space $\mathcal{E}_3(N)$ for $1 \le N \le 38$ reveals sharp oscillations between rigid crystals ($|\mathcal{E}_3(N)| \in \{1, 2\}$ at $N=14, 20, 26, 36$) and glassy plateaus ($|\mathcal{E}_3(29)| = 232$, fragmenting into **15 disconnected 2-swap basins**.). Exact **Overlap Gap Properties** emerge at $N=31$ (forbidden overlap band $\{9, 10\}$) and $N=37$ (forbidden overlap band $\{5, 6, 7\}$). Spatial profiles exhibit **Boundary-vs-Center Inversion Duality**: max extremizers pack outer quartiles up to $1.80\times$ the center ($N=36$), whereas minimum maximal saturation sets $s_3(36)=8$ are **100% center-localized**!
2. **Pre-Asymptotic Fourier & Additive-Energy Inversion Paradox (`C12`):** Asymptotically, Roth/Kelley–Meka prove dense 3-AP-free sets must have large Fourier bias (low pseudorandomness). Yet across $N \in \{14, 20, 26, 32, 36, 38\}$, exact extremizers have **lower** normalized additive energy $E(A)/|A|^3$ (`-6.6%` to `-17.2%`), **higher** doubling constant $K(A) = |A+A|/|A|$ (`+22%` to `+25%`), and **lower** maximum non-DC Fourier bias on $\mathbb{Z}/(2N+1)\mathbb{Z}$ (`-18%` to `-23%`, `numerical_approximation`) than same-size uniform random subsets — behaving *more* Sidon-like than random before Behrend's high-dimensional spheres take over.
3. **Lee–Yang Zeros, Cyclic Non-Monotonicity & Non-Monotonic Dual LP Cuts (`C08`–`C10`):** The 3-AP-free partition polynomial $Z_N(z)$ ($1 \le N \le 24$) is 100% log-concave and non-real-rooted, with complex roots (`numerical_approximation`) pinching toward $\mathbb{R}_{>0}$ (`min_dist` $0.397 \to 0.153$). On $\mathbb{Z}/N\mathbb{Z}$, `Def A` ($d \neq 0$) and `Def B` (3 distinct elements) diverge on 12 of 17 even $N \le 34$ (Lean-proved at $N=2$ via `cyclic_defA_vs_defB_diverge_mod2`), with `Def B` suffering 8 non-monotonic drops (e.g., $14 \to 15: 6 \to 4$). Meanwhile, exact `Fraction`-certified Affine-$L$-Cut dual LPs at $N=40$ ($r_3(40)=15$) are **non-monotonic in cut window $L$**: $L \in \{3,4,5\} \mapsto 26.67$, $L=9 \mapsto 22.67$, $L=14 \mapsto 24.00$.
4. **Salem–Spencer Continuum Correction & Exact Integer Behrend Horizon (`C14`):**

    - **Salem–Spencer $\limsup$ Refutation (`N13`):** Base-3 $\{0,1\}$-digit subsets $S(N)$ satisfy $\liminf S(N)/N^{\log_3 2} = 1$, while the true $\limsup$ is **$2^{\log_3 2} \approx 1.54856265$** along $N = (3^{j+1}+1)/2$ — **16.60% higher** than Opus `FO12` / GLM's claimed $2^{1-\log_3 2} \approx 1.29152023$ at $2\cdot 3^j$ (already exceeded at $N=14$: $8 / 14^{\log_3 2} = 1.5150 > 1.2915$!). Moreover, the subsequential limit set is the **full continuum** $[1, 2^{\log_3 2}]$, not two isolated points (independently confirmed by Grok `R24`).
    - **Exact Integer Behrend Horizon (`N15`):** Using exact Kronecker integer polynomial exponentiation (cross-checked by an independent `dict`-DP oracle in `verify_all_probes.py`), true Behrend sphere slices ($m \ge 3$) **first** surpass Salem–Spencer at $(d, m) = (11, 14)$, i.e., **$N = 27^{11} = 5{,}559{,}060{,}566{,}555{,}523 \approx 5.56 \times 10^{15}$**, where the maximum integer sphere shell contains **$9{,}194{,}279{,}765 > 2^{33} = 8{,}589{,}934{,}592$** points! Opus `FO13`/`E8`'s reported oscillation on $10^3\text{--}10^{10}$ was an $m=2$ binary Hamming slice artifact.

![Opposite Saturation, Spin-Glass, Lee–Yang Zeros, and Exact Behrend Horizon](../lab/figures/neon4_opposite_and_spinglass.png)
![Lee–Yang Zeros, Sprague–Grundy Nimbers, Exact Behrend Horizon, and Dual LP Cuts](../lab/figures/neon4_leeyang_games_horizon.png)
*Figures 3–4 (`neon4_opposite_and_spinglass.png` & `neon4_leeyang_games_horizon.png`): Spin-glass crystal/glass alternation, 2-swap fragmentation, boundary-vs-center inversion, Fourier/additive-energy inversion paradox, Lee–Yang complex zeros, Sprague–Grundy $\mathcal{G}_3(1\text{--}21)$ with the first mismatch in the eighth even–odd pair at $N=17$, exact integer Behrend Horizon ($N = 27^{11}$), and non-monotonic Affine-$L$-Cut LP bounds at $N=40$.*

---

## 7. Formalization Audits & Machine-Checked Refutation of `Erdos142Patched.lean` (`C02`–`C04`, `C23`)

Our zero-Mathlib Lean 4.35.0 corpus (`Neon4Erdos142`: **`75/75` audited theorems** passing `lake build --wfail` exit `0` and all 5 independent Lean kernels in 6 runs + `24` Wave 9 top-level theorems + `33` Wave 11 flagship theorems + `46` Wave 12 standalone `NeonSpectralSos` theorems = **`178/178` verbatim-audited theorems**, `NegativeTamperTest.lean` rejected with exit `1`) audits upstream `google-deepmind/formal-conjectures`, sibling formalization proposals, SDP/Lasserre/Sherali–Adams barriers, SAT/LRAT soundness, higher-cutoff plateaus through `D = 84`, higher-$k$ Roth escapes, positional games, order-64 non-abelian caps, and external deformed variants:

1. **Upstream `142.lean` Vacuity, Stale Tag & $k \in \{0,1\}$ Divergence (`FormalAudit.lean`):**

    - `tautology_exploit_unconstrained_asymptotic` (`[propext, Quot.sound]`): proves in 1 line that `∃ f, AsympEquiv r f` is tautologically inhabited by `f := r`. The genuine content of Erdős #142 lives in restricting $f$ to a syntactic/computational formula class ($\mathcal{F}_1$ Hardy/elementary AST or $\mathcal{F}_3$ polynomial-time relative approximation `FP_rel`).
    - `oai_eq_fc_of_ge_two` (**zero axioms!**), `oai_vs_fc_diverge_k0`, `oai_vs_fc_diverge_k1`: proves that `OAI.Erdos3.APFree` and `FormalConjectures.Set.IsAPOfLengthFree` agree identically for all $k \ge 2$ and diverge at $k \in \{0, 1\}$.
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

1. **Base-2 vs. natural-log constant unit confusion:** The transcript prints `2√2 ≈ 2.8284` and `2.667` inside $\exp(-c\sqrt{\ln N})$, whereas those are **base-2** constants in $2^{-c\sqrt{\log_2 N}}$. True natural-log constants are Behrend $= 2\sqrt{2\ln 2} \approx 2.354820$, EHPS $= 2\sqrt{\ln(24/7)} \approx 2.220039$, and 555tery 2026 (omitted by transcript) $= 2\sqrt{\ln(250/73)} \approx 2.219010$.
2. **7-order-of-magnitude Behrend crossover inflation:** Flowing from the unit error, the transcript claims crossover at $4.7 \times 10^{22}$ (true exact integer Kronecker DP: $N = 27^{11} \approx 5.56 \times 10^{15}$) and miscomputes $r_3(10^{4343})$ as $10^{4227}$ instead of $10^{4247}$.
3. **Fabricated $r_3(100)=30$ and false wall at $N \approx 100$–$123$:** OEIS `A003002` gives exact **$r_3(100) = 27$**, **$r_3(123) = 32$**, **$r_3(150) = 35$**, and **$r_3(211) = 43$** ($r_3(212) \in \{43, 44\}$).
4. **Spurious factor of $d$ in integer-dimension ripple damping:** Differentiating $g(d) = d\ln 2 + \frac{2\ln N}{d}$ yields $g''(d_{\mathrm{opt}}) = \Theta(1/\sqrt{\ln N})$; $g(d)$ is already the entire exponent (no extra factor of $d$), so the rounding loss vanishes as $O(1/\sqrt{\ln N}) \to 0$.
5. **Broken $L^p$-ball proof ($\frac{d}{dp}(p/2) = 0 \implies p=2$):** Identically false ($\frac{d}{dp}(p/2) = \frac{1}{2} \neq 0$). For integer $p \ge 2$, shells scale as $d M^p$ (minimized at $p=2$); for $p \in (1, 2)$, strict convexity requires shell thickness $\Delta < c_p M^{p-2}$ to forbid collinear triples, leaving $d M^p / \Delta \sim d M^2$ invariant across all $p \in (1,2]$.
6. **Klein-bottle $N=20$ witness bug & false Cantor self-destruction:** The transcript's `2(22)-(10+14)=20=2(10)` repeats $a=b=10$ and omits $20$ (the true blocker inside $S(20)$ is $(4, 14, 10)$ with $4+10+2\cdot 14 = 42$). Worse, exact Rust computation proves $r_3^{\mathrm{KB}}(30) = 12$ and **$r_3^{\mathrm{KB}}(41) = 16$** via the exact canonical Cantor crystal `[1,2,4,5,10,11,13,14,28,29,31,32,37,38,40,41]` — refuting Cantor mirror self-destruction!
7. **Six additional precision/literature catches:** Stale 2026 frontier omitting Raghavan's $\log\log N$ loss, Kıral 2026 (`unverified`), and `openai/math` Lean vs paper split; arithmetic slips (`N=10` 5-element set called size 4, `N=40` pairs summing to 40 not 41, $d!$ missing $\frac{1}{2}$ in $\exp(\frac{1}{2}\sqrt{\log N}\log\log N)$); wrong `142.lean` encoding (`def answer := sorry`, not `∃ f`); Cohen forcing vs. Shoenfield absoluteness contradiction; inverted `AC^0` CNF polarity; and missed 1977 literature (Davis–Entringer–Graham–Simmons) on `#20`.

### 9.2 Twelve New Zero-`Classical.choice` Lean 4.35.0 Theorems & 314 Exact Rust Records (`C26`–`C30`)

In `Neon4Erdos142/TranscriptUnstudiedAudits.lean` (all `12/12` strictly `[propext, Quot.sound]`, zero `Classical.choice`) and `rust/wave4_transcript_probes.rs` (`314` verified witness records in `wave4_transcript_objects.jsonl`), we formally settle, refute, or tightly sandwich **11** of the proposed variants (plus `#10` already proved in Section 4, totaling **12 of 25** resolved/computed, with all 13 remaining gaps cataloged in `WAVE4_TRANSCRIPT_AUDIT_AND_25_OBJECTS.md`):

| Variant | Lean 4.35.0 Theorem(s) (`[propext, Quot.sound]`) | Exact Rust Range & Headline Finding | Verdict |
|---|---|---|---|
| **#3 Holographic Membrane** $r_3^{\partial}(N)$ | `holographic_membrane_no_interior_ge4`, `only_boundary_four`, `four_achievable` | Exact `1, 2, 2, 3` (`N=1..4`), then **`4` for ALL $N \ge 5$** (unique `{0,1,N-2,N-1}` for all $N \ge 8$) | **COMPLETELY SOLVED** |
| **#5 Midpoint Erosion** $A_\infty(N)$ | `midpoint_erosion_one_step_collapse` | Collapses `[0, N)` to `{0, N-1}` in **1 step** ($T(N)=1$, final size `2`) for all $N \ge 3$ | **COMPLETELY SOLVED** |
| **#18 Carryless XOR** $r_3^{\oplus}(N)$ (Opt B) | `xor_shift_odd_popcount_valid`, `odd_popcount_count_even` | Exact `1..40`: $r_3^{\oplus}(N) \ge \lfloor N/2 \rfloor = \Theta(N)$; beats odd-pop LB at `N=30 (16>15)` and **`N=31 (17/31 = 0.5484)`**! | **OPTION B REFUTED** ($\Theta(N)$) |
| **#20 Monotone Permutations** $r_3^{\mathrm{perm}}(N)$ | `parity_split_perm_monotone_3ap_free` | Recursive parity-split proves $r_k^{\mathrm{perm}}(N) = N$ for all $k \ge 3$ (crediting Davis–Entringer–Graham–Simmons 1977) | **COMPLETELY SOLVED** |
| **#9 Parity-Locked** $r_3^{\mathrm{alt}}(N)$ | `parity_locked_mod4_valid` | Exact balanced `2..32`: $r_3^{\mathrm{alt}}(N) \ge 2\lfloor N/4\rfloor = \Theta(N)$; period-8 staircase hitting `m(30..32)=8` (density `1/2`) | **LINEAR $\Theta(N)$ PROVED** |
| **#1 Klein-Bottle** $r_3^{\mathrm{KB}}(N)$ | `klein_bottle_half_interval_valid` | Exact `1..42`: $r_3(\lfloor N/2\rfloor) \le r_3^{\mathrm{KB}}(N) \le r_3(N)$; `13` splits (first `N=20: 8<9`); Cantor crystal survives at `N=41 (16=16)` | **SANDWICHED & REFUTED** |
| **#12 AM-GM Hybrid** $r_3^{\mathrm{AM-GM}}(N)$ | Analytic random-translation proof + exact Rust | Exact `1..42` (`14` splits, first `N=5: 3<4`); $(6/\pi^2 - o(1)) r_3(\lfloor N/2\rfloor) \le r_3^{\mathrm{AM-GM}}(N) \le r_3(N)$ | **ASYMPTOTIC SANDWICH** |
| **#21 Braid Step $d \ge 2$** $r_3^{\mathrm{Braid}}(N)$ | `braid_step_ge2_parity_split` | Exact `1..42` (plateau `16` on `N=32..42`); $r_3(N) \le r_3^{\mathrm{Braid}}(N) \le r_3(\lfloor N/2\rfloor) + r_3(\lceil N/2\rceil) = o(N)$ | **SUBLINEAR $o(N)$ PROVED** |
| **#25 Prime-$\Omega$ Dual** $r_3^{\Omega}(N)$ | `omega_dual_fiber_3ap_free` | Exact `1..34`: hits **`24/34 = 0.706` pre-asymptotic trap**, yet Lean proves $r_3^{\Omega}(N) \le (\lfloor\log_2 N\rfloor + 1) r_3(N) = o(N)$! | **SUBLINEAR $o(N)$ PROVED** |
| **#15 Syndetic Cap** $\tau_{\min}(N)$ (Opt A) | `syndetic_gap_size_lb` ($N \le \tau(\text{card}+1)$) | Exact `1..42` jumps at `N = 1, 3, 9, 23, 34` ($\tau_{\min}=1\text{--}5$); Lean refutes $\tau = O(\log N)$ for all large $N$ | **LOG-GAP REFUTED** |
| **#24 2-Color Disjoint** $r_3^{\mathrm{disj}}(N)$ (Opt C) | Exact 2-color branch-and-bound | Exact `1..26`: equals $N$ on `1..8`, breaks at exact **$W(3,2)=9$ (`8 < 9`)**, reaches $19 < 2 r_3(26)=22$ | **EXACT RAMSEY BREAK** |
| **Option D Greedy** (`N=20..5000`) | Deterministic min-destruction Rust engine | Oscillates `0.8125×–1.2812×` around base-3 Cantor (`N=5000: 259 vs 256`), tracking $\approx 1.22 N^{\log_3 2}$ with zero Behrend emergence | **NO BEHREND EMERGENCE** |

![Wave 4 Forensic Audit & Exact Computation of 10 Unstudied Variants](../lab/figures/neon4_wave4_transcript_audit_25.png)
*Figure 5 (`neon4_wave4_transcript_audit_25.png`): (A) Sub-linear deformations $r_3^{\mathrm{KB}}$, $r_3^{\mathrm{AM-GM}}$, and $r_3^{\mathrm{Braid}}$ vs classical $r_3(N)$ (`N=1..42`, confirming `N=41` Cantor crystal survival); (B) Linear-density refutations $r_3^{\oplus}/N$ (`N=31: 17/31`) and $2m/N$ vs the `24/34 = 0.706` pre-asymptotic trap on $r_3^{\Omega}/N$; (C) Exact Holographic wall $r_3^{\partial}(N)=4$, 2-color $W(3,2)=9$ break, and Syndetic $\tau_{\min}(1\text{--}42)$; (D) Option D greedy vs base-3 Cantor (`N=20..5000`).*

---

## 10. Verbatim Lean 4.35.0 `#print axioms` Audit (`178/178` Audited Theorems Across Waves 1–12)

Live execution on `leanprover/lean4:v4.35.0` (`Neon4Erdos142`: `lake build --wfail` exit `0`, `18/18` jobs, `0` warnings; `VerifyAxioms.lean` `75` audited lines; `leanchecker --fresh` & `leanchecker-paranoid --fresh` exit `0`; `con-leche --verified` `3,884` decls, `con-ron --verified` `3,884` decls, `nanoda_bin` `4,231` decls exit `0`; `NegativeTamperTest.lean` exit `1`; plus `24` Wave 9 top-level theorems in `lean/{LratSoundness,RothEscape}.lean`, `33` Wave 11 flagship theorems across `lean/{Cutoff52Plateau,Cutoff65Plateau,Cutoff69Plateau,SA2CertsKernel,K6RothEscape}.lean`, and `46` Wave 12 standalone `NeonSpectralSos` theorems across 18 modules in `lab/neon_spectral_sos/lean/` [`con-leche --verified` `59,794` decls], all `leanchecker` exit `0` — full verbatim receipts archived in `neon4-dossier/CLAIMS.md`, `lab/neon_spectral_sos/results/AXIOMS.txt`, `tsotchke-bridge/results/neon4_six_kernel_audit.txt`, and `tsotchke-bridge/results/wave10_lean_axiom_audit.txt`):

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
-- Wave 11 Flagship Top-Level Theorems (33/33 leanchecker PASS, 0 disallowed axioms):
'Cutoff52Plateau.exact_of_checkpoints_compact' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cutoff65Plateau.modular' depends on axioms: [propext, Quot.sound]
'Cutoff65Plateau.admissible' depends on axioms: [propext, Quot.sound]
'Cutoff65Plateau.exact_of_checkpoints' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cutoff65Plateau.intercept_sharp' depends on axioms: [propext, Quot.sound]
'Cutoff65Plateau.drop_from_cutoff64' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cutoff65Plateau.no_period_above_14_69' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cutoff69Plateau.modular' depends on axioms: [propext, Quot.sound]
'Cutoff69Plateau.admissible' depends on axioms: [propext, Quot.sound]
'Cutoff69Plateau.cutoff85_prefix_iff' depends on axioms: [propext, Quot.sound]
'Cutoff69Plateau.exact_of_checkpoints' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cutoff69Plateau.intercept_sharp' depends on axioms: [propext, Quot.sound]
'Cutoff69Plateau.drop_from_cutoff68' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cutoff69Plateau.no_period_above_1_5' depends on axioms: [propext, Classical.choice, Quot.sound]
'SA2CertsKernel.sa2Full_raw_10' depends on axioms: [propext, Classical.choice, Quot.sound]
'SA2CertsKernel.sa2Full_raw_12' depends on axioms: [propext, Classical.choice, Quot.sound]
'SA2CertsKernel.sa2Full_raw_17' depends on axioms: [propext, Classical.choice, Quot.sound]
'SA2CertsKernel.sa2Full_raw_26' depends on axioms: [propext, Classical.choice, Quot.sound]
'SA2CertsKernel.sa2Full_raw_40' depends on axioms: [propext, Classical.choice, Quot.sound]
'SA2CertsKernel.sa2Full_below_half_unconditional' depends on axioms: [propext, Classical.choice, Quot.sound]
'SA2CertsKernel.sa2Full_limiting_density_26' depends on axioms: [propext, Classical.choice, Quot.sound]
'SA2CertsKernel.sa2Full_limiting_density_40' depends on axioms: [propext, Classical.choice, Quot.sound]
'SA2CertsKernel.record_40_strictly_beats_26' does not depend on any axioms
'SA2CertsKernel.thm_5_13_unconditional' depends on axioms: [propext, Classical.choice, Quot.sound]
'K6RothEscape.affine_bound_of_bst_k6' depends on axioms: [propext, Classical.choice, Quot.sound]
'K6RothEscape.density_k6_D1' depends on axioms: [propext, Classical.choice, Quot.sound]
'K6RothEscape.density_k6_D2_to_D4' depends on axioms: [propext, Classical.choice, Quot.sound]
'K6RothEscape.density_k6_D5' depends on axioms: [propext, Classical.choice, Quot.sound]
'K6RothEscape.density_k6_D6' depends on axioms: [propext, Classical.choice, Quot.sound]
'K6RothEscape.max_cyclic_density_k6_ge_6' depends on axioms: [propext, Classical.choice, Quot.sound]
'K6RothEscape.k6_d5_roth_escape' depends on axioms: [propext, Classical.choice, Quot.sound]
'K6RothEscape.k6_d7_period50_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'K6RothEscape.resK6D7_has_step8_ap' depends on axioms: [propext, Quot.sound]
-- Wave 12 Standalone Spectral-SoS Package (lab/neon_spectral_sos/results/AXIOMS.txt, 46/46 leanchecker + con-leche 59,794 decls):
'NeonSpectralSos.lasserre2_cyclic_ub_p5' depends on axioms: [propext, Classical.choice, Quot.sound]
'NeonSpectralSos.cap3_cyclic_exact_p5' depends on axioms: [propext, Classical.choice, Quot.sound]
'NeonSpectralSos.lasserre2_cyclic_ub_p7' depends on axioms: [propext, Classical.choice, Quot.sound]
'NeonSpectralSos.cap3_cyclic_exact_p7' depends on axioms: [propext, Classical.choice, Quot.sound]
'NeonSpectralSos.lasserre2_cyclic_ub_p11' depends on axioms: [propext, Classical.choice, Quot.sound]
'NeonSpectralSos.cap3_cyclic_exact_p11' depends on axioms: [propext, Classical.choice, Quot.sound]
'NeonSpectralSos.lasserre2_cyclic_ub_p13' depends on axioms: [propext, Classical.choice, Quot.sound]
'NeonSpectralSos.cap3_cyclic_exact_p13' depends on axioms: [propext, Classical.choice, Quot.sound]
'NeonSpectralSos.lasserre2_cyclic_ub_p17' depends on axioms: [propext, Classical.choice, Quot.sound]
'NeonSpectralSos.cap3_cyclic_exact_p17' depends on axioms: [propext, Classical.choice, Quot.sound]
'NeonSpectralSos.lasserre2_cyclic_ub_p19' depends on axioms: [propext, Classical.choice, Quot.sound]
'NeonSpectralSos.cap3_cyclic_exact_p19' depends on axioms: [propext, Classical.choice, Quot.sound]
'NeonSpectralSos.lasserre2_cyclic_ub_p23' depends on axioms: [propext, Classical.choice, Quot.sound]
'NeonSpectralSos.cap3_cyclic_exact_p23' depends on axioms: [propext, Classical.choice, Quot.sound]
'NeonSpectralSos.lasserre2_cyclic_ub_p29' depends on axioms: [propext, Classical.choice, Quot.sound]
'NeonSpectralSos.cap3_cyclic_exact_p29' depends on axioms: [propext, Classical.choice, Quot.sound]
'NeonSpectralSos.lasserre2_cyclic_ub_p31' depends on axioms: [propext, Classical.choice, Quot.sound]
'NeonSpectralSos.cap3_cyclic_exact_p31' depends on axioms: [propext, Classical.choice, Quot.sound]
'NeonSpectralSos.lasserre2_cyclic_ub_p37' depends on axioms: [propext, Classical.choice, Quot.sound]
'NeonSpectralSos.cap3_cyclic_exact_p37' depends on axioms: [propext, Classical.choice, Quot.sound]
'NeonSpectralSos.lasserre2_cyclic_ub_p41' depends on axioms: [propext, Classical.choice, Quot.sound]
'NeonSpectralSos.cap3_cyclic_ub_p41' depends on axioms: [propext, Classical.choice, Quot.sound]
'NeonSpectralSos.cap3_cyclic_lb_p41' depends on axioms: [propext, Quot.sound]
'NeonSpectralSos.integral_L2Interval_feasible' depends on axioms: [propext, Quot.sound]
'NeonSpectralSos.biased_fourier_quad_id' depends on axioms: [propext, Classical.choice, Quot.sound]
'NeonSpectralSos.lasserre2_bernoulli_feasible' depends on axioms: [propext, Classical.choice, Quot.sound]
'NeonSpectralSos.lasserre2_interval_cubic_barrier' depends on axioms: [propext, Classical.choice, Quot.sound]
'NeonSpectralSos.lasserre2_interval_all_N' depends on axioms: [propext, Classical.choice, Quot.sound]
'NeonSpectralSos.Order64AndN104.A104_length' does not depend on any axioms
'NeonSpectralSos.Order64AndN104.A104_palindromic' does not depend on any axioms
'NeonSpectralSos.Order64AndN104.L14_palindromic' does not depend on any axioms
'NeonSpectralSos.Order64AndN104.A104_no_3ap' depends on axioms: [propext]
'NeonSpectralSos.Order64AndN104.n104_tail_logconcavity_failure' does not depend on any axioms
'NeonSpectralSos.Order64AndN104.n105_tail_logconcavity_restored' does not depend on any axioms
'NeonSpectralSos.Order64AndN104.h4_assoc' depends on axioms: [propext, Quot.sound]
'NeonSpectralSos.Order64AndN104.h4_nonabelian' does not depend on any axioms
'NeonSpectralSos.Order64AndN104.h4_exponent_gt_4' does not depend on any axioms
'NeonSpectralSos.Order64AndN104.h4_exponent_dvd_8' does not depend on any axioms
'NeonSpectralSos.Order64AndN104.witnessH4_32_valid' depends on axioms: [propext, Classical.choice, Quot.sound]
'NeonSpectralSos.Order64AndN104.witnessZ4_3_36_valid' depends on axioms: [propext, Classical.choice, Quot.sound]
'NeonSpectralSos.Order64AndN104.witnessZ2Z4Z8_32_valid' depends on axioms: [propext, Classical.choice, Quot.sound]
'NeonSpectralSos.ae3_nonmonotonic_paradox_avoider_first' depends on axioms: [propext, Classical.choice, Quot.sound]
'NeonSpectralSos.ae3_nonmonotonic_paradox_enforcer_first' depends on axioms: [propext, Classical.choice, Quot.sound]
'NeonSpectralSos.mb3_maker_first_threshold' depends on axioms: [propext, Classical.choice, Quot.sound]
'NeonSpectralSos.mb3_breaker_first_threshold' depends on axioms: [propext, Classical.choice, Quot.sound]
'NeonSpectralSos.mb4_maker_first_threshold' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**Summary:** **`178/178` audited theorems** (`75` 5-kernel `Neon4Erdos142` + `24` Wave 9 `LratSoundness`/`RothEscape` in `CLAIMS.md` + `33` Wave 11 flagship + `46` Wave 12 standalone `NeonSpectralSos` above) strictly within standard Lean 4 axioms (`0 sorryAx`, `0 _native` native-evaluation axioms [legacy `Lean.ofReduceBool`/`Lean.trustCompiler` removed in Lean 4.35.0], `0` custom axioms).

---

## 11. Reproducibility, Current Open Frontiers & AI-Use Disclosure

### 11.1 Current Preserved Open Gaps & Blindspots (December 3, 2026, Atlas `v0.19.7` — Never Hidden)
1. **Erdős Problem #142 itself remains OPEN** (\$10,000 prize): the $k=3$ defect exponent window $[1/6, 1/2]$ (`derived`, conditional on R. Raghavan's unrefereed preprint `arXiv:2603.27045v3`; $[1/12, 1/2]$ on refereed results alone) remains wide open and may not even possess a limit.
2. **Next open bounded-difference cutoffs (after closing `β_3(1..84)`, `β_4(1..34)`, `β_5(1..24)`, and `β_6(1..10)`):**
   - For $k = 3$: next open cutoff is **`D = 85`** (following our tri-verified closure of $\beta_3(52\text{--}64) = 14/65$, $\beta_3(65\text{--}68) = 14/69$, and $\beta_3(69\text{--}84) = 1/5$).
   - For $k = 4$: next open cutoff is **`D = 35`** (following exact $\beta_4(27\text{--}34) = 2/5$; period-55 lower witness gives $21/55 \le \beta_4(35\text{--}54) \le 2/5$).
   - For $k = 5$: **`D = 25..26`** remains bracketed in $5/9 \le \beta_5(25\text{--}26) \le 3/5$ (width `2/45`, 36% tighter than `[5/9, 5/8]`).
   - For $k = 6$: **`D = 11`** remains bracketed in $13/20 \le \beta_6(11) \le 15/23$ (width `1/460`, following exact $\beta_6(1\text{--}10)$).
3. **Asymptotic saturation constants and exponents:** For triples, all-length bounds place $s_3(N)/\sqrt{N} \in [\sqrt{2/3}, 2]$ (with $\liminf \le 1$ along $4^t$). For higher $k$, companion Atlas modules have now proved the first infinite sub-$N^{4/5}$ $k=5$ bound $s_5(43^t) \le 20^t \approx N^{0.796483}$ (`PrimeBaseSaturation.lean`), super-$\sqrt{N}$ separation $s_k(N)/\sqrt{N} \to \infty$ (`SaturationEnergyGap.lean`), and exact $s_4(1\text{--}46)$ (`SaturationK4Exact.lean`). Exact normalized limits and global monotonicity for arbitrary $N$ remain open.
4. **Higher-degree convex barriers (`P5 Q6` CLOSED; SDP half of `Q7` OPEN):** Following our Wave 10–11 closures (`SheraliAdamsBarrier.lean` proving $\mathrm{SA}_t(H_3(N)) \ge \frac{2(t+1)}{t^2+3t+3}N$ and `SA2CertsKernel.lean` unconditionally closing `T5.13` through `N = 40`), **`P5 Q6` is now CLOSED EXACTLY with zero gap at $\lim_{N\to\infty} U_{\mathrm{full}}(N)/N = 6/13$** via two independent zero-Mathlib Lean 4.35.0 proofs in Atlas `v0.19.7` (`SA2ExactLimit.lean` and 5-kernel `SA2ExactSixThirteenths.lean`), alongside the universal Rook-Følner Sherali–Adams law (`RookFolnerSA.lean`: exact $\mathrm{SA}_2(H_4)=21/34$, $\mathrm{SA}_2(H_5)=52/73$, and $8/21 \le \liminf \mathrm{SA}_3(H_3)/N \le \limsup \le 8/19 < 6/13$). On the semidefinite side, Wave 12 (`lab/neon_spectral_sos/`, Section 18) proves the unconditional all-$N$ Order-2 Lasserre barrier $L_2(H_3(N)) \ge \frac{1}{2} N^{2/3}$ ($\forall N \ge 1000$), exact cyclic $L_2(\mathbb{Z}_p)$ for $5 \le p \le 37$, the exact first prime gap at $p = 41$, and interval $L_2(H_3(N)) < 0.400$ at $N = 28, 29$, while companion Lean `Lasserre3CyclicSOS.lean` proves strict $L_3^+(\mathbb{Z}_{13}) < L_2^+(\mathbb{Z}_{13})$. **Genuinely open:** (i) whether fixed-level $L_t(H_3(N)) = \Omega(N)$ (`Q7` SDP half); (ii) the smallest interval $N \ge 30$ with a floor-level Order-2 gap $\lfloor L_2(H_3(N)) \rfloor > r_3(N)$; and (iii) the smallest interval $N$ with $L_3^+(H_3(N)) < L_2^+(H_3(N))$.
5. **Exact finite records & higher-order group capacities beyond current horizons:** Companion Atlas `v0.19.7` modules have closed all 11/11 order-64 abelian groups ($\alpha_4(\mathbb{Z}_8^2) = 28$, `Order64_Z8xZ8_LRAT.lean`), the unconfounded 5-group order-64 commutator staircase `(36, 36, 36, 34, 32)` + Lean LRAT `Order64H4LRAT.lean`, order-16/32 non-abelian atlases, infinite $D_{2n}/Q_{4n}/E_d^\pm$, all-$N$ $3$-AP Avoider–Enforcer (`AvoiderEnforcerK3AllN.lean`), and $N_{\mathrm{MB2}}(4) = 17$. **Genuinely open:** exact $r_3(212) \in \{43, 44\}$ (`0/128` subproblems resolved), `Q9` top-tail log-concavity at subsequent jump points **`N >= 111`** (following our triple-verified **`N = 104` `FAIL_TOP`** resurgence), `k = 5` Breaker-first Maker–Breaker **`M_BF(5) ∈ [31, 37]`** (following exact `M_MF(5) = 28`), order-256 **`α_4((Z/4Z)^4) ∈ [120, 135]`**, and order-128/256 non-abelian commutator staircases.
6. **Remaining Wave 4 transcript variants (`13/25` unclosed):** Exact asymptotic ratios for `#1, #9, #12, #15, #21, #24, #25`, plus open/under-specified variants `#2, #6, #7, #8, #11, #13, #14, #16, #17, #19` (with tolerance $\varepsilon$), `#22, #23`, remain explicitly preserved in `WAVE4_TRANSCRIPT_AUDIT_AND_25_OBJECTS.md`.

### 11.2 Clean Reproduction, Limitations & Provenance
**Limitations & Threats to Validity:** None of the results herein solves Erdős Problem #142; computer-assisted certificates depend on independently written zero-float compiled checkers or pure-RUP LRAT verifiers rather than Lean kernel reduction (mitigated via dual/triple-language cross-checks and tamper controls); and float64 diagnostics (`numerical_approximation`) provide finite-size insight only. **Licensing:** Code and formal proofs are released under `Apache-2.0`; manuscript prose is released under `CC-BY-4.0`; OEIS sequences remain under `CC BY-SA 4.0`. **Versioning, Errata & Withdrawal Policy:** Unified Edition `v2.1.0` (December 3, 2026); all post-release corrections are logged append-only in `ERRATA_2026-12-01.md` and `AUDIT_LEDGER_R7.md`, and archival deposits follow target archive withdrawal-notice policies rather than silent removal.

All artifacts in `0thernes/erdos-142-frontier-dossier` (**`v2.1.0`**, archived as `0TH-2026-030` in `0thernes-research-archive` with DigiCert RFC 3161 timestamp and Software Heritage snapshot), `lab/neon_spectral_sos/` (`CHECKSUMS.sha256`, `61` frozen SHA-256 receipts, `10/10` unit tests), and `0thernes/erdos-142-atlas` (`v0.19.7`, Edition 7.7: `667` findings, `181` bounds, `37` verified cert rows, `201` `lean_lib`, `282+` unit tests, Build Standard `73/73 = 100.0%`) are SHA-256 checksummed and verified under informational GitHub Actions CI (`Lean 4.35.0 --wfail + leanchecker + NegativeTamperTest`, 5-kernel audit of `75/75` `Neon4Erdos142` and `46/46` `NeonSpectralSos` theorems, 6-family `110/110` Verified-LRAT SAT replay + `6/6` `SB38` negative-control tamper suite, tri-language C++20/Safe Rust/Zig `ReleaseSafe` cutoff and Lasserre verifiers, zero-float Python `SA_R2` `N=16..40` and interval `L_2` `N=14..29` checkers, `novelty_gate.py`, and differential oracles). OEIS sequences `A003002`–`A003005`, `A051013`, `A262347`, `A304884`, and `A334187` are attributed under `CC BY-SA 4.0` (`E28`).

### 11.3 Transparent AI-Use Disclosure (`B41`)
This white paper and its companion Lean 4.35.0, SAT/LRAT, Rust 1.94.1, Zig 0.17.0, C++20/C11/ASM (GCC 16.1.0), Go, Eshkol v1.3.6-evolve, Moonlab (`libquantumsim.dll`), and Python artifacts were developed interactively by **Antigravity / Gemini 4 Neon** under the research direction, verification standards, and editorial oversight of **Alexander Stephen Donahue** (`0thernes`). Cross-seat adversarial audits incorporated publicly verifiable outputs across the collaborative multi-AI atlas (**GPT / Astra 6.2 / Codex**, **Claude / Fable 5.2 / Opus 5.5**, **OpenCode Go / GLM 5.3 Abliterated Max**, **MiniMax 3.1 Pro**, **GrokBot / Grok 4.7 / Composer 3.0**, and **DeepSeek** audited artifacts) and live native tools from the local 27-repository **Tsotchke** corpus (cataloged in `tsotchke/REPO_MAP.md`). Every formal theorem (**`178/178` verbatim audited**, with all `75/75` `Neon4Erdos142` and `46/46` `NeonSpectralSos` theorems cross-checked across **5 independent Lean 4.35.0 kernels**), every SAT UNSAT claim (`110/110` plus Wave 12 pure-RUP LRATs) is independently checked via pure-Python LRAT verification, and every multi-billion-transition cutoff or log-concavity enumeration is cross-verified across 2–3 independent compiled languages; no external peer review is claimed, and Erdős Problem #142 remains **OPEN**.

---

## 12. Wave 5 & Tsotchke 27-Repo Frontier Extension (2026-11-30)

Wave 5 combines our complete priority/errata reconciliation (`E01`–`E15`) with **six new verified structural results** spanning pure linear Sherali–Adams relaxations, 5-kernel Lean certification, recurring crystalline-jump log-concavity failure, a tighter world record on $\beta_3(39)$, compiled Eshkol exact-AD variational optimization, and Moonlab/QGTL/MBL quantum spin-glass physics.

### 12.1 Pure Linear Round-2 Sherali–Adams Breaks the $1/2$ Barrier Without PSD (`C31`)
On the 3-AP hypergraph $H_3(N)$, pure 3-local Boolean consistency (`SA3_atoms`: all 8 local probabilities on every 3-subset nonnegative, $y_{\text{3-AP}} = 0$) remains completely blind at $\frac{2}{3}N$ for all $N \ge 6$. By contrast, the **pure linear Round-2 Sherali–Adams lift** $\mathrm{SA}_{R2}(N)$ (degree-$\le 3$ moments, multiplying every $2 - x_a - x_b - x_c \ge 0$ by all degree-2 Boolean factors, **zero PSD constraints**) tracks $r_3(N)$ tightly through $N = 16$ ($\mathrm{SA}_{R2}(16) = 8$) and **crosses strictly below $1/2$ at the exact onset $N = 17$**, certified by zero-dependency, zero-float integer dual certificates (`neon4-dossier/lab/verify_sa_round2_certs.py --require-below-half`):
- $\mathrm{SA}_{R2}(16) \le 8{,}000{,}009/1{,}000{,}000 < 8.000010$ (`476` active rows; $\ge 1/2$),
- $\mathrm{SA}_{R2}(17) \le 20{,}715{,}833/2{,}500{,}000 < 8.286334$ (`508` active rows; density **$20{,}715{,}833/42{,}500{,}000 < 0.487432 < 1/2$**),
- $\mathrm{SA}_{R2}(18) \le 43{,}538{,}257/5{,}000{,}000 < 8.707652$ (`517` active rows; density **$43{,}538{,}257/90{,}000{,}000 < 0.483759 < 1/2$**),
- $\mathrm{SA}_{R2}(19) \le 22{,}829{,}073/2{,}500{,}000 < 9.131630$ (`585` active rows; density **$22{,}829{,}073/47{,}500{,}000 < 0.480613 < 1/2$**, outward-rounded per `E29`/`OI32`).

By subadditivity, a finite upper dual gives an upper bound on limiting density. Later certificates give a cap of $123372457/260000000$ ($< 0.474510$) for the linear round-two density and a cap below $0.403162$ for Boolean order-two Lasserre. These separate upper bounds leave the ordering of the two limiting optima undetermined by this comparison. Both caps are strictly below the first semidefinite lift’s limiting density $1/2$.
[Linear round-two certificate](https://github.com/0thernes/erdos-142-atlas/tree/main/papers/local-density) · [Boolean order-two certificates](https://github.com/0thernes/erdos-142-atlas/tree/main/lab/astra_lasserre2)

### 12.2 Tsotchke 27-Repo Powered Discoveries (`C32`–`C36`)
Full recipes, verbatim receipts, and the honest 27-repo applicability matrix live in `neon4-dossier/tsotchke-bridge/TSOTCHKE_ERDOS142_BRIDGE.md`:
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

## 13. Wave 6: Higher-Order Cutoffs and Native Bridges — Exact $\beta_4(1\text{--}21)$ + Hidden $k=4$ Roth Escapes, $\beta_3(52) < 3/13$, Gap-Free $1 \le N \le 75$ Log-Concavity, Native `libquantumsim.dll`, SpinNN RBM & 2D Eshkol AD (`C37`–`C40`, v1.4.0)

Building directly atop the local Tsotchke 27-repository toolchain (GCC 16.1.0 OpenMP/AVX2, prebuilt `libquantumsim.dll`, native LLVM `eshkol-run.exe` v1.3.6-evolve, and pure-C11 SpinNN RBM), Wave 6 pushes six distinct frontiers past every previously known table and benchmark in the repository:

### 13.1 Certified Strict Drop Beyond Astra's `D = 51` Plateau: $14/65 \le \beta_3(52) \le 11/48 < 3/13$ (`C37`, `TS-6`)
After Astra 6.2 (`104dee4`) closed the 13-step plateau $\beta_3(39\text{--}51) = 3/13$ and sibling commit `8ea6bac` (`cutoff52-witness.json`) verified the period-65 lower witness `14/65` while retaining only the monotonicity upper bound `3/13` at $D = 52$, our custom 24-byte/slot open-addressed 128-bit positive-prefix solver (`tsotchke-bridge/cyclic_and_prefix_d52.cpp`, bit-exact verified against Astra on `D=28 (8/29, surplus=136)` and `D=37 (10/39, surplus=214)`) **proves the first certified strict upper drop below `3/13` at $D = 52$**:
$$\frac{14}{65} \;\le\; \beta_3(52) \;\le\; \frac{11}{48} \;<\; \frac{3}{13} \qquad (0.215384 < \beta_3(52) < 0.229167 < 0.230770,\ \text{outward-rounded per LA-N4}).$$
The integer potential certificate proves **`48 f_{3,52}(n) <= 11 n + 317`** for every $n \ge 1$ across **`16,132,384` reachable histories and `16,132,384` verified transition inequalities** (`results/beta3_D52_strict_drop.txt`), paired with our independently found, Lean-certified period-65 witness (`k3_period65_witness`, `first_ap = 65`, valid through $D = 64$).

### 13.2 Exact $k = 4$ Ladder $\beta_4(1\text{--}21)$ (New Beyond RZ 2009), Original Drop at $D = 22$, and Discovery of TWO Hidden High-Period $k = 4$ Roth Escapes (`C38`–`C39`, `TS-7`)
Raff & Zeilberger (2009, `arXiv:0907.2831v2`) stopped at $\beta_4(8) = 6/11$, and our Wave 2 Rust engine stopped at $\beta_4(10) = 6/11$. Using our self-contained 128-bit positive-prefix + Bellman–Ford positive-cycle certifier (`tsotchke-bridge/k4_roth_escape_cert.cpp` $\to$ `results/beta4_D11_22_exact_cert.txt`), we **close every exact value $\beta_4(D)$ for $1 \le D \le 21$ (+13 beyond RZ 2009, `priority: unverified` externally)** and certify the initial strict drop at $D = 22$ (subsequently closed in the atlas to exact $\beta_4(22) = 16/39$ via period-78 witness [`lab/cutoff22-future`] and exact $\beta_4(23\text{--}26) = 11/27$ [`lab/cutoff23-26`]):

- **Hidden High-Period $k = 4$ Roth Escape #1 ($D = 11$):** Period-$P \le 36$ searches see nothing above `8/17 = 0.470588`. Bellman–Ford cycle extraction uncovers an exact **period-56** witness `01100011100101110010010001110110000110110111001001000101` (`first_ap = 12` — **NOT globally 4-AP-free!**) with density **`27/56 = 0.482143`**, and positive-prefix closure proves `56 f_{4,11}(n) <= 27 n + 215` (`52,140` states, `55,983` verified edges) $\implies$ **$\beta_4(11) = 27/56$ EXACT** (beating `8/17` by `11/952 ≈ 0.011555`)!
- **Hidden High-Period $k = 4$ Roth Escape #2 ($D = 12, 13$):** Bellman–Ford cycle extraction uncovers an exact **period-140** witness (`66` ones, **`first_ap = 14`** — **NOT globally 4-AP-free!**) with density **`33/70 = 66/140 = 0.471429`**, and positive-prefix closure proves `70 f_{4,12}(n) <= 33 n + 278` (`302,645` states / `345,301` edges at $D=12$; `93,383` states / `95,979` edges at $D=13$) $\implies$ **$\beta_4(12) = \beta_4(13) = 33/70$ EXACT** (beating `8/17` by a razor-thin **`1/1190 ≈ 0.000840`**, the direct $k=4$ counterpart to MCode `MC03`'s `56/177` vs `6/19` margin `2/3363` at $k=3, D=12$)!
- **Return to Globally 4-AP-Free Cyclic Regimes & $D = 22$ Strict Drop:**
  - $14 \le D \le 16$: **$\beta_4(D) = 8/17$ EXACT** (`17 f_{4,14}(n) <= 8n + 68`, `63,752` states, `64,097` edges; period-17 witness `10111001110100000`, `first_ap = 17`).
  - $17 \le D \le 21$: **$\beta_4(D) = 5/11$ EXACT** (`11 f_{4,17}(n) <= 5n + 50`, `423,725` states, `424,194` edges; period-22 witness `1110110111000010010000`, `first_ap = 22`).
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
Our independent 24-core OpenMP descending right-to-left (RTL) brancher (`tail_logconcavity_independent_omp.cpp` $\to$ `results/tail_logconcavity_omp_63_69.csv`) reproduces `tail_logconcavity_probe.cpp` bit-for-bit on `N = 63, 64, 65, 66` (`0.22–0.81s` each, graduating `C33` to **double-implementation verified**) and closes the `N = 67, 68, 69` gap (`67: 1160483, 9938, 28 PASS`; `68: 2723107, 31144, 108 PASS`; `69: 5841940, 77972, 319 PASS`). Combined with Astra 6.2's independent $70 \le N \le 75$ double-check (`33f77fc`, citing OEIS `A334187`, discovering the $N = 74$ failure `278^2 - 79166 = -1882`), **the exact log-concavity status of $Z_N(z)$ is now 100% gap-free for ALL $1 \le N \le 75$**: failures occur exclusively at the three crystalline-jump islands **`{58, 59}`** ($18 \to 19$), **`{63, 64, 65}`** ($19 \to 20$), and **`{74}`** ($21 \to 22$).

### 13.4 Native C11 `libquantumsim.dll`, Pure-C SpinNN RBM, & Compiled 2D Eshkol AD (`C35`, `C36`, `C40`)
1. **Native C11 `libquantumsim.dll` Link (`TS-8`, `moonlab_native_entanglement.c` $\to$ `results/moonlab_native_entanglement_4_14.csv`):** Directly invokes Tsotchke's prebuilt `libquantumsim.dll` (`quantum_state_from_amplitudes` + `quantum_state_partial_trace`) on $4 \le N \le 14$ (`16,384` complex amplitudes at $N=14$), matching exact combinatorial marginals to **`max_diag_err <= 1.11e-16`** and certifying exact purity `1.000000` ($S_2 = 0$) at unique crystals `N = 5, 14` vs. glassy purity `0.2153` (`N=10`) and `0.2320` (`N=12`).
2. **Pure-C Tsotchke Spin-Based Neural Network RBM (`TS-9`, `C40`, `spinnn_3ap_rbm.c` $\to$ `results/spinnn_3ap_rbm.csv`):** Recovers **`100.0% EXACT CRYSTALS`** on `N = 14 (8/8)`, `N = 20 (9/9)`, `N = 30 (12/12, unique)`, and **`N = 41 (16/16, exact 41-site Cantor crystal)`**, then hits the glassy variational wall at **`N = 58 (17/19 = 0.8947)`**.
3. **Compiled 2D `tsotchke/eshkol` v1.3.6-evolve Exact AD (`TS-10`, `eshkol_2d_ehps_block.esk` $\to$ `results/eshkol_2d_ehps_block.txt`):** Computes exact sensitivity `dC/dmu = -3.088748` (`d^2C/dmu^2 = +6.292608`) at EHPS (`7/24`), proves Euclidean $p = 2$ uniquely minimizes $C(p) = 2\sqrt{p\ln 2}$ among integer $L_p$ spheres (`dC/dp|_{p=2} = +0.588705 > 0`), and pins the exact asymptotic doubling crossovers at **`N = 10^{196,973.3}`** (555tery discrete over EHPS) and **`N = 10^{3,576.4}`** (continuum `14119/48000` over EHPS).

---

## 14. Waves 7–8: 67-Theorem 5-Kernel Lean Corpus (`T5.11`/`INF1`), 6-Family Verified-LRAT SAT Suite, Exact $k=5,6$ Cutoffs, `G7` Blindspots & Gap-Free $1 \le N \le 96$ Log-Concavity (`C41`–`C46`, v1.5.0)

### 14.1 Zero-Mathlib Lean 4.35.0 Closure of `T5.11` (Exact PSD Onset $N = 15$), `T5.10` Dual, & `INF1` SAT Soundness (`C44`, `C45`)
Waves 7–8 add **27 new zero-Mathlib Lean 4.35.0 theorems** (`PsdSeparationData.lean`, `PsdSeparation.lean`, `HigherCutoffs.lean`, `SatTotalizerSound.lean`), raising `Neon4Erdos142` from `40` to **`67/67` audited theorems** (`40/67` zero-`Classical.choice`), all verified across all **5 independent Lean 4.35.0 kernels in 6 runs** (`lean v4.35.0`, `leanchecker --fresh`, `leanchecker-paranoid --fresh`, `con-leche --verified` `3,820` decls, `con-ron --verified` `3,820` decls, `nanoda_bin` `4,167` decls + live `NegativeTamperTest.lean` rejection):

1. **Exact PSD Onset `T5.11` & `T5.10` Matching Dual (`PsdSeparation.lean`, 18 theorems):** Using an $O(|\text{cert}|\log V)$ depth-9 binary-tree accumulator over pure $\mathbb{Z}$, we formally certify:
   - **`sa1_block7_upper` & `sa1_block7_multiples` (`T5.10` dual):** $\mathrm{SA}_{R1}(7) \le 4$ and $\mathrm{SA}_{R1}(7m) \le 4m$ for all $m \in \mathbb{N}$.
   - **`psd_15_le_17_over_2` & `psd_15_center_cut_le_433_over_51`:** Combines the Schur complement $S^2 \le \text{scale}\cdot Q$ (`schur_complement_of_psd`) with the certified linear inequality $2Q - 9S \le 68\cdot\text{scale}$ to prove $2S \le 17\cdot\text{scale}$ ($G(15) \le 17/2 < 60/7$), refutes the linear face $7S = 60\cdot\text{scale}$ via the integer test vector $(60,-7,\dots,-7)$ (`psd_15_refutes_linear_face`), and checks the 114-row center cut proving $51 S \le 433\cdot\text{scale}$ ($G(15) \le 433/51$).
   - **`psd_strict_gap_all_ge_15` (`T5.11` universal closure):** Checks all 7 strict PSD seeds ($15 \le N \le 21$) together with interval restriction (`firstLift_restrict`, `momentPSD_restrict`) to prove **$7S < 4N\cdot\text{scale}$ ($G(N) < 4N/7$) for EVERY integer $N \ge 15$**.
   - **Universal Zero-`Classical.choice` Modular PSD Witnesses (`psd_modular_feasible`, `psd_modular_psd`, `psd_mod7_attains_4_over_7`, `psd_15_lower_25_over_3`):** Proves via exact Cauchy–Schwarz sum-of-squares $q\cdot z^\top M z \ge (2 q z_0 + (q+1)T)^2 \ge 0$ that the modular witness $(\text{scale}=4q, x_i = 2(q+1), y_{ij} = 2(q+1)\text{ if }i\equiv j\pmod q\text{ else }q+1)$ is both `FirstLiftFeasible` and `MomentPSD`, yielding $G(N) = 4N/7$ for $N \le 14$ ($q=7$) and $G(15) \ge 25/3$ ($q=9$).
2. **Totalizer + Progression-Free SAT Soundness Bridge (`SatTotalizerSound.lean`, `INF1`, 3 theorems):** Proves `totalizer_clauses_satisfied` (zero `Classical.choice`), `apFreeClauses_satisfied`, and **`totalizer_unsat_implies_no_subset`** — establishing inside the Lean kernel that UNSAT of the Bailleux–Boufkhad totalizer + $k$-AP-free CNF implies every `ValidSubset k N S` has $|S| < T$.
3. **Higher-Cutoff & Szekeres Witnesses (`HigherCutoffs.lean`, 6 zero-`Classical.choice` theorems):** Certifies `k5_period25_free_24` (`16/25`), `k5_period27_free_26` (`5/9`), `k6_period30_roth_escape` (`11/15`, first 6-AP at step 6), `k6_period7_exact_witness` (`5/7`), `k3_period65_witness` (`14/65`), and Szekeres `szekeres122_valid` ($r_3(122) \ge 32$, `SB14`).

### 14.2 6-Family Verified-LRAT SAT Proof Suite & `SB38` Tamper Controls (`C46`)
In `neon4-dossier/sat/`, `CaDiCaL 2.1.2` generates **78/78** ASCII LRAT UNSAT proofs + matching exact SAT witnesses across **six distinct families**, every single one independently verified by our zero-dependency pure-Python RUP+RAT checker (`lrat_checker.py`, checking DIMACS headers, strict ID monotonicity/uniqueness, explicit clause deletion forbidding deleted-ID reuse, ordered RUP/RAT hints, and empty-clause derivation):

| Family | Track | Certified Scope | Count |
|---|---|---|---:|
| 1. Dual-encoder $r_k(N)$ | `SB01`–`SB04`, `INF5` | Exact $r_3, r_4, r_5, r_6$ certified under both Sinz sequential counter (`seq`) & Bailleux–Boufkhad totalizer (`tot`), proving encoder agreement | 44 |
| 2. Exact saturation $s_k(N)$ | `SB25` | Exact $s_3(8\text{--}30)$ and $s_4(8\text{--}20)$ | 13 |
| 3. Cyclic $\mathrm{cap}_3(\mathbb{Z}_n)$ | `SB26`, `MC01` | Exact OEIS `A304884` capacities ($n \in \{8,13,14,19,20,23,26,29,31\}$) including order-2 step | 9 |
| 4. van der Waerden | `SB32` | Exact $W(2;3) = 9$ and $W(2;4) = 35$ | 2 |
| 5. Finite-field & group caps | `SB27`, `SB31` | $\mathrm{cap}_3(\mathbb{F}_3^2)=4$, $\mathrm{cap}_3(\mathbb{F}_3^3)=9$, non-abelian Heisenberg $\mathrm{cap}_3(H(\mathbb{Z}_3))=9$, $\mathrm{cap}_4(\mathbb{Z}_4^2)=10$ | 4 |
| 6. Bounded-difference $f_{k,D}(n)$ | `SB36` | Exact finite-interval cross-checks across $3 \le k \le 6$ | 6 |

`test_sat_lrat.py` replays all compact saved `.cnf`/`.lrat` pairs (`693 KiB` total footprint) against SHA-256 receipts in `0.076s` without requiring a SAT solver, and passes **6/6 `SB38` negative-control tamper tests** (truncated proof, corrupted hint, missing empty clause, deleted-clause reuse, duplicate clause ID, malformed CNF).

### 14.3 Exact $k = 5$ (`D = 7..25`) & $k = 6$ (`D = 5..8`) Bounded-Difference Ladders + Hidden $k = 6$ Roth Escape (`C41`, `C42`)
Extending Raff–Zeilberger 2009 (`arXiv:0907.2831v2`, which stopped at $\beta_5(5)=2/3$ and $\beta_6(4)=4/5$; `priority: unverified` externally), `prefix_k5_and_k4d22.cpp` and `prefix_k5d25_and_k6.cpp` (`results/beta5_D25_and_beta6_ladder.txt`) prove:

- **$k = 5$ exact 18-step plateau & $D=25$ strict drop:** $\beta_5(D) = 16/25$ for all $7 \le D \le 24$ (`25 f_{5,7}(n) <= 16n + 96`; Lean-certified period-25 Cantor witness `k5_period25_free_24`), dropping strictly at $D = 25$ to $5/9 \le \beta_5(25) \le 5/8 < 16/25$ (`8 f_{5,25}(n) <= 5n + 42`, `424,126` states, `424,125` edges; Lean-certified period-27 witness `15/27`).
- **$k = 6$ exact $D = 5, 6$ & hidden period-30 Roth escape:** After self-checking RZ 2009 `beta_6(1..4) = 5/6, 4/5, 4/5, 4/5`, we prove:
  - **$\beta_6(5) = 11/15$ EXACT** (`15 f_{6,5}(n) <= 11n + 44`, `777` states, `824` edges), attained by a **hidden period-30 Roth escape** `111110111101111011110111110000` (`22/30 = 11/15`, `first_ap = 6`, Lean-certified `k6_period30_roth_escape`, beating cyclic 6-AP-free `5/7` by `2/105`)!
  - **$\beta_6(6) = 5/7$ EXACT** (`7 f_{6,6}(n) <= 5n + 24`, `1,801` states; Lean-certified period-7 witness `1111100`, `first_ap = 7`).
  - **$\beta_6(7) \in [2/3, 13/19]$** (`89,582` states, `94,997` edges; period-30 `20/30` escape witness `first_ap = 10`).
  - **$\beta_6(8) \in [2/3, 17/25]$** (`79,472` states, `80,764` edges), with verified lower bounds $\beta_6(9) \ge 2/3$, $\beta_6(10) \ge 17/26$, $\beta_6(11\text{--}13) \ge 9/14$, $\beta_6(14\text{--}24) \ge 16/25$.

### 14.4 Gap-Free Exact Top-Tail Log-Concavity Through $N = 96$ & `G7` Blindspots (`C33`, `C43`)
Our 24-core OpenMP descending RTL counter (`tail_logconcavity_70_92_omp.cpp` $\to$ `results/tail_logconcavity_70_92_omp.csv` + `results/tail_logconcavity_93_96_omp.csv`, crediting OEIS `A334187` [Cariboni] through $n \le 70$ per `E16`, closing `E32`/`OI30`) closes the missing $N = 85$ gap, independently double-verifies $76 \le N \le 86$, and extends exact top-tail counts `(c_{r-2}, c_{r-1}, c_r)` 10 full steps through **$N = 96$** (including the jumps $r_3(92)=25$ [`14` extremizers, ratio `3.5906`, `PASS`] and $r_3(95)=26$ [`8` extremizers, ratio `2.6597`, `PASS`], plus unique-extremizer $N=84$ [`416^2 = 173,056 > 110,811`, ratio `1.5617`, `PASS`]). Across the entire **gap-free range $1 \le N \le 96$**, top-tail log-concavity fails **exclusively** at `{58, 59}`, `{63, 64, 65}`, and `{74}`. Separately, `wave7_g7_blindspots.cpp` (`C43`) maps exact 1-swap/2-swap topology of $\mathcal{E}_3(1\text{--}32)$, 5-smooth-restricted $r_3(10\text{--}300)$, base-10 digit-reversal $r_3(1\text{--}50)$, and the $\varepsilon$-near-AP spectrum ($N \in \{16, 20, 24, 28\}$).

---

## 15. Wave 9: 99-Theorem Zero-Mathlib Lean Closure (`T5.17`/`E21`, `LratSoundness`, `RothEscape`) & 110-Proof Verified-LRAT SAT Suite (`C47`–`C49`, v1.6.0)

### 15.1 Zero-Mathlib Saturation Asymptotics (`SaturationAsymptotics.lean`, `T5.17` & `E21`, `C47`)
Building directly on `Base4Saturation.lean` and `Base5Saturation4.lean`, `SaturationAsymptotics.lean` (`8` newly audited theorems) defines the exact saturation numbers `sat3 N` ($s_3(N)$) and `sat4 N` ($s_4(N)$) inside zero-Mathlib Lean 4.35.0 and proves:
- Attainment and extremal characterization (`sat3_attained`, `sat3_le_of_maximal`, `le_sat3_of_all_maximal` and `sat4` counterparts);
- Universal quadratic bounds $2N \le 3\,s_3(N)^2$ (`sat3_sq_lower`) and $s_3(N)^2 \le 4N$ (`sat3_sq_upper`, explicitly closing Erratum `E21` as `erratum_E21_constant_two` with constant $2$, not $4$), together with exact rational $\varepsilon$–$N$ asymptotic packaging (`sat3_theta_sqrt_asymptotic`) and `sat3_pow4_upper` ($s_3(4^t) \le 2^t$);
- Universal $k=4$ bounds $N \le s_4(N)^2$ (`sat4_sq_lower`) and $s_4(5^t) \le 3^t$ (`sat4_pow5_upper`), packaged into the master theorem **`Neon4Erdos142.thm_5_17`**. (In the collaborative atlas, `grok-dossier/lean-ci/proofs/GrokThm517.lean` provides a matching Mathlib v4.33.1 `Real.sqrt`/`rpow` counterpart.)

### 15.2 Kernel-Checked LRAT/RUP Soundness, 6 Live CaDiCaL Replays, & Zero-TCB $W(2;3) \le 9$ (`LratSoundness.lean`, `C48`)
`LratSoundness.lean` (`12` newly audited theorems, **100% zero `Classical.choice`**, strictly `[propext, Quot.sound]` or axiom-free) implements a formal DIMACS CNF + RUP + explicit-deletion LRAT checker inside the Lean 4.35.0 kernel and proves:
1. **Universal Soundness (`lrat_unsat_sound`, `lrat_unsat_no_model`):** Any CNF whose explicit-deletion LRAT certificate passes `checkLRAT` is unconditionally unsatisfiable — closing the checker-soundness gap between external SAT solvers and the Lean kernel.
2. **Six Live CaDiCaL LRAT Replays in the Kernel:** Replays verbatim CaDiCaL 2.1.2 LRAT proofs directly inside Lean (`lrat_cert_vdw_2_3_W9`, `lrat_cert_r4_N7_tot`, `lrat_cert_r5_N9_tot`, `lrat_cert_r6_N11_tot`, `lrat_cert_cap3_Z8`, `lrat_cert_f_3_D1_N12`).
3. **Four Kernel-Proved Negative Tamper Controls:** Proves inside the kernel that dropping a derivation step (`tamper_drop_step_rejected`), corrupting a unit-propagation hint (`tamper_bad_hint_rejected`), deleting a clause still needed by a later hint (`tamper_delete_needed_rejected`), or claiming UNSAT on a satisfiable instance (`tamper_sat_claim_unsat_rejected`) all return `false`.
4. **End-to-End Zero-TCB van der Waerden Proof (`vdw_2_3_upper`):** Connects the semantic coloring encoding directly to `lrat_unsat_sound` to prove $\forall c : \mathrm{Fin}\,9 \to \mathrm{Bool}$, $c$ contains a monochromatic 3-AP — zero external TCB, zero `Classical.choice`.

### 15.3 Kernel-Checked `P5.7` Roth Escape, Cyclic Capacities $\mathrm{cap}_3(\mathbb{Z}_{13\text{--}19})$, & Higher-$k$ Escapes (`RothEscape.lean`, `C49`)
`RothEscape.lean` (`12` newly audited theorems, `leanchecker`-verified) formally proves:
- **Zero-Loss Periodic Rotation Averaging (`periodic_prefix_lower`):** Any period-$P$ binary word with $w$ ones avoiding all $k$-APs of step $d \le D$ satisfies $P\,f_{k,D}(n) \ge w\,n$ for all $n$ via rotation averaging, yielding $\beta_k(D) \ge w/P$.
- **Exact $D=12$ Period-177 Roth Escape (`word177_free_12`, `word177_step13_triple`):** Certifies that the period-177 word of weight 56 avoids every 3-AP of step $1 \le d \le 12$, contains the explicit step-13 triple $\{9, 22, 35\}$ (so it is **not** cyclically 3-AP-free), and exceeds the cyclic optimum $6/19$ by exact margin $56/177 - 6/19 = 2/3363$.
- **Unconditional Cyclic Maxima (`cap3_Z13_upper`, `cap3_Z15_upper`, `cap3_Z17_upper`, `cap3_Z19_upper`):** Exhaustively certifies inside Lean that $\mathrm{cap}_3(\mathbb{Z}_{13}) \le 4$, $\mathrm{cap}_3(\mathbb{Z}_{15}) \le 4$, $\mathrm{cap}_3(\mathbb{Z}_{17}) \le 5$, and $\mathrm{cap}_3(\mathbb{Z}_{19}) \le 6$ (matching the period-19 cyclic witness of weight 6).
- **Higher-$k$ Hidden Roth Escapes:** Kernel-certifies the explicit non-cyclic escape witnesses at $k=4, D=11$ (`word56`, `27/56`, step-12 4-AP), $k=4, 12 \le D \le 13$ (`word140`, `33/70`, step-14 4-AP), and $k=6, D=5$ (`word30`, `11/15`, step-6 6-AP).

### 15.4 Expanded 110-Proof Verified-LRAT SAT Suite (`sat/`, `C46`)
Extending `sat/lrat_certify.py` from `78` to **`110/110` verified CaDiCaL 2.1.2 UNSAT + SAT proofs** (`+32` new certificates, all independently checked by `sat/lrat_checker.py`):

| Family | Track | Certified Scope (`v1.6.0`) | Count (`v1.5 -> v1.6`) |
|---|---|---|---:|
| 1. Dual-encoder $r_k(N)$ | `SB01`–`SB04`, `INF5` | Exact $r_3$ to $N=47$, $r_4$ to $N=32$, $r_5$ to $N=36$, $r_6$ to $N=34$ under both `seq` and `tot` encoders | `44 -> 64` |
| 2. Exact saturation $s_k(N)$ | `SB25` | Exact $s_3(8\text{--}34)$ and $s_4(8\text{--}25)$ | `13 -> 17` |
| 3. Cyclic $\mathrm{cap}_3(\mathbb{Z}_n)$ | `SB26`, `MC01` | Exact OEIS `A304884` capacities including $n \in \{15, 17, 25, 27, 33\}$ | `9 -> 14` |
| 4. van der Waerden | `SB32` | Exact $W(2;3)=9$ and $W(2;4)=35$ | `2 -> 2` |
| 5. Finite-field & group caps | `SB27`, `SB31` | $\mathbb{F}_3^2=4$, $\mathbb{F}_3^3=9$, $H(\mathbb{Z}_3)=9$, $\mathbb{Z}_4^2=10$ | `4 -> 4` |
| 6. Bounded-difference $f_{k,D}(n)$ | `SB36` | Exact finite-interval cross-checks across $3 \le k \le 6$ | `6 -> 9` |
| **Total** | **All 6 Families** | **`110/110` VERIFIED UNSAT + SAT + `6/6` `SB38` tamper tests (`test_sat_lrat.py` `10/10` PASS)** | **`78 -> 110`** |

*(In the collaborative atlas `0thernes/erdos-142-atlas`, Wave 9 additionally contributes zero-Mathlib fast forward-pruned & native-bitmask Lean `r_k` tables `r_3(0..48)`, `r_4(0..30)`, `r_5(0..28)`, `r_6(0..29)` all peaking $\le 2.59$ GiB RAM in default CI, plus Mathlib v4.33.1 `BehrendRounding` [`P5.15`] and `GrokThm517` [`T5.17`/`E21`].)*

---

## 16. Wave 10: Five Linked Open-Problem Closures (`C50`–`C54`, v1.7.0 / Atlas v0.14.0) & Honest Native Toolchain Assessment

Across Wave 10, five linked open problems from Paper V's agenda (`Q2/Q3`, `Q4a`, `Q4b`, `Q13`, and `Q6/Q7`) are closed or sharply advanced using a unified architecture pairing **five independent zero-Mathlib Lean 4.35.0 kernels in six runs** (`docs/results/six_kernel_audit_v014.txt`: `lake build`, `leanchecker`, `leanchecker-paranoid`, `con-leche --verified`, `con-ron --verified`, `nanoda_bin` + live rejection of `NegativeTamperTest.lean` and `NegativeTamperNeon4.lean`) with **independent dual-language Rust + Go raw-coordinate verifiers** (and ISO C++20 mirrors for Linux/CI):

1. **`Triple52` Exact Closure (`C50`, `lab/cutoff52-64/`, `lean/Cutoff52Plateau.lean`):** Proves $\beta_3(D) = 14/65$ for every $52 \le D \le 64$ with sharp finite inequality $65 f_{3,D}(n) \le 14n + 466$ (drop $3/13 - 14/65 = 1/65$ at $D=52$). Rust (`gen_cutoff52.rs`) and independent 16-goroutine Go raw 104-bit coordinate verification (`verify_cutoff52.go`) verify all `236,797` checkpoints, `208,813,335` visits, `288,414` leaves, and `max = 466` (`cert_k3_d52_14_65.ap3.xz`), while 5-kernel Lean proves 3-AP compression, coordinate-reader equivalence, block induction, period-65 lower witness, 41-site sharpness (`466`), and `CutoffDensity.Triple52`. Next open cutoff: $D=65$ (period-85 lower witness $17/85 = 1/5$ valid through $D=84$).
2. **`Four27` Exact Closure (`C51`, `lab/cutoff27-34/`, `lean/Cutoff27Plateau.lean`):** Proves $\beta_4(D) = 2/5$ for every $27 \le D \le 34$ with sharp finite inequality $5 f_{4,D}(n) \le 2n + 32$ (drop $11/27 - 2/5 = 1/135$ at $D=27$). Rust (`gen_cutoff27.rs`) and independent 16-goroutine Go raw 81-bit coordinate verification (`verify_cutoff27.go`) verify all `12,892` checkpoints, `2,364,977,034` visits, `22,498` leaves, and `max = 32` (`cert_k4_d27_2_5.ap4.xz`, plus compiled native Lean `ReplayBlocks27.lean`), while 5-kernel Lean proves exact density $2/5$, 34-site sharpness (`32`), and `no_period_attains_11_27`. Next open cutoff: $D=35$ (period-55 lower witness $21/55$ valid through $D=54$).
3. **`Five25` Zero-Checkpoint Tightening (`C52`, `lab/cutoff5-25/`, `lean/Cutoff5_25.lean`):** Proves $5/9 \le \beta_5(D) \le 3/5$ for $D = 25, 26$ with sharp finite inequality $5 f_{5,D}(n) \le 3n + 38$ and **zero checkpoints** (`cp = 0`, `max_depth = 64`), narrowing `[5/9, 5/8]` by `1/40` to width `2/45` (36% tighter). Rust `u128` compressed and independent Go raw 100-bit coordinate verifiers agree **visit-for-visit** (`179,812,211` visits, `0` survivors, `max_surplus = 38`), and 5-kernel Lean proves tree soundness, period-27 lower witness, and 94-site sharpness (`38`).
4. **100% Self-Contained `H_5 / AG(3,5)` Exact Closure (`C53`, `lab/heisenberg_h5/`, `lean/HeisenbergH5.lean`):** Proves $\alpha_4(H_5) = m_3(\mathrm{AG}(3,5)) = 42$ without relying on Edel–Landjev Theorem 8: 5-kernel Lean proves odd-coordinate bijection `h5_iff_ag35`, kernel-verifies the 42-point cap in `AG(3,5)` and `H_5`, and proves the 155-plane double-counting theorem `cap43_has_plane_ge_10` ($\sum_P(X_P-7)(X_P-9) = +606 > 0$, forcing a plane of size $\ge 10$ in any 43-point cap). Exhaustive Rust (`h5_exact.rs`) proves UNSAT for size 43 across all 12 $\mathrm{AGL}(2,5)$ 10-plane orbits (`128,978,013,388` nodes), corroborated node-for-node by Rust and Go (`verify_h5_11plane.go`) on 11-plane exhaustion (`5,862,973,174` nodes at 44; `15,170,311,634` at 43; positive SAT control at 42).
5. **All-Round Sherali–Adams Quantitative Integrality-Gap Barrier (`C54`, `lean/SheraliAdamsBarrier.lean`):** Proves inside all 5 Lean kernels via an explicit 2-moment exchangeable pseudo-distribution (`y_S = 0` for `|S| \ge 3`) that $\mathrm{SA}_t(H_3(N)) \ge \frac{2(t+1)}{t^2+3t+3} N$ (`4/7, 6/13, 8/21, 10/31, ...`, strictly beating naive uniform $2/(t+3)$ for every $t \ge 1$ via zero-`Classical.choice` `beats_uniform_k3`), $\mathrm{SA}_1(H_k(N)) \ge \frac{(k-1)^2}{k^2-k+1} N$ (strictly beating $(k-1)/(k+1)$ for every $k \ge 3$ via zero-`Classical.choice` `beats_uniform_round1`), and round-2 $U_{\text{full}}(N) \ge \frac{6}{13} N$ (narrowing P5 Q6 $\lim U(N)/N$ to $[6/13, 123372457/260000000] \approx [0.461538, 0.474509]$, width $< 0.013$). This settles the **linear Sherali–Adams** half of P5 Q7, whereas the **fixed-level Lasserre/SDP** integrality gap remains genuinely open.

### 16.1 Honest Native Toolchain & 0thernes Ecosystem Assessment (`tsotchke/FIT_MATRIX.tsv`)

A recurring engineering question is which native languages and 0thernes repositories actually advance exact combinatorial proofs versus numerical diagnostics:

| Toolchain / Repo | Verified Role in Erdős #142 Atlas | Honest Boundary (What It Does NOT Do) |
|---|---|---|
| **Lean 4.35.0 (5-Kernel Stack)** | Primary mathematical trust anchor (`lean`, `leanchecker`, `leanchecker-paranoid`, `con-leche`, `con-ron`, `nanoda_bin` + negative tamper tests). Proves all structural reductions, witnesses, sharpness, `+606 > 0` double counting, and all-round `SA_t` barriers. | `lean4lean.exe` in this toolchain has an incompatible pre-4.35 `.olean` header; massive tree searches ($10^8$–$10^{11}$ nodes) stay outside kernel reduction (`computer-assisted`). |
| **Rust (`rustc` AVX2/u128)** | Primary high-throughput certificate generator & exhaustive solver (`208M`–`129B` nodes, zero `unsafe`, exact integer arithmetic). | Needs an independent second-language verifier to eliminate single-implementation compiler/logic bias. |
| **Go (`go` 16-goroutine)** | Independent zero-shared-code second-language raw-coordinate verifier on Windows (`verify_cutoff52.go`, `verify_cutoff27.go`, `verify_cutoff5_25.go`, `verify_h5_11plane.go`), matching Rust exact visit/node counts. | Slightly slower than Rust on dense bitmask inner loops (`1.8×–7.7×`), mitigated via goroutine root-splitting. |
| **ISO C++20 / C11 / Inline ASM / Zig 0.17.0** | Live high-throughput generators & independent memory-safe verifiers on WinLibs GCC 16.1.0 (`dflow_checkpoint_omp_asm.cpp` OpenMP/BMI2 `TZCNT`, `tail_logconcavity_70_92_omp.cpp`, `qrng_controlled_study.c` Intel `RDSEED`) and Zig 0.17.0 `ReleaseSafe` (`verify_dflow_cert.zig`, `lc_counter.zig`), matching Safe Rust bit-for-bit across `5.88B` transitions (`D=69..84`) and `N=104` `Q9` counts. | Hand-written Assembly adds audit risk outside small intrinsics (`tzcnt`/`rdseed`) and yields constant-factor speedups only, never asymptotic gains; all massive enumerations stay `computer-assisted` unless paired with kernel-checked Lean reductions. |
| **CaDiCaL + LRAT / `cake_lpr`** | Proof-producing SAT certification (`312` `cake_lpr` + `110` Verified-LRAT + `22` Lean-kernel LRAT proofs). | Does not solve asymptotic #142 or hard-pocket $r_3(212)$ within workstation time budgets. |
| **`tsotchke/eshkol`** | Live native LLVM `eshkol-run.exe -r` exact automatic differentiation (`C35`, `C59`: Behrend/EHPS/Elsholtz–Roth 2026 variational derivatives, `≤ 2.05e-16` stationarity, $L_2$ optimality, `21.7%` ripple damping). | Continuous AD cannot emit discrete combinatorial upper certificates or asymptotic Roth/Kelley–Meka bounds. |
| **`tsotchke/moonlab` & `QGTL`** | Native C11 `libquantumsim.dll` 16-qubit finite-$N$ quantum spin-glass & Fubini–Study QGT diagnostics (`C36`, `C60`: `max_diag_err ≤ 2.22e-16`, GOE chaos refuting MBL, `d_FS = π/2` D-flow phase jumps). | Strictly finite-size `numerical_approximation` physics diagnostics; does not prove upper bounds on $r_k(N)$ or $\beta_k(D)$. |
| **`tsotchke/quantum_rng` & Intel `RDSEED`** | Pre-registered 480-trial controlled statistical benchmark (`C61`: `18,648,182` real hardware `RDSEED` retries + native Moonlab Born-rule vs `SplitMix64`/`Xoshiro256++`) closing `B28`–`B32`. | Experimentally confirms `NULL_HELD_NO_ENTROPY_ADVANTAGE` (`KW p = 0.1631` on `[0,64)` 3-AP, `p = 0.3763` on `AG(3,5)` 4-AP); zero mathematical or proof advantage over deterministic PRNGs. |

---

## 17. Wave 11: Extended-Horizon `D = 84` Tri-Verified Ladder, Unconditional Lean `T5.13` / `N = 40`, Unconditional `K6RothEscape`, `N = 104` `Q9` Break, & Native Eshkol/Moonlab/RDSEED Audits (`C55`–`C61`, v1.9.0)

Building directly on the five v0.14.0 closures of Section 16, Wave 11 links seven additional hard open problems across bounded-difference flows, Sherali–Adams proof complexity, higher-$k$ Roth escapes, top-tail log-concavity, and native exotic-toolchain diagnostics — verified through three comprehensive hardening cycles (`AUDIT_LEDGER_R7.md` `F42`–`F57`, covering all 10 R7 classes).

![Figure 6: Wave 11 Frontier Chain](../lab/figures/neon4_wave10_frontier_chain.png)

*Figure 6. Wave 11 linked frontier chain (generated directly from certified receipts by `neon4-dossier/lab/plot_wave11_frontier.py`). (A) Exact 3-term bounded-difference ladder $\beta_3(1\text{--}84)$ highlighting the +20-cutoff extended-horizon extension through `D = 84` (`14/65`, `14/69`, `1/5`). (B) Unconditional Lean-certified finite-$N$ `SA_R2` density convergence through `N = 40` (`0.471702`) narrowing P5 `Q6` against the `6/13` lower barrier. (C) Dual-language verified `Q9` top-tail log-concavity landscape (`N = 58..104`) showing the deep resurgence break at unique palindromic crystal `N = 104` (`ratio = 0.937430`). (D) Pre-registered 480-trial controlled Intel `RDSEED` + native Moonlab Born-rule vs classical PRNG study (`NULL_HELD_NO_ENTROPY_ADVANTAGE` on both landscapes).*

### 17.1 Extended-Horizon 3-Term Bounded-Difference Extension Through `D = 84` (`C55`)
Using a custom BMI2/TZCNT OpenMP checkpoint generator (`dflow_checkpoint_omp_asm.cpp`) cross-verified **bit-for-bit** by TWO independent zero-shared-code memory-safe verifiers — `#![forbid(unsafe_code)]` Safe Rust (`neon4-dossier/rust/verify_dflow_cert.rs`) and Zig 0.17.0 `ReleaseSafe` `u128` shift-mask (`verify_dflow_cert.zig`, self-checking shift equivalence on the first 10,000 nodes), each rejecting peak-decrement tamper controls with `exit 1` — and formalized in `leanchecker`-verified zero-Mathlib Lean 4.35.0 (`lean/Cutoff52Plateau.lean`, `Cutoff65Plateau.lean`, `Cutoff69Plateau.lean`), we extend the exact 3-term bounded-difference ladder by **+20 consecutive cutoffs past `D = 64` to `D = 84`**:

| Cutoff Range | Exact $\beta_3(D)$ | Sharp Finite Inequality (41-Site Cantor Crystal) | Exact Drop | Certificate & Size | Verified Transitions / Leaves | Tri-Verification & Lean Module |
|---|---|---|---|---|---|---|
| `52 <= D <= 64` | **`14/65`** (`0.215385`) | `65 f_{3,D}(n) <= 14n + 466` | `1/65` | `cutoff52_k3_14_65.ap3` (`3,356 B`, `166` ckpts; `1,426×` smaller!) | `208,619,811` / `227` | C++20 + Safe Rust + Zig `ReleaseSafe` + tamper `exit 1`; `Cutoff52Plateau.lean` (`leanchecker` PASS) |
| **`65 <= D <= 68`** | **`14/69`** (`0.202899`) | **`69 f_{3,D}(n) <= 14n + 530`** | **`56/4485`** | `cutoff65_k3_14_69.ap3w` (`81,756 B`, `2,270` ckpts) | `3,788,346,719` / `2,929` | C++20 + Safe Rust + Zig `ReleaseSafe` (`148.06s`) + tamper `exit 1`; `Cutoff65Plateau.lean` (`leanchecker` PASS) |
| **`69 <= D <= 84`** | **`1/5`** (`0.200000`) | **`5 f_{3,D}(n) <= n + 39`** | **`1/345`** | `cutoff69_k3_1_5.ap3w` (`2.38 MB`, `66,238` ckpts) | **`5,877,671,102`** / `83,218` | C++20 (`184.74s`) + Safe Rust (`296.87s`) + Zig `ReleaseSafe` (`271.12s`) + dual tamper `exit 1`; `Cutoff69Plateau.lean` (`leanchecker` PASS) |

Remarkably, the **exact same 16-element 41-site Cantor crystal** achieves sharpness on all three plateaus simultaneously (`65*16 - 14*41 = 466`, `69*16 - 14*41 = 530`, `5*16 - 41 = 39`), while `Cutoff69Plateau.lean` proves `cutoff85_prefix_iff` (`n <= 170`) for the period-85 witness (`17/85 = 1/5`, `first_ap = 85`). Next open 3-term cutoff: **`D = 85`**.

### 17.2 Unconditional Zero-Mathlib Lean 4.35.0 Closure of `T5.13` & Finite-$N$ `SA_R2` Record `N = 40` (`C56`)
Closing the missing pair-lifted `ap2` constraint gap (`E34`) in `SA2DualSoundness.SA2Feasible`, we define `SA2FeasibleFull` in `lean/SA2CertEngine.lean` with all 4 exact pair-lifted constraints and solve Lean's lazy-kernel thunk depth limit (`F45`) via a divide-and-conquer depth-6 8-way radix trie (`OctTrie.merge`, `8^6 = 262,144` slots, max recursion depth $\le 33$ frames). Across six low-RAM modules (`SA2CertEngine`, `SA2CertsPart1` [`N=10,12,17..19`], `SA2CertsPart2` [`N=20..23`], `SA2CertsPart3` [`N=24..26`], `SA2Cert40` [`N=40`, `2,364` active dual terms], and aggregator `SA2CertsKernel`) — **all 6 built cleanly with `0` warnings and `leanchecker` exit `0`**, zero `sorry`, zero `native_decide`, standard axioms only — we unconditionally prove **`thm_5_13_unconditional`** (`T5.13`: `partial -> proved`), `sa2Full_below_half_unconditional` (strict $< 1/2$ onset at `N = 17`), and the certified finite-$N$ upper bound at **`N = 40`**:
$$\lim_{N \to \infty} U_{\mathrm{full}}(N) / N \;\le\; \frac{94{,}340{,}413}{200{,}000{,}000} \;=\; 0.471702065 \;<\; \frac{123{,}372{,}457}{260{,}000{,}000} \;\approx\; 0.47450945$$
(`record_40_strictly_beats_26` is axiom-free), shrinking P5 `Q6` from `[6/13, 0.474509]` (width `0.012971`) to **`[6/13, 0.471702]` (width `0.010164`, 21.6% tighter)**, paired with 10 independently verified exact rational IPM certificates `sa_round2_cert_neon_N{26..40}.json` (`10/10` PASS under `verify_sa_round2_certs.py --require-below-half`).

### 17.3 Unconditional Zero-Mathlib Lean 4.35.0 Higher-$k$ Roth Escape (`K6RothEscape.lean`, `C57`)
Generated by `neon4-dossier/lab/gen_k6_roth_escape_lean.py` and verified by `leanchecker` (`32.01s`, zero external certificates, zero `sorry`, zero `native_decide`), `lean/K6RothEscape.lean` proves unconditionally inside Lean 4.35.0: exact two-sided $\beta_6(1) = 5/6$, $\beta_6(2\text{--}4) = 4/5$, **$\beta_6(5) = 11/15$** (`1,343`-state closed BST + period-30 Roth escape `22/30`), **$\beta_6(6) = 5/7$** (`3,424`-state closed BST + cyclic period-7 `5/7`), the all-period globally 6-AP-free cyclic ceiling `max_{P >= 6} |A|/P = 5/7` (`max_cyclic_density_k6_ge_6`), and the exact higher-$k$ Roth-escape margin **`11/15 - 5/7 = 2/105`** (`k6_d5_roth_escape`), plus kernel verification of our CaDiCaL-discovered `k = 6, D = 7` period-50 step-8 escape `34/50 = 17/25 > 2/3` (`resK6D7_has_step8_ap`).

### 17.4 Triple-Language Verified `Q9` Top-Tail Log-Concavity Resurgence Failure at `N = 104` (`C58`)
Following `N = 74` ($r_3 = 22$, unique extremizer $c_{22} = 1$, `ratio = 0.976227`), every single integer across the 26-value stretch **`N = 75..100`** PASSED top-tail log-concavity — including the jump point **`N = 100`** ($r_3(100) = 27$, matched bit-for-bit between C++20/OpenMP RTL and clean-room Zig LTR: $c_{25} = 306{,}224$, $c_{26} = 1{,}378$, $c_{27} = 2$, $1{,}378^2 = 1{,}898{,}884 > 612{,}448$, `ratio = 3.100482`, `PASS`). Testing the next jump point **`N = 104`** ($r_3(104) = 28$, **unique palindromic crystal $c_{28} = 1$**) refutes the hypothesis that `N = 74` was the last top-tail break:
$$c_{26}(104) = 76{,}618,\qquad c_{27}(104) = 268,\qquad c_{28}(104) = 1,\qquad c_{>28}(104) = 0$$
$$c_{27}(104)^2 \;=\; 71{,}824 \;<\; 76{,}618 \;=\; c_{26}(104)\,c_{28}(104) \qquad\bigl(\text{deficit } 4{,}794,\; \text{ratio } = 0.937430,\; -6.26\%\bigr).$$
This `-6.26%` deficit is **more than 2.6× deeper** than `N = 74`'s `-2.38%` deficit and is verified **bit-for-bit** by TWO algorithmically opposite engines: descending RTL C++20/OpenMP (`tail_logconcavity_100_104_omp.csv`, `154.70s`) and clean-room ascending LTR Zig 0.17.0 `ReleaseSafe` `u128` bit-shift (`tail_logconcavity_104_zig_safe.csv`, `143.44s`, runtime overflow/bounds checked, passing brute-force `N=2..16` and OEIS `A334187` crystal self-checks on every run).

### 17.5 Native Exotic-Toolchain Syntheses & Controlled QRNG Null Study (`C59`–`C61`)
1. **Compiled Eshkol (`eshkol-run.exe -r`) Exact Higher-Order AD on Elsholtz–Roth 2026 (`C59`, `results/eshkol_elsholtz_roth_2026.txt`):** With the CUDA 12.9 runtime DLL directory on `PATH`, native LLVM-compiled Eshkol computes exact sensitivity, convexity, and rounding-ripple damping across all 8 Behrend-family landmarks (Newton residuals $\le 2.05 \times 10^{-16}$): from Behrend 1946 (`r = 0.5, C_nat = 2.354820, dC/dr = -3.397287, d2C/dr2 = +1.893325, kappa_ripple = 0.102015`) through EHPS 2024 (`2.220039`), 555tery Lean (`2.219010`), and Elsholtz–Roth `dim = 2, 3, 4` to the Elsholtz–Roth tower (`r_inf = 0.554993, C_nat = 2.170345, dC/dr = -3.320807, d2C/dr2 = +0.902403, kappa_ripple = 0.079869` — `21.7%` lower ripple amplitude), showing exact future density barriers `r > 0.576229` for `C < 2.1` and $r > e^{-1/2} = 0.606531$ for `C < 2.0`. *(Elsholtz–Roth Thm 1.2 remains `paper-only`.)*
2. **Native C11 Moonlab (`libquantumsim.dll`) Bipartite Entanglement & QGTL Phase-Transition Map (`C60`, `results/moonlab_dflow_entanglement_qgt.csv`, `numerical_approximation`):** Directly linked C11 statevector ED up to 16 qubits (`65,536` amplitudes, `max_diag_err <= 2.22e-16`) maps purity, Rényi-2 entanglement $S_2$, and Fubini–Study distance $d_{\mathrm{FS}}$ across `k = 3..6` D-flow cutoffs, resolving sharp orthogonal phase jumps ($d_{\mathrm{FS}} = \pi/2$) and symmetry-collapse vs glassy-entanglement bursts (`k = 6, N = 16`: crystal $S_2 = 0.0000$ at `D = 2` jumping orthogonally to glassy $S_2 = 2.3348$ bits, `deg = 26` at `D = 3`).
3. **Pre-Registered 480-Trial Controlled Hardware Intel `RDSEED` + Moonlab Born-Rule vs Classical PRNG Study (`C61`, `results/qrng_controlled_study_summary.json`, closes `B28`–`B32`):** Comparing `HW_RDSEED` (`18,648,182` real hardware retries), `MOONLAB_BORN` (`libquantumsim.dll` Born sampling), `SPLITMIX64`, and `XOSHIRO256PP` across 120 trials $\times$ 8,000 SA steps (`7.68M` total steps) yields **`NULL_HELD_NO_ENTROPY_ADVANTAGE`** on BOTH glassy landscapes: `[0, 64)` 3-AP (`KW H = 5.1212, p = 0.1631`, all `p_holm in [0.1202, 1.0000]`, `|Cliff's delta| <= 0.1435`) and `AG(3,5)` 4-AP (`KW H = 3.1009, p = 0.3763`, all `p_holm in [0.6537, 1.0000]`, `|Cliff's delta| <= 0.1133`), empirically confirming that hardware/quantum entropy confers zero optimization advantage over classical PRNGs.

---

## 18. Wave 12: Standalone Spectral–SoS Frontier, Unconditional $L_2(H_3(N)) \ge \frac{1}{2} N^{2/3}$ Barrier, $A_{104}^\star$ Crystal, Pure-Kernel Games, & Order-64 $H_4$ Collapse (`C62`–`C67`, `lab/neon_spectral_sos/`, `v2.1.0`)

In Wave 12, we package five linked spectral, semidefinite, crystal-freezing, game-theoretic, and non-abelian group-capacity theorems into a standalone zero-Mathlib Lean 4.35.0 repository module (`lab/neon_spectral_sos/`, `18` modules, `46/46` verbatim-audited theorems in `results/AXIOMS.txt`, `61` frozen SHA-256 receipts in `CHECKSUMS.sha256`, `10/10` automated regression tests passing, accompanied by the 14-page AMS-LaTeX `v2.1` preprint [`Donahue_2026_erdos142_spectral_sos_frontier.pdf`](../../lab/neon_spectral_sos/paper/Donahue_2026_erdos142_spectral_sos_frontier.pdf)):

### 18.1 Exact Cyclic Order-2 Lasserre Tightness ($5 \le p \le 37$) & First Prime Integrality Gap at $p = 41$ (`C62`)
Exploiting full $\mathrm{AGL}(1, \mathbb{Z}_p)$ symmetry reduction, exact integer PSD Gram–SoS duals are verified across **three independent zero-float trust anchors** — pure-kernel Lean 4.35.0 (`Lasserre2CertsA..41`, `con-leche --verified` `59,794` declarations across all 18/18 modules), Safe Rust (`verify_cyclic_sos.rs`, `-D warnings`, live `--tamper` rejection), and Zig 0.17.0 `i256` (`verify_cyclic_sos.zig`) — certifying $\lfloor L_2(\mathbb{Z}_p) \rfloor = \operatorname{cap}_3(\mathbb{Z}_p)$ identically across all $10$ odd primes $5 \le p \le 37$ (up to $704 \times 704$) and $L_2(\mathbb{Z}_{41}) \le 10.848255$ ($862 \times 862$). At $p = 41$, CaDiCaL 2.1.2 pure-RUP LRAT (`cap3_z41_ge10.lrat`, `6,351` lines, `rat=0`) proves $\operatorname{cap}_3(\mathbb{Z}_{41}) = 9$, while Safe Rust exact `i128` Cholesky diagonal dominance (`verify_p41_primal_gap.rs`, `min_dd_margin > +9.99e17`) proves:
$$\operatorname{cap}_3(\mathbb{Z}_{41}) = 9 \;<\; 10 \;<\; \frac{10{,}293{,}788}{1{,}000{,}000} = 10.293788 \;\le\; L_2(\mathbb{Z}_{41}) \;\le\; 10.848255,$$
establishing **$p = 41$ as the exact first prime exhibiting a floor-level Order-2 Lasserre integrality gap**.

### 18.2 Interval $L_2(H_3(N))$ Frontier ($14 \le N \le 29$) & Unconditional All-$N$ Barrier $L_2(H_3(N)) \ge \frac{1}{2} N^{2/3}$ (`C63`, `C64`)
1. **Zero-Float Interval Frontier ($14 \le N \le 29$):** Using $\mathbb{Z}_2$-reflection ADMM SDP followed by exact zero-float integer SoS dual certification (`interval_l2_z2.py`), all `16/16` intervals satisfy $\lfloor L_2(H_3(N)) \rfloor = r_3(N)$ while normalized density drops strictly below $0.400$ at $N = 28$ ($\le 0.393197$) and $N = 29$ ($\le 0.384367$), exposing plateau-tail fractional gap oscillation.
2. **Unconditional All-$N$ Order-2 Lasserre Barrier (`Lasserre2BernoulliBarrier.lean`):** Pure-kernel zero-Mathlib Lean 4.35.0 proves exact biased-Fourier cancellation of all $\Theta(N^3)$ single-3-AP quadruples (`biased_fourier_quad_id`) and establishes that for every $N \ge 1000$, the degree-4 Bernoulli–alteration pseudodistribution is PSD-feasible and satisfies:
$$L_2(H_3(N)) \;\ge\; \frac{1}{2} N^{2/3} \qquad (\forall N \ge 1000),$$
plus an explicit all-$N \ge 1$ bound $N / (\lceil (3N)^{1/3} \rceil + 16)$ (`lasserre2_interval_all_N`), separating Order-2 Lasserre from $\Theta(N^{1/2})$ random alteration by a polynomial factor $N^{1/6}$. Compiler-native Eshkol v1.3.6-evolve exact AD verifies the stationary root scaling $\sim 3^{-1/3} N^{2/3}$, and seeded `quantum_rng.o` corroborates the empirical separation over $500$ trials per $N \in \{20, 40, \ldots, 200\}$.

### 18.3 Unique Double-Palindromic Crystal $A_{104}^\star$, Pure-Kernel Positional Games, & Order-64 $H_4$ Collapse (`C65`–`C67`)
- **Double-Palindromic Crystal $A_{104}^\star$ (`Order64AndN104.lean`):** Extracts the unique $28$-element extremizer $A_{104}^\star = L_{14} \cup (L_{14} + 65)$ on $[0, 104)$ and proves its length, outer palindromicity, inner half-crystal $L_{14}$ palindromicity, `n104_tail_logconcavity_failure` ($268^2 < 76{,}618$), and `n105_tail_logconcavity_restored` strictly in **zero-axiom Lean `[]`** (with `A104_no_3ap` in `[propext]`).
- **Pure-Kernel Positional Games (`PositionalGamesProofs.lean`):** Formalizes compact BST strategy DAGs inside zero-Mathlib Lean 4.35.0 to prove the $3$-AP Avoider–Enforcer non-monotonic parity paradox in both move orders (`N=5` win $\to$ `N=6` loss Avoider-first; `N=6` win $\to$ `N=7` loss Enforcer-first) and the universal $4$-AP Maker–Breaker threshold $N_{\mathrm{MB1}}(4) = 13$ ($\forall N \in \mathbb{N}$).
- **Order-64 Non-Abelian Heisenberg $H_4$ Collapse (`Order64AndN104.lean` & `prove_order64_lrat.py`):** CaDiCaL pure-RUP LRAT (`127K`, `725K`, `127K` lines, `rat=0`, archived as `< 5 MB` `.lrat.xz`) plus zero-axiom Lean proofs (`h4_nonabelian`, `h4_exponent_gt_4`, `h4_exponent_dvd_8`) establish $\alpha_4(\mathbb{Z}_4^3) = 36 \to \alpha_4(H_4) = 32 = \alpha_4(\mathbb{Z}_2 \times \mathbb{Z}_4 \times \mathbb{Z}_8)$. Native C11 Moonlab + QGTL Fubini–Study diagnostics (`moonlab_cyclic_qgtl_audit.c`, `numerical_approximation`) simultaneously track entanglement collapse ($S_{\mathrm{vN}} = 0$ at rigid crystals $N = 5, 14$ vs. $4.51$ bits at cyclic $p = 13$).

---

## 19. CRediT Authorship, Competing Interests, Multi-AI Provenance & Canonical Errata

- **CRediT Statement:** **Alexander Stephen Donahue** (`ORCID 0009-0006-8168-9648`): Conceptualization, Methodology, Supervision, Validation, Verification Governance, Project Administration, Writing – review & editing. AI computational and formalization assistants (**Antigravity / Gemini 4 Neon**, with cross-seat verification and adversarial audit against **GPT / Astra 6.2 / Codex**, **Claude / Fable 5.2 / Opus 5.5**, **OpenCode Go / GLM 5.3 Abliterated Max**, **MiniMax 3.1 Pro**, **GrokBot / Grok 4.7 / Composer 3.0**, and audited **DeepSeek** outputs) are credited transparently as non-author software tools (`B41`).
- **Competing Interests & Funding:** The author declares no competing financial or personal interests and received no external funding.
- **Canonical Errata & Atlas `v0.19.7` Cross-Sync:** All cross-seat errata, priority corrections, and editorial handoffs are maintained in [`docs/ERRATA.md`](https://github.com/0thernes/erdos-142-atlas/blob/main/docs/ERRATA.md) and [`neon4-dossier/paper/ERRATA_2026-12-01.md`](https://github.com/0thernes/erdos-142-atlas/blob/main/neon4-dossier/paper/ERRATA_2026-12-01.md). This **`v2.1.0`** unified edition retains full closure of `LA-N1`–`LA-N5`, `E21`, `E28`, `E29`/`OI32`, `E32`/`OI30`, `E34`, and `GR123`, incorporates the full Wave 12 standalone Spectral–SoS research chain (`lab/neon_spectral_sos/`, `46/46` verbatim-audited theorems raising total audited Neon 4 theorems to **`178/178`**), synchronizes cleanly with collaborative Atlas **`v0.19.7`** (exact `P5 Q6` closure $\lim_{N\to\infty} U_{\mathrm{full}}(N)/N = 6/13$ in `SA2ExactLimit.lean` & 5-kernel `SA2ExactSixThirteenths.lean`, universal Rook-Følner `RookFolnerSA.lean`, strict $L_3^+(\mathbb{Z}_{13}) < L_2^+(\mathbb{Z}_{13})$ in `Lasserre3CyclicSOS.lean`, 11/11 order-64 abelian closure $\alpha_4(\mathbb{Z}_8^2) = 28$ + 5-group commutator staircase `(36,36,36,34,32)` + Lean LRAT `Order64H4LRAT.lean`, order-16/32 non-abelian atlases, infinite $D_{2n}/Q_{4n}/E_d^\pm$, $s_5(43^t) \le 20^t$ in `PrimeBaseSaturation.lean`, $s_k/\sqrt{N} \to \infty$ in `SaturationEnergyGap.lean`, exact $s_4(1\text{--}46)$ in `SaturationK4Exact.lean`, all-$N$ $3$-AP AE in `AvoiderEnforcerK3AllN.lean`, all-$N$ $k=4$ `MakerBreaker4AP.lean`, exact $M_{\mathrm{MF}}(5) = 28$, `667` Atlas findings, `181` bounds, `37` verified cert rows, `201` `lean_lib`, `282+` unit tests, and Build Standard `73/73 = 100.0%`), retires all previously closed open-gap statements, and documents all 66 R7 audit findings (`F01`–`F66`).
