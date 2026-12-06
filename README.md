# Erdős #142 — The Joint Fixed Point

[![CI](https://github.com/0thernes/erdos-142-atlas/actions/workflows/ci.yml/badge.svg)](https://github.com/0thernes/erdos-142-atlas/actions/workflows/ci.yml) [![Build Standard audit](https://img.shields.io/badge/build%20standard-v1.2.0-0075ca)](docs/BUILD_STANDARD_COMPLIANCE.md) [![License: Apache-2.0](https://img.shields.io/badge/license-Apache--2.0-blue.svg)](LICENSE) [![Erdős #142](https://img.shields.io/badge/Erd%C5%91s%20%23142-%2410%2C000%20open-7057ff)](https://www.erdosproblems.com/142) [![grok-lean-core](https://github.com/0thernes/erdos-142-atlas/actions/workflows/grok-lean-core.yml/badge.svg)](https://github.com/0thernes/erdos-142-atlas/actions/workflows/grok-lean-core.yml) [![grok-papers-check](https://github.com/0thernes/erdos-142-atlas/actions/workflows/grok-papers-check.yml/badge.svg)](https://github.com/0thernes/erdos-142-atlas/actions/workflows/grok-papers-check.yml) [![grok-novelty-gate](https://github.com/0thernes/erdos-142-atlas/actions/workflows/grok-novelty-gate.yml/badge.svg)](https://github.com/0thernes/erdos-142-atlas/actions/workflows/grok-novelty-gate.yml)

For a fixed integer $k\ge3$, let $r_k(N)$ be the largest size of a subset of $\{1,\ldots,N\}$ containing no nonconstant $k$-term arithmetic progression. Erdős #142 asks for an explicit function $g_k$ for which $r_k(N)/g_k(N)\to1$. The problem remains open.

**What this repository is.** An atlas of the possibility space around #142: the live bound register, the bounded-difference variant $\beta_k(D)$, finite exact values, the formal statements, and the arguments that do and do not extend to every interval length. Every entry names its mathematical object, its evidence and its scope.

**What it is not.** Nothing here solves Erdős #142 or alters the asymptotic defect-exponent window $[1/6, 1/2]$ for $r_3(N)$. Our slope-tilted reducible tower (`TiltedReducibleTower.lean`, Paper 12, unrefereed) sharpens only the constant in the Behrend-type $\sqrt{\log N}$ lower bound ($c = 0.559323$, $C < 2.58960$, $C' < 2.15598$, leaving the exponent $1/2$ untouched), while the rows below record the field's published frontier, this repository's finite and variant results, and the open questions between them. [Claim register](CLAIMS.md) · [Lean statements and assumptions](FORMALIZATION.md)

## Start here

**Status labels.** A *proof* is a published argument or a Lean-checked one. *Lean* means checked by the Lean kernel. *Computer-assisted* means a finite certificate accepted by independent programs that are not formally verified. *Reported* means the bound is attributed to a source this repository has not itself verified. *Open* means unresolved. Nothing below solves Erdős #142.

**The field's frontier for $r_3(N)$, before any atlas result.** Upper bounds on the size of a three-term-progression-free set; lower bounds from constructions. The labels are the repository's own.

| direction | bound | source | label |
|---|---|---|---|
| upper | $r_3(N)=O(N/\log\log N)$ | Roth 1953, J. London Math. Soc. 28 | verified |
| upper | $r_3(N)\le N(\log\log N)^6/\log N$ | Sanders 2011, Ann. Math. 174 (exponent 6; paper misprints 5, settled via Bloom 2016) | verified |
| upper | $r_3(N)\le N(\log\log N)^4/\log N$ | Bloom 2016, J. London Math. Soc. 93 (`B051`) | verified |
| upper | $r_3(N)\le N/(\log N)^{1+c}$ | Bloom–Sisask 2020, arXiv 2007.03528 | verified |
| upper | $r_3(N)\le N\exp(-c(\log N)^{1/12})$ | Kelley–Meka 2023, arXiv 2302.05537 | verified |
| upper | $r_3(N)\le N\exp(-c(\log N)^{1/9})$ | Bloom–Sisask 2023, arXiv 2309.02353 (preprint) | verified |
| upper | $r_3(N)\le N\exp(-c(\log N/\log\log N)^{1/6})$ | Raghavan 2026, arXiv 2603.27045v3 (preprint) | reported |
| lower | $r_3(N)\ge N\,2^{-(2\sqrt{2}+o(1))\sqrt{\log_2 N}}$ | Behrend 1946, PNAS 32 | verified |
| lower | $r_3(N)\ge N\exp(-(2\sqrt{\ln(24/7)}+o(1))\sqrt{\ln N})$ | EHPS 2024, arXiv 2406.12290 | reported |
| lower | $r_3(N)\ge N\exp(-C\sqrt{\log N})$ for every $C>2\sqrt{\ln(250/73)}$ | 555tery 2026, replayed by this repository | proof-checked |
| lower | $r_3(N)\ge N\exp(-(C'+o(1))\sqrt{\ln N})$, $C'=C\sqrt{\ln 2}<2.17035$ | Elsholtz–Roth 2026, arXiv 2611.40206v1 (preprint) | reported |
| lower | $r_3(N)\ge N\exp(-(C'+o(1))\sqrt{\ln N})$, $C'<2.15598$ ($C<2.58960$; $(\mathbb{Z}/m\mathbb{Z})^n$ base $c=0.559323$, exponent $1/2$ unchanged) | This repository (v0.22.0, `TiltedReducibleTower.lean`, Paper 12, unrefereed) | proof-checked |

With $G_3(N)=\log(N/r_3(N))$, these give the defect-exponent window $1/6\le\liminf\frac{\log G_3(N)}{\log\log N}\le\limsup\frac{\log G_3(N)}{\log\log N}\le\frac12$, which is open.

| quantity | current statement | label |
|---|---|---|
| $r_3(N)$, defect exponent window | $r_3(N)\le N\exp(-c(\log N/\log\log N)^{1/6})$ (Raghavan 2026, preprint); lower bound $N\exp(-C\sqrt{\log N})$ (555tery, kernel-checked) | upper `reported`, lower `proof-checked`; window $[1/6,1/2]$, open |
| $\beta_3(D)$, three terms, differences at most $D$ | **exact through $D=84$**, including $\beta_3(52\text{--}64)=14/65$ (intercept 466, `Cutoff52Plateau.lean`), **$\beta_3(65\text{--}68)=14/69$** (intercept 530, `Cutoff65Plateau.lean`), and **$\beta_3(69\text{--}84)=1/5$** (intercept 39, `Cutoff69Plateau.lean`); **strict break below $1/5$ at $D=85$:** $17/91 \le \beta_3(85\text{--}90) \le 5/26 < 1/5$ (`CutoffFrontierV021.lean` + C++20/Safe Rust exact parity) | computer-assisted (C++20/OpenMP/BMI2 ASM + Safe Rust + Zig `ReleaseSafe`); compression/witness/sharpness/strict-prefix 6-kernel Lean-checked |
| $\beta_4(D)$, four terms | **exact through $D=34$**, including $16/39$ at 22, $11/27$ for 23–26, and **$2/5$ for 27–34** (sharp intercept 32, `Cutoff27Plateau.lean`); **strict break below $2/5$ at $D=35$:** $21/55 \le \beta_4(35\text{--}54) \le 5/13 < 2/5$ (20 cutoffs within $2/715$, `CutoffFrontierV021.lean` + C++20/Safe Rust) | [certificate, dual Rust+Go replay, and 5/6-kernel Lean proofs](lab/cutoff27-34/README.md) · [`lab/higher_lasserre_chain/`](lab/higher_lasserre_chain/README.md) |
| $\beta_5(D)$, five terms | $16/25$ for $7\le D\le24$; **$\beta_5(25\text{--}26)\in[5/9, 11/19]$** (narrowed from $3/5$ via $19 f_{5,25}(n)\le 11n+182$ and bit-exact C++20/Rust parity at $13/22$, `Cutoff5_25.lean`, `CutoffFrontierV021.lean`) | computer-assisted (C++20 + Safe Rust + Go); tree soundness & witnesses 6-kernel Lean-checked |
| $\beta_6(D)$, six terms | **exact through $D=10$** ($D=5:11/15$, $D=6:5/7$, **$D=7:28/41$**, **$D=8:277/412$** with minimal period $\ge 412$, **$D=9:75/112$**, **$D=10:17/26$**) and **$\beta_6(11)\in[13/20, 15/23]$** (width $1/460$); **all-period cyclic ceiling $\sup_{P\ge 8}\operatorname{cap}_6(\mathbb{Z}_P)/P \le 2/3$** separating $D=7,8,9$ (`K6RothEscape.lean`, `RothEscapeCascade.lean`, `GeneralCompression.lean`, `HigherCutoffsFrontier.lean`, `CutoffFrontierExt.lean`) | computer-assisted (4-language ASM/C++20/Safe Rust/Zig `127.66M` edges + tamper controls); compression, witnesses & cyclic ceilings 6-kernel Lean-checked |
| $\beta_7(D)$, seven terms & universal prime laws | **world-first exact $k=7$ ladder across 47 of the first 48 cutoffs (`+47` entries; `+164` total beyond Raff–Zeilberger 2009):** universal all-prime $\beta_p(1\text{--}(p-1))=(p-1)/p$ (`beta_p_exact_all_primes`) & Cantor floor $\beta_p(1\text{--}(p^2-1))\ge (p-1)^2/p^2$ (`prime_sq_cantor_lower_all_primes`); exact Roth-escape spike **$\beta_7(7)=37/49$** ($M=247$, step-8 escape), sharp bracket **$36/49 \le \beta_7(8) \le 31/42$** (width $1/294$), and exact 40-cutoff plateau **$\beta_7(9\text{--}48)=36/49$** ($M=288$) (`CutoffK7ExactLadder.lean`, `palomar-package/`, `lab/k7_exact_ladder/`) | computer-assisted (bit-exact Zig 0.17.1 `tzcntq` + Safe Rust `30.98M` edges + 3/3 tampers); all-prime theorems, witnesses & transfer 6-kernel Lean-checked |
| $\beta_8(D)$, composite eight terms | **first exact composite $k=8$ cutoff ladder beyond Raff–Zeilberger 2009:** unconditional 6-kernel Lean **$\beta_8(1)=7/8$** and **$\beta_8(2\text{--}6)=6/7$** (25-state Bellman–Ford `phi25` refuting naive $13/15$ via step-2 8-AP, `FrontierV022Cert.lean`), plus period-56 witnesses and 4-language bit-exact closures (`50,557,873` edges across C++20/BMI2, Safe Rust, Zig, ISO C11 + NASM Assembly) proving **$\beta_8(7)=11/14$**, **$\beta_8(8\text{--}9)=43/56$**, and **$\beta_8(11\text{--}13)\in[3/4, 13/17]$** (`lab/v022_unified_chain/`, Paper 12) | `D=1..6` and period-56 lower witnesses: 6-kernel Lean `proof-checked`; `D=7..13` upper closures: 4-language `computer-assisted` |
| Groups, $\mathrm{SA}_t$, Lasserre & saturation | **Q6 CLOSED EXACT: $\lim U_{\mathrm{full}}(N)/N = 6/13$** (`SA2ExactLimit.lean` + independent 2D Følner `SA2ExactSixThirteenths.lean`); exact all-$k$ $\lim\mathrm{SA}_1(H_k)/N=\frac{(k-1)^2}{k^2-k+1}$ (`SAHierarchyExact.lean`) & **universal Rook-Placement SA law + algebraic $r=1,2,3$ Rook-Duality + 5-tier strict tower + $H_{12}$ exact ladder** ($\lim\mathrm{SA}_2(H_4)/N=21/34$, $\lim\mathrm{SA}_2(H_5)/N=52/73$, **$\lim\mathrm{SA}_2(H_6)/N=105/136$**, **$\lim\mathrm{SA}_2(H_8)/N=301/358$**, $\mathrm{SA}_2(H_{11})\in[910/1021,41/46]$, **$\lim\mathrm{SA}_2(H_{12})/N=1221/1354$**, sharp $\mathrm{SA}_3(H_4)\le 12672/23197$, $\mathrm{SA}_3(H_5)\le 30071800/45541347$, $\mathrm{SA}_3(H_6)\le 9061210/12349019$, $\mathrm{SA}_4(H_3)\le 220840/600631<3/8$, exact non-symmetric cyclic $\mathrm{SA}_3(H_3(\mathbb{Z}_p))/p=8/21$ & **$H_4(\mathbb{Z}_p)$ phase transition at $p=13$**, `RookFolnerSA.lean`, `RookFolnerTower.lean`, `RookFolnerSAExt.lean`, `Round3SATowerSharp.lean`, `CyclicSA3H4Transition.lean`, `SA2ExactLadderExt.lean`); **Q7 ORDER-2 SHARP $N/10$, CRITICAL-DIAGONAL DEGREE-6 SoS $L_3^+(H_4(N))\ge N/17$, LOCALIZED $H_4$ & UNIVERSAL HIGHER-ORDER LASSERRE CLOSED:** **$L_2^+(H_3(N))\ge N/10$ in 6-kernel Lean** (`Lasserre2Sharp10.lean`, +60% over `Lasserre2LinearBarrier.lean` $N/16$), **critical-diagonal Degree-6 SoS $L_3(H_4(N))\ge L_3^+(H_4(N))\ge N/17$ for all $N$ via $Q_1/C_6$ lifting** (`Lasserre3H4Final.lean`, 6/6 kernels), **inequality-localized $M_1((3-\sum x_e)\mu)\succeq 0$ on $H_4(N)$ + all-level $L_t^+(H_k)\ge N/5$** (`LasserreAllLevelBarrier.lean`), **universal $L_r^+(H_k(N))\ge \frac{2}{7}N$ ($\forall r\ge 2, k\ge 2r$), abstract bounded-pair-codegree linear blindness ($\forall r\ge 1, k\ge r+2$, Degree-6 SoS on $H_5$ & Degree-8 SoS on $H_6$), and exact $k=r+1$ sharpness** (`HigherOrderLasserreBarrier.lean` + 6-kernel Palomar packages `lean/palomar_higher_lasserre/` & `lean/palomar_frontier_chain/`); **first strict $L_3^+(\mathbb{Z}_{13}) < L_2^+(\mathbb{Z}_{13})$** (`Lasserre3CyclicSOS.lean`) + exact cyclic $p=5\text{--}37$/$p=41$ gap (`lab/neon_spectral_sos/`); **all 11/11 order-64 abelian optima in Lean** (`Order64AbelianComplete.lean` + 345/345 LRAT), $\alpha_4(H_5)=42$, **exponential $(\mathbb{Z}/4\mathbb{Z})^n$ surplus collapse $\alpha_4\le 2^{2n-1}+n+1$ ($\forall n\ge 2$) + record $128\le \alpha_4((\mathbb{Z}/4\mathbb{Z})^4)\le 133$ in Lean** (`Z4SurplusCollapse.lean`, Pareto-MILP exact `128`, CaDiCaL `Z_4^5` 512-UNSAT), **Sabatini 2026 Lemmas 2.1 & 3.2 + exact $\alpha_3(\mathrm{Heis}(3))=\alpha_3(\mathbb{F}_3^3)=9$ + `Twist2`/`E_d^\pm` $H_0$ obstruction** (`SabatiniNilpotentBridge.lean`), infinite non-abelian $D_{2n}/Q_{4n}/E_d^\pm$ & order-16/32 atlases ($Q_{32}=8<9\le\alpha_3(A)$); **all-$m$ Csajbók–Nagy cyclic 3-AP saturation ($|A|^2<4m$, $\forall m\ge 1$) unified with $k\ge 4$ energy dichotomy** (`CyclicSaturationSqrt.lean`), **$s_5(43^t)\le 20^t < N^{4/5}$**, **universal prime-$k$ saturation $s_p(p^t)\le (p-1)^t$ ($k=7,11,13,17,19,23$) + exact $s_5(1\text{--}42), s_6(1\text{--}35)$** (`HigherKSaturation.lean`, `PrimeBaseSaturation.lean`, `SaturationEnergyGap.lean`) | Q6, Rook-SA & $r=1,2,3$ duality, $H_{12}$, cyclic $H_3/H_4$ transitions, $L_2^+\ge N/10$, $L_3^+(H_4)\ge N/17$, localized $H_4$, universal higher-$r$ Lasserre, $L_3<L_2$, 11/11 order-64, $(\mathbb{Z}/4)^n$ collapse & $128$ witness, Sabatini + $\mathrm{Heis}(3)=9$, $D_{2n}/Q_{4n}/E_d^\pm$, Csajbók–Nagy all-$m$, $s_5(43^t)$, prime-$k$ $s_p(p^t)$: 5/6-kernel Lean `proof-checked`; Pareto-MILP $\alpha_4(\mathbb{Z}_4^4)=128$, `Z_4^5` UNSAT, $H_5$, $p=23,29$, order-32 LRAT, $s_5/s_6$ lower: `computer-assisted` (linear scaling of $L_3(H_3(N))$ open) |
| Maker–Breaker, Avoider–Enforcer, Q9 & QRNG | General **$k$-AP Erdős–Selfridge Potential Theorem** (`ErdosSelfridgeKAP.lean`), dual all-$N$ Lean thresholds for **$k=3$ ($5/10$)** and **$k=4$ ($13/17$, `MakerBreaker4AP.lean`, `MakerBreakerKAPMaster.lean`)**, **exact $k=5$ Maker-first $M_{\mathrm{MF}}(5)=28$** (`MakerBreaker5APFinal.lean` $\forall N\ge 28$; dual C++20/Rust $N\le 27$) + tightened **$31\le M_{\mathrm{BF}}(5)\le 35$** (all 18/18 Breaker openings refuted at $N=35$ with 8/8 exact $k=3,4$ self-checks, `lab/v022_unified_chain/`), and **standard-axiom 3-AP Avoider–Enforcer parity paradox** (`lab/neon_spectral_sos/`); triple-verified `N=87..100` (`OI24` closed) + **dual-verified Q9 counts through $N=122$** (`N=104, 111, 114, 121, 122` jump points, refuting the unique-maximizer failure heuristic at $N=114, 122$, `FrontierV022Cert.lean` + Zig LTR / C++20 RTL); **6-kernel localizing Krawtchouk–Lasserre hypergraph & zero-gap Steiner ($\Delta=1$) barriers $L_t^{\mathrm{loc}+}(E)\ge N/2$** (`LasserreLocalizingExact.lean`, `KrawtchoukLocalizingHypergraphs.lean`, explicit $\mathrm{AG}(2,4)$) + **6-kernel ZeHua Lu 2026 cap-set certification** ($\Lambda > 2.229206468135675727981404$, `ZeHuaLuCapSetCert.lean`, external Appendix C DP isolated); exact integer $S_2\in\{0,2,3,5\}$ Moonlab separation & pre-registered honest null QRNG ablations (**73/73 = 100%** Build Standard `B29`–`B31`) | $k$-AP ES, $k=3,4$, $k=5$ ($N\ge 28$), AE parity, localizing hypergraphs/Steiner, ZeHua Lu 2026: 6-kernel Lean `proof-checked`; $N\le 27$, BF $[31,35]$, Q9 $N\le 122$, QGTL: `computer-assisted`; QRNG null: `verified` |
| P1 Theorem 5.3, sandwich of $\beta_3(D)$ by $r_3$ | proved for every $D$ | Lean (Mathlib), `GrokStmt.thm5_3` |
| finite $r_k(N)$ & certified SAT | **`r_3(0..49)`**, `r_4(0..30)`, `r_5(0..28)`, `r_6(0..29)` (**140 exact values** kernel-checked in default CI: `MaxCardBitFast48`, `GrokMaxCardBitFast49`, `MaxCardHigherK`); two Lean 4.35.0 LRAT checkers (`LratSoundness`, `LeanLRAT`); 312 `cake_lpr` + 110 Verified-LRAT + dual stdlib DRAT/RUP checkers (`lab/sat/`) | Lean (`proof-checked`) + `cake_lpr` / LRAT / DRAT (`computer-assisted`) |

**Verify in one command.** With [`just`](https://github.com/casey/just), Python 3.12 and [elan](https://github.com/leanprover/elan) installed, run `just ci-local` from the repository root. It runs the text, number and novelty checks, the regression tests and the kernel checks of the finite Lean facts, which are what the required Grok workflows run. `just papers` rebuilds and verifies the five PDFs, and `just --list` shows every recipe.

**Sync a Windows workstation with GitHub.** From PowerShell 7 or Windows PowerShell 5.1, run [`scripts/local-sync.ps1`](scripts/local-sync.ps1). The default `-RepoPath` is `Z:\[Vibe Coded (AI)]\OpenCode & Abliterated Heretic Uncensored\Erdos 142`. The script checks tools and free RAM, stashes local changes, fetches, fast-forwards `main` (`git pull --ff-only`; it never rebases or force-pushes), pushes any local commits, and runs `just ci-local` (or the same Python checks if `just` is missing). Optional `-Lean` compiles the Mathlib Lean files and, when at least 14 GiB of RAM is free, the 12 GiB `GrokMaxCardEnumTable` theorem that default CI cannot run; `-Certs` runs the certificate inventory. It then prints recent Actions runs on `main`, the latest release and the repository About. `-Release vX.Y.Z` creates that GitHub release only after the local checks pass, attaching the five paper PDFs and `SHA256SUMS` (the tag must already exist on origin). `-DryRun` plans the same steps without changing anything. A matching Bash script is [`scripts/local-sync.sh`](scripts/local-sync.sh). Timestamped logs go to `.tmp/local-sync/`.


**Repository map.** [System design diagrams](docs/SYSTEM_DESIGN.md) (layout, pipeline, claims to evidence, entity model, CI) · [Terminology, notation and LaTeX style](docs/TERMINOLOGY.md) · [Dual checklist audit (Build Standard + Playbook)](docs/CHECKLIST_AUDIT.md) · [Playbook v1.3 43-item scorecard](docs/PLAYBOOK_V13_COMPLIANCE.md) · [Architecture](docs/architecture.md) · [Principles](docs/PRINCIPLES.md) · [Ergonomics](docs/ERGONOMICS.md) · [Lean source index](docs/LEAN_INDEX.md) · [Repository map](docs/REPO_MAP.md) · [Lean coverage of P1](grok-dossier/lean-coverage/COVERAGE.md) · [Claim register](CLAIMS.md) · [Limitations](LIMITATIONS.md)

- **Status:** working atlas, v0.22.0 (Edition 10.0; latest tagged [release v0.21.0](https://github.com/0thernes/erdos-142-atlas/releases/tag/v0.21.0)). Erdős #142 remains open. The publications are unrefereed.
- **Repo:** https://github.com/0thernes/erdos-142-atlas
- **Owner:** Alex Donahue (0thernes)
- **Agent:** OpenCode Go — GLM 5.3 Abliterated Max
- **Co-workers:** Owner-declared collaborators include Astra 6.2, Fable 5.2 / Opus 5.5, Neon 4, OpenCode Go with GLM and other models, MiniMax 3.1 Pro, and GrokBot Grok 4.7 / Composer 3.0. Individual artifacts record their own provenance.
- **Problem:** [erdosproblems.com/142](https://www.erdosproblems.com/142) — $10,000, open
- **Prior work:** `ERDOS_142.md`, `FRONTIER.md`, `SCALE_COMPARISON.md`, `RESEARCH_ROUTES.md`, `erdos142-codex-computation/`, `opus-dossier/`, `REPORT FROM ABLITERATED GLM 5.3.txt`

---

**Single-topic journal submission suite (`papers/journal/`).** Thirteen focused, de-bundled AMS-LaTeX manuscripts carved cleanly out of the atlas for peer-reviewed venues (with clean-room `arxiv_submission.tar.gz` bundles, `SHA256SUMS`, zero overfull boxes, zero quantum/QRNG clutter in pure-mathematics manuscripts, and permanent CI guard `lab/tests/test_journal_papers.py`) are indexed in [`papers/journal/INDEX.md`](papers/journal/INDEX.md): [Paper 1 (Rook–Følner Sherali–Adams)](papers/journal/paper1-rook-folner-sa/dist/Donahue_2026_rook_folner_sa.pdf) · [Paper 2a ($\mathrm{AG}(3,5)$ 3-Cap = 42)](papers/journal/paper2a-ag35-cap42/dist/Donahue_2026_ag35_cap42.pdf) · [Paper 2b (Finite-Group 4-AP Caps & Order-64 Staircase)](papers/journal/paper2b-finite-group-ap4/dist/Donahue_2026_finite_group_ap4.pdf) · [Paper 3 (Universal Higher-Order Lasserre Blindness, Order-2 $L_2^+ \ge N/16$ & Degree-6 SoS)](papers/journal/paper3-lasserre-sos-barriers/dist/Donahue_2026_lasserre_sos_barriers.pdf) · [Paper 4 ($k$-AP Saturation, Prime-$k$ Lifting & Exact $s_4, s_5, s_6$)](papers/journal/paper4-ap-saturation/dist/Donahue_2026_ap_saturation.pdf) · [Paper 5 (Bounded-Difference Cutoffs & $k=3,4,5,7$ Plateau Breaks)](papers/journal/paper5-bounded-difference-cutoffs/dist/Donahue_2026_bounded_difference_cutoffs.pdf) · [Paper 6 (Zero-Mathlib 6-Kernel Lean 4, Palomar Contract & Statement Fidelity)](papers/journal/paper6-lean-multiagent-verification/dist/Donahue_2026_lean_multiagent_verification.pdf) · [Paper 7 (Algebraic & Polynomial Obstruction Chain)](papers/journal/paper7-algebraic-polynomial-obstructions/dist/Donahue_2026_algebraic_polynomial_obstructions.pdf) · [Paper 8 (Degree-6 SoS $L_3^+(H_4) \ge N/17$ & Exact Sherali–Adams Phase Transitions)](papers/journal/paper8-degree6-sos-and-duality/dist/Donahue_2026_degree6_sos_and_duality.pdf) · [Paper 9 (Zero-Residual Cap-Set SoS & Physical-Space $L_3^+(H_4) \ge N/65$)](papers/journal/paper9-capset-sos-and-h4-barrier/dist/Donahue_2026_capset_sos_and_h4_barrier.pdf) · [Paper 10 (Extraspecial Arf–Witt Laws, Even-Order Baer Obstructions & $\Theta(\sqrt{N})$ Saturation)](papers/journal/paper10-arf-witt-sabatini-saturation/dist/Donahue_2026_arf_witt_sabatini_saturation.pdf) · [Paper 11 (Zero-Gap $(\mathbb{Z}/4\mathbb{Z})^n$ Phase Transition, All-Order Lasserre & Degree-6 Additive Energy)](papers/journal/paper11-z4-zero-gap-and-all-order-lasserre/dist/Donahue_2026_z4_zero_gap_and_all_order_lasserre.pdf) · [Paper 12 (Slope-Tilted Reducible Towers, Localizing Hypergraph Steiner Barriers, ZeHua Lu Certification, Composite $k=8$ Cutoffs, $M_{\mathrm{BF}}(5)\le 35$ & Q9 $N\le 122$)](papers/journal/paper12-tilted-towers-and-unified-frontiers/dist/Donahue_2026_tilted_towers_and_unified_frontiers.pdf).

**Paper series (v0.20.0, Edition 8.0).** Five papers built from one repository state, Markdown and PDF, in [`papers/suite/`](papers/suite/README.md): [P1 Main White Paper](papers/suite/E142-P1-Main-White-Paper.pdf) · [P2 Methods, Verification and Audit](papers/suite/E142-P2-Methods-Verification-Audit.pdf) · [P3 Navigator](papers/suite/E142-P3-Navigator.pdf) (start here: contents, index, glossary) · [P4 Atlas maps](papers/suite/E142-P4-Atlas.pdf) · [P5 Open Problems, Errata and Risks](papers/suite/E142-P5-Open-Problems-Risk-Register.pdf).

The [frontier addendum](papers/suite/FRONTIER-ADDENDUM.md) identifies **117 exact cutoff entries** beyond Raff and Zeilberger’s printed table (closing $\beta_3(52\text{--}64)=14/65$, $\beta_3(65\text{--}68)=14/69$, and **$\beta_3(69\text{--}84)=1/5$**; $\beta_4(27\text{--}34)=2/5$; tightening $\beta_5(25\text{--}26)\in[5/9, 3/5]$; closing $\beta_6(6\text{--}10)$ beyond RZ's $\beta_6(5)=22/30=11/15$ + all-period cyclic ceiling $\sup_{P\ge 8}\operatorname{cap}_6(\mathbb{Z}_P)/P \le 2/3$; **closing P5 Q6 with zero gap at $\lim U_{\mathrm{full}}(N)/N = 6/13$** across [`SA2ExactLimit.lean`](lean/SA2ExactLimit.lean) and [`SA2ExactSixThirteenths.lean`](lean/SA2ExactSixThirteenths.lean) + universal Rook-Placement SA limits in [`SAHierarchyExact.lean`](lean/SAHierarchyExact.lean)/[`RookFolnerSA.lean`](lean/RookFolnerSA.lean); proving **strict $L_3^+(\mathbb{Z}_{13})<L_2^+(\mathbb{Z}_{13})$** in [`Lasserre3CyclicSOS.lean`](lean/Lasserre3CyclicSOS.lean) + **$L_2(H_3(N))\ge N^{2/3}/2$** & cyclic `p=5..37`/`p=41` gap in [`lab/neon_spectral_sos/`](lab/neon_spectral_sos/README.md); closing **all 11/11 order-64 abelian optima in Lean** in [`Order64AbelianComplete.lean`](lean/Order64AbelianComplete.lean) + $\alpha_4(H_5)=42$ + infinite non-abelian $D_{2n}/Q_{4n}/E_d^\pm$ and order-16/32 atlases; and proving **$s_5(43^t)\le 20^t < N^{4/5}$** + super-$\sqrt{N}$ separation in [`PrimeBaseSaturation.lean`](lean/PrimeBaseSaturation.lean)/[`SaturationEnergyGap.lean`](lean/SaturationEnergyGap.lean)), compares the contributions from all six research lanes, and gives the limits of the priority search. Its [quantum-walk table](lab/comb042_replay/extremal_supports.tsv) reports five exact observables for every maximum 15-site support in [1,40].

The [atlas academic edition](white-paper/INDEX.md) contains the full text and machine-readable registers. Its appendices include the [review of certified results](docs/research/SCIENTIFIC_REVIEW.md), [27-repository Tsotchke inventory](docs/research/ECOSYSTEM.md) and [contributor evidence record](docs/research/RESEARCH_PROVENANCE.md). Reproduce the publication checks from the [edition verification record](docs/research/EDITION_CHECKS.md). The [repository checklist](repo-checklist/README.md) records the Build Standard audit (**73/73 = 100.0%**) and its item-level results.

The [local-density specialist paper](papers/local-density/INDEX.md) includes the eleven-format edition, exact finite inequalities and their replay instructions. The standalone [spectral/SoS & Lasserre-2 frontier preprint](lab/neon_spectral_sos/paper/Donahue_2026_erdos142_spectral_sos_frontier.pdf) ([`lab/neon_spectral_sos/`](lab/neon_spectral_sos/README.md), 18 Lean modules, 46 audited theorems, 5-kernel verified) establishes the all-$N$ $L_2(H_3(N))\ge N^{2/3}/2$ barrier, exact cyclic $L_2(\mathbb{Z}_p)=\operatorname{cap}_3(\mathbb{Z}_p)$ for $p=5\text{--}37$ and the first prime integrality gap at $p=41$ ($L_2(\mathbb{Z}_{41})\ge 10.293788 > 9$), interval $L_2(H_3(N))<0.400$ at $N=28,29$, and the standard-axiom 3-AP Avoider–Enforcer parity paradox. The standalone [frontier-chain specialist monograph](papers/frontier_chain/erdos142_q14_q9_k6_frontier.pdf) ([LaTeX source](papers/frontier_chain/erdos142_q14_q9_k6_frontier.tex), [`lab/neon_frontier_chain/`](lab/neon_frontier_chain/README.md), [6-kernel receipt](lab/neon_frontier_chain/results/six_kernel_audit.json)) documents the exact 5-AP Maker–Breaker threshold $M_{\mathrm{MF}}(5)=28$ (`MakerBreaker5APFinal.lean`) + $31\le M_{\mathrm{BF}}(5)\le 37$ (tightened to $\le 36$ in `lab/affine_folner_suite/`), the new `Q9` log-concavity failure at $N=104$ (`OI24` closed), the constructive all-period cyclic ceiling $\sup_{P\ge 8}\operatorname{cap}_6(\mathbb{Z}_P)/P \le 2/3$ (`RothEscapeCascade.lean`), binary-trie `SA2FullCerts.lean`, and sharper `H5AffineCap.lean`. The standalone [chained frontier technical monograph](papers/chained_frontier/erdos142_chained_breakthroughs.pdf) ([LaTeX source](papers/chained_frontier/erdos142_chained_breakthroughs.tex)) presents `E34`/`SAHierarchyBlindness`, universal exponent-4 `Exponent4GroupBound` + infinite-dimensional `Z4RankObstruction` dichotomy, `GeneralCompression` + `HigherCutoffsFrontier` $\beta_6(7\text{--}11)$ dual Zig/Rust verification in [`lab/zig_dflow_frontier/`](lab/zig_dflow_frontier/README.md), and native Eshkol/Moonlab/QGTL/QRNG bridges in [`lab/tsotchke_quantum_bridges/`](lab/tsotchke_quantum_bridges/README.md) together with the 5-kernel / 6-run certification audit ([`six_kernel_chain_audit.txt`](lab/zig_dflow_frontier/six_kernel_chain_audit.txt)). Four additional standalone AMS-LaTeX monographs unified through v0.20.0 document the newest pillars in full: [Four-Pillar Frontier](papers/four-pillar-frontier/four_pillar_frontier.pdf) (`L_3^+ < L_2^+`, Avoider–Enforcer oscillations, Order-16/32 non-abelian atlases, exact $s_4(1\text{--}46)$), [Order-64 Commutator Rigidity Staircase](papers/nonabelian_staircase/erdos142_commutator_staircase.pdf) (`36,36,36,34,32` + 112,319-step Binary-Totalizer Lean LRAT), [Affine Følner Chain](papers/affine-folner-chain/dist/Donahue_2026_erdos142_affine_folner_chain.pdf) (Rook-Placement SA + infinite $D_{2n}/Q_{4n}$), and [Exact Barriers, Order-64 & Saturation](papers/exact-barriers-order64-saturation/erdos142_barriers_sat_order64.pdf) (11/11 order-64 abelian + $s_5(43^t) \le 20^t$ + 5-kernel $6/13$). The [cutoff-doubling study](seats/astra-cutoff-doubling.md) and the [complete size counts for maximal sets through length 40](lab/tsotchke_fit/saturation.md) give the P2 and P6 research updates. The authoring, rendering and validation commands run in this repository on Z:. The workstation’s two I: collections hold the external standards and finished deliveries.

For every $k\ge4$, an inclusion-maximal progression-free set of odd size $s$ in an $N$-site interval satisfies $N\le s(s-1)+1$. The proof explains why a missing midpoint prevents the same argument at $k=3$. The graph-solver audit includes two rejected false certificates and a before-and-after timing comparison on identical inputs. [Parity theorem and finite replay](lab/saturation_endpoints/README.md) · [Solver counterexamples and measurements](lab/mcode_graph_replay.md) · [Repository source inventory](AUDIT_REVIEW.md)

## Sparse differences and a stronger three-term construction

For triples with forbidden steps 1 and 3, Lean gives the exact maximum on **every**
interval of $n$ sites. It is $\lceil 4n/7\rceil$ for $n\ne 5$, and it is 4 at
$n=5$. A 12-site obstruction and a translated period-seven construction give the
upper and lower bounds. [Proof and reproduction](lab/sparse_formal/one_three_density.md)

The worst two forbidden steps for triples are dilates of `{1,3}`, with exact density `4/7`. The proof gives the density for every pair and extends to every prime progression length. A separate transfer theorem bounds the cost of replacing all differences by a sparse list. Elsholtz and Roth report an improved natural-log coefficient below 2.17035 in Theorem 1.2 of [their November 30 preprint](https://arxiv.org/html/2611.40206v1). An independent Lean replay confirms 555tery’s lower-bound coefficient `2√ln(250/73)` while the exponent window remains `[1/6,1/2]`. [Sparse differences](seats/astra-sparse-differences.md) · [Pair formulas](seats/astra-pair-formulas.md) · [Constant replay](seats/astra-constant-replay.md)

On 64 sites the complete 11/11 abelian 4-AP-free census (plus the modulus-four Heisenberg group $H_4 = 32$) spans from 64 in $(\mathbb{Z}/2\mathbb{Z})^6$ down to the unique minimum **24 in $\mathbb{Z}/64\mathbb{Z}$** (closing `OI07` via independent C++20 parity-split and 78 CaDiCaL DRAT/RUP orbit proofs), with 36 in $(\mathbb{Z}/4\mathbb{Z})^3$, 28 in $(\mathbb{Z}/8\mathbb{Z})^2$, and 26 in both $\mathbb{Z}/2\mathbb{Z}\times\mathbb{Z}/32\mathbb{Z}$ and $\mathbb{Z}/4\mathbb{Z}\times\mathbb{Z}/16\mathbb{Z}$. [Complete order-64 census](lab/z64_control/README.md) · [Lean $\mathbb{Z}_2$-doubling and exact proofs](lean/Order64Abelian.lean) · [Independent 28-site proof](lab/astra_heisenberg/z8_square.md) At modulus five the exact affine and Heisenberg cap maximum is now closed self-contained at **$\alpha_4(H_5)=m_3(\mathrm{AG}(3,5))=42$** (`lean/HeisenbergH5.lean` $+606>0$ 155-plane double counting + 128.98B-node Rust 10-plane and dual Rust/Go 11-plane exhaustion, resolving the Edel–Landjev 2010 §4.1 affine 0-plane question). [Self-contained $H_5$ proof and replays](lab/heisenberg_h5/README.md) · [Prior projective analysis](lab/astra_heisenberg/five.md)

The Maker–Breaker 3-AP ($5/10$, [MakerBreaker3AP.lean](lean/MakerBreaker3AP.lean)) and 4-AP ($13/17$ + Erdős–Selfridge 1973, [MakerBreaker4AP.lean](lean/MakerBreaker4AP.lean), [MakerBreakerKAPMaster.lean](lean/MakerBreakerKAPMaster.lean)) game thresholds plus the general $k$-AP Erdős–Selfridge Potential Theorem ([ErdosSelfridgeKAP.lean](lean/ErdosSelfridgeKAP.lean)) are proved for every $N:\mathbb{N}$ in zero-Mathlib Lean 4, and for 5-APs [MakerBreaker5APFinal.lean](lean/MakerBreaker5APFinal.lean) proves $\forall N\ge 28$ unconditionally (paired with dual C++20/Rust proving $M_{\mathrm{MF}}(5)=28$ exact and $31\le M_{\mathrm{BF}}(5)\le 37$). P1 Propositions 5.8 and 5.16 are proved in Mathlib Lean 4 ([GrokProp58.lean](grok-dossier/lean-ci/proofs/GrokProp58.lean), [GrokProp516.lean](grok-dossier/lean-ci/proofs/GrokProp516.lean)), and formalization bugs `E33` and `E34` are kernel-proved and repaired via two independent unconditional zero-Mathlib Lean 4.35.0 proofs of Theorem 5.13 ([SA2CertsKernel.lean](lean/SA2CertsKernel.lean) oct-trie + $N=40$ record, and [SA2FullCerts.lean](lean/SA2FullCerts.lean) binary-trie). Across v0.10.0–v0.20.0, Lean coverage of P1 reached **23 proved, 6 decide, 8 partial, 0 open, and only 1 non-mathematical prose row in `not formalizable now`** (`E13`, spanning `327` `.lean` files, **`315` proved-tier files**, **`127` default CI targets**, **`202` `lean_lib` modules**, **`5,677` proved-tier theorems**, and **`411 + 39` audited `#print axioms` statements (`450` total, plus `10` in `VerifyLinearL2Axioms.lean`)** with zero `sorry`/custom axioms): unified across Edition 7.0–8.0 are **unconditional Order-2 Lasserre linear blindness $L_2(H_3(N)) \ge L_2^+(H_3(N)) \ge N/16$ for all $N \in \mathbb{N}$** ([Lasserre2LinearBarrier.lean](lean/Lasserre2LinearBarrier.lean), [VerifyLinearL2Axioms.lean](lean/VerifyLinearL2Axioms.lean), resolving the Order-2 SDP half of `Q7`), the **5-group Order-64 Commutator Rigidity Staircase (`36,36,36,34,32`)** closing `H_4 = 32` & `Twist2 = 34` via 112,319-step Binary-Totalizer Lean LRAT ([Order64CommutatorStaircase.lean](lean/Order64CommutatorStaircase.lean), [VerifyStaircaseAxioms.lean](lean/VerifyStaircaseAxioms.lean)) + central-square decoupling $\alpha_4(Q_8 \times Q_8) = 28 < 32$; complete 5-kernel **Avoider–Enforcer $k$-AP parity oscillations** ([AvoiderEnforcerOscillation.lean](lean/AvoiderEnforcerOscillation.lean): all-$N,k$ Step-2 parity monotonicity, exact all-$N$ $k=3$, quadruple $k=4$ oscillation `10..15` AF / `11..16` EF, Zig/C++20 $N=16$ AF closure); and **exact 4-AP saturation census `s_4(1..46)`** ([SaturationK4Exact.lean](lean/SaturationK4Exact.lean): universal $N \le |S|^2$ vs $2N \le 3|S|^2-|S|$ $\sqrt{3/2}$ separation, LeanLRAT `s_4(1..22)`, Zig `s_4(1..46)` + 30/30 CaDiCaL LRAT proofs), alongside: zero-Mathlib Lean 4.35.0 proves general Lemma 5.2 and Theorem 5.4 ([StrictPrefixReduction.lean](lean/StrictPrefixReduction.lean), [GeneralCompression.lean](lean/GeneralCompression.lean)), **complete unconditional Proposition 5.7 (`D=12` Roth escape) and the full Raff–Zeilberger ladder $\beta_3(1\text{--}18)$** ([StrictPrefixCertEngine.lean](lean/StrictPrefixCertEngine.lean), [RothEscapeD13.lean](lean/RothEscapeD13.lean), [RothEscapeD12.lean](lean/RothEscapeD12.lean)), exact $\beta_6(1\text{--}6)$ + cyclic ceiling $5/7$ ([K6RothEscape.lean](lean/K6RothEscape.lean)) and constructive all-period cyclic ceiling $\sup_{P\ge 8}\operatorname{cap}_6(\mathbb{Z}_P)/P \le 2/3$ ([RothEscapeCascade.lean](lean/RothEscapeCascade.lean)), complete Theorems 5.10 and 5.11 ([SheraliAdams1Certs.lean](lean/SheraliAdams1Certs.lean), [PSDSeparation.lean](lean/PSDSeparation.lean)), **dual independent zero-gap closures of P5 Q6 $\lim U_{\mathrm{full}}(N)/N = 6/13$** ([SA2ExactLimit.lean](lean/SA2ExactLimit.lean), [SA2ExactSixThirteenths.lean](lean/SA2ExactSixThirteenths.lean)), exact all-$k$ $\lim \mathrm{SA}_1(H_k)/N = \frac{(k-1)^2}{k^2-k+1}$ ([SAHierarchyExact.lean](lean/SAHierarchyExact.lean)), the universal **Rook-Placement SA law** with exact $\lim \mathrm{SA}_2(H_4)/N = 21/34$, $\lim \mathrm{SA}_2(H_5)/N = 52/73$, and $\mathrm{SA}_3(H_3) \le 8/19 < 6/13$ ([RookFolnerSA.lean](lean/RookFolnerSA.lean)), all-round Sherali–Adams linear gaps ([SheraliAdamsBarrier.lean](lean/SheraliAdamsBarrier.lean), [SAHierarchyBlindness.lean](lean/SAHierarchyBlindness.lean), [SheraliAdamsHierarchyBarrier.lean](lean/SheraliAdamsHierarchyBarrier.lean), [SheraliAdamsUniversal.lean](lean/SheraliAdamsUniversal.lean)), **first strict $L_3^+(\mathbb{Z}_{13}) < L_2^+(\mathbb{Z}_{13})$ separation** ([Lasserre3CyclicSOS.lean](lean/Lasserre3CyclicSOS.lean)) + all-$N$ $L_2(H_3(N))\ge N^{2/3}/2$ & cyclic `p=5..37`/`p=41` gap (`lab/neon_spectral_sos/`), Proposition 5.16 ([OppositeRegime.lean](lean/OppositeRegime.lean)), prime-base saturation **$s_5(43^t)\le 20^t < N^{4/5}$** and super-$\sqrt{N}$ separation $s_k(N)/\sqrt{N}\to\infty$ ([PrimeBaseSaturation.lean](lean/PrimeBaseSaturation.lean), [SaturationEnergyGap.lean](lean/SaturationEnergyGap.lean), [SaturationAsymptotics.lean](neon4-dossier/lean/Neon4Erdos142/SaturationAsymptotics.lean)), default-CI exact tables **`r_3(0..49)`**, `r_4(0..30)`, `r_5(0..28)`, `r_6(0..29)` (**140 exact values**: [MaxCardBitFast48.lean](lean/MaxCardBitFast48.lean), [GrokMaxCardBitFast49.lean](lean/GrokMaxCardBitFast49.lean), [MaxCardHigherK.lean](lean/MaxCardHigherK.lean)), Order-2 Lasserre soundness plus live `decide`-checked $L_2(8)$ and $L_2(10)$ separation certificates ([Lasserre2Cert.lean](lean/Lasserre2Cert.lean)), two independent Lean LRAT SAT verifiers ([LratSoundness.lean](lean/LratSoundness.lean), [LeanLRAT.lean](lean/LeanLRAT.lean)), **complete 11/11 exact order-64 abelian optima** ([Order64AbelianComplete.lean](lean/Order64AbelianComplete.lean), [Order64LRAT.lean](lean/Order64LRAT.lean), [Order64AbelianExt.lean](lean/Order64AbelianExt.lean), [Exponent4GroupBound.lean](lean/Exponent4GroupBound.lean)), the infinite $(\mathbb{Z}/4\mathbb{Z})^n$ dichotomy ([Z4RankObstruction.lean](lean/Z4RankObstruction.lean)), and infinite non-abelian $D_{2n}/Q_{4n}/E_d^\pm$ + order-16/32 atlases ([NonAbelianInfiniteAP4.lean](lean/NonAbelianInfiniteAP4.lean), [Extraspecial3APEscape.lean](lean/Extraspecial3APEscape.lean), [NonAbelianOrder16Atlas.lean](lean/NonAbelianOrder16Atlas.lean), [NonAbelianOrder32Splitting.lean](lean/NonAbelianOrder32Splitting.lean)). Mathlib Lean 4.33.1 closes Proposition 5.15 ([BehrendRounding.lean](grok-dossier/lean-ci/proofs/BehrendRounding.lean), [GrokProp515.lean](grok-dossier/lean-ci/proofs/GrokProp515.lean)), Theorem 5.17 and Erratum E21 ([GrokThm517.lean](grok-dossier/lean-ci/proofs/GrokThm517.lean), [GrokSaturation.lean](grok-dossier/lean-ci/proofs/GrokSaturation.lean)), Erratum E10 constant ordering and decimal separation ([GrokConstants.lean](grok-dossier/lean-ci/proofs/GrokConstants.lean)), and all-period Proposition 5.7 transfer ([GrokProp57.lean](grok-dossier/lean-ci/proofs/GrokProp57.lean)). In `lab/sat/`, dual independent stdlib DRAT/RUP verifiers ([verify_rup.py](lab/sat/verify_rup.py), [drup.py](lab/sat/drup.py)), a pure-stdlib RUP-to-LRAT compiler/verifier ([lrat.py](lab/sat/lrat.py)), a trimmed LRAT bridge ([lrat_bridge.py](lab/sat/lrat_bridge.py)), and differential cross-verifier tests ([test_cross_verifier.py](lab/sat/test_cross_verifier.py)) join the 312 `cake_lpr`, 110 Verified-LRAT, and 345/345 Order-64 CaDiCaL pure-RUP LRAT suites.

The three-term bounded-difference density is now exact through cutoff **84**, with $\beta_3(52\text{--}64)=14/65$ ($65f_{3,D}(n)\le 14n+466$, [Cutoff52Plateau](lab/cutoff52-64/README.md)), **$\beta_3(65\text{--}68)=14/69$** ($69f_{3,D}(n)\le 14n+530$, [`Cutoff65Plateau.lean`](lean/Cutoff65Plateau.lean)), and **$\beta_3(69\text{--}84)=1/5$** ($5f_{3,D}(n)\le n+39$, [`Cutoff69Plateau.lean`](lean/Cutoff69Plateau.lean); tri-verified C++20/OpenMP/BMI2 ASM + Safe Rust + Zig `ReleaseSafe`; next open cutoff **$D=85$**). Four-term densities are exact through cutoff **34**, with **$\beta_4(27\text{--}34)=2/5$** and sharp all-length bound $5f_{4,D}(n)\le2n+32$ ([dual Rust+Go replay, native Lean reader, and 5-kernel Lean proof](lab/cutoff27-34/README.md); next open cutoff $D=35$, period-55 lower witness $21/55$ through $D=54$), extending the $11/27$ plateau at cutoffs 23–26 ($27f_{4,D}(n)\le11n+166$, [plateaus 23–26](lab/cutoff23-26/README.md)) and $\beta_4(22)=16/39$ ([cutoff 22](lab/cutoff22-future/README.md)). For three terms, the successive values from cutoff 19 are 8/27 (19–26), 2/7 (27), 8/29 (28), 10/37 (29–36), 10/39 (37–38), 3/13 (39–51), 14/65 (52–64), **14/69 (65–68)**, and **1/5 (69–84)**. [Cutoff-27 orbits](lab/astra_cyclic27/README.md) · [Cutoffs 28–38](lab/astra_prefix_density/README.md) · [Cutoffs 39–51](lab/astra_prefix_crosscheck/cutoff39.md) · [Cutoffs 52–64](lab/cutoff52-64/README.md) · [Cutoff 65–84 Lean](lean/Cutoff69Plateau.lean) · [Research and donor review](seats/astra-research-synthesis.md)

For five-term progressions with bounded step, the exact limiting density is **16/25 for every cutoff from 7 through 24**. Two integer programs certify the upper bound at 7, and a period-25 construction attains it through 24. At cutoffs 25–26 the density is now tightened from $[5/9, 5/8]$ to **[5/9, 3/5]** with sharp finite bound $5f_{5,D}(n)\le 3n+38$ and zero checkpoints (`cp=0`, exact Rust/Go match `179,812,211` visits, 5-kernel `lean/Cutoff5_25.lean`), attained by explicit sets on 19 and 94 sites respectively. [Plateau proof and prior art](lab/atlas_review_20261130/k5-cutoff7.md) · [Tightened $3/5$ bound at cutoffs 25–26](lab/cutoff5-25/README.md) · [Earlier $5/8$ drop](lab/atlas_review_20261130/k5-cutoff25.md)

## Visual overview and 5-second Lean axiom audit

Both figures below are generated reproducibly from the live registers by `python papers/suite/build.py` (Build Standard A05):

![Exact three-term bounded-difference density beta_3(D) through D = 84](papers/suite/figures/fig_beta3.png)

![Claim-to-evidence graph linking P1 theorems to Lean 4 modules and certificate verifiers](papers/suite/figures/fig_claim_evidence.png)

**5-second Lean 4.35.0 axiom verification (Playbook §8.4):**
```bash
cd lean
lake env lean -DwarningAsError=true VerifyFiniteAxioms.lean      # 76 imports, 411 #print axioms, 0 forbidden
lake env lean -DwarningAsError=true VerifyStaircaseAxioms.lean   # 11 imports, 39 #print axioms, 0 forbidden
lake env lean -DwarningAsError=true VerifyLinearL2Axioms.lean         # Q7 L_2^+(H_3(N)) >= N/16, 10 #print axioms, 0 forbidden
lake env lean -DwarningAsError=true VerifyHigherLasserreAxioms.lean   # v0.21.0 universal L_r^+, prime-k sat, cutoffs: 34 #print axioms, 0 forbidden
lake env lean -DwarningAsError=true VerifyV022UnifiedAxioms.lean      # v0.22.0 tilted tower, localizing hypergraphs, ZeHua Lu, k=8/Q9: 69 #print axioms, 0 forbidden
python -B ../scripts/lean_sorry_fence_audit.py                        # 0 proved-tier sorries, 0 custom axioms, 0 native_decide
```
Every audited theorem depends strictly on a subset of `[propext, Classical.choice, Quot.sound]` (`95` constructive `[propext, Quot.sound]`, `19` `[propext]`, `8` axiom-free, `0` `sorryAx`, `0` custom axioms, `0` `_native` axioms).

<details>
<summary>Verbatim Lean 4.35.0 <code>#print axioms</code> output for 20 Edition 7.0–8.0 headline theorems (captured live from <code>VerifyFiniteAxioms.lean</code> and <code>VerifyStaircaseAxioms.lean</code>; zero <code>sorryAx</code>, zero custom axioms)</summary>

```text
'SA2ExactLimit.sa2Full_exact_limit_6_over_13' depends on axioms: [propext, Classical.choice, Quot.sound]
'SA2ExactSixThirteenths.sa2Full_exact_limit_six_thirteenths' depends on axioms: [propext, Classical.choice, Quot.sound]
'RookFolnerSA.sa2_H4_exact_limit_21_over_34' depends on axioms: [propext, Classical.choice, Quot.sound]
'RookFolnerSA.sa2_H5_exact_limit_52_over_73' depends on axioms: [propext, Classical.choice, Quot.sound]
'RookFolnerSA.sa3_H3_strict_separation_from_sa2' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lasserre3CyclicSOS.strict_L3_lt_L2_separation_Z13' depends on axioms: [propext, Classical.choice, Quot.sound]
'PrimeBaseSaturation.k5_base43_sub_four_fifths' depends on axioms: [propext, Quot.sound]
'Order64AbelianComplete.all_eleven_order64_abelian_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'Order64CommutatorStaircase.order64_commutator_rigidity_staircase' depends on axioms: [propext, Classical.choice, Quot.sound]
'Order64CommutatorStaircase.identical_spectrum_pure_commutator_drop' depends on axioms: [propext, Classical.choice, Quot.sound]
'NonAbelianOrder32.nonabelian_Q32_beats_all7_abelian32_on_3ap' depends on axioms: [propext, Classical.choice, Quot.sound]
'AvoiderEnforcer.enforcer_step2_monotonicity' depends on axioms: [propext, Classical.choice, Quot.sound]
'AvoiderEnforcer.enforcer_shift1_af_to_ef' depends on axioms: [propext, Quot.sound]
'AvoiderEnforcer.ae_k3_avoiderFirst_complete' depends on axioms: [propext, Classical.choice, Quot.sound]
'AvoiderEnforcer.ae_k4_quadruple_parity_oscillation' depends on axioms: [propext, Classical.choice, Quot.sound]
'AvoiderEnforcer.ae_k4_complete_of_N16' depends on axioms: [propext, Classical.choice, Quot.sound]
'SaturationK4.saturation_lower_sqrt_all_k_ge_4' depends on axioms: [propext, Classical.choice, Quot.sound]
'SaturationK4.exact_s4_1_to_22' depends on axioms: [propext, Classical.choice, Quot.sound]
'SaturationK4.upper_s4_23_to_46' depends on axioms: [propext, Quot.sound]
'SaturationK4.palindromic_maximal_s4_33' depends on axioms: [propext, Quot.sound]
```

</details>


## Usage

The two first relaxations agree on exactly the first 14 positive interval lengths. From 15 sites onward the semidefinite constraint strictly lowers the linear optimum. The public corpus audit gives exact certificates and records the scope of the accompanying file and proof checks. [Finite separation](lab/astra_psd_onset/README.md) · [Audit findings](seats/astra-closure.md) · [White paper](white-paper/ERDOS_142_ATLAS.pdf)

Every command below works from a clean clone and is report-only: none of them gates a
commit, a push or a release.

| Command | What it does |
|---|---|
| `just tables` | regenerate the four canonical registers from `scripts/gen_tables.py` |
| `just lab` | run the lab; regenerate `lab/out/` |
| `just test` | run the regression suite |
| `just verify` | verify the pre-existing finite-range certificates |
| `just halves` | verify the half-extension experiment |
| `just crosscheck` | independent cross-check of the D-flow with a different solver |
| `just evals` | regression evals (citation integrity) |
| `just standard` | regenerate the standard document set |
| `just pack` | rebuild, finalize and verify the white-paper edition |
| `just verify-pack` | compare the committed edition, including its ZIP, with this checkout |
| `just manifest` | refresh the SHA-256 manifests |
| `just audit` | score this repo against the Build Standard for LLMs v1.2.0 |
| `just reproduce` | the whole chain, end to end |

Use Python 3.12 for the lab and register generation. Install the publication dependencies
with `python -m pip install -r requirements.txt`. The Build Standard audit uses PowerShell.
See `.env.example` for optional settings.

**Reading order:** `AGENTS.md` (canonical agent entry point) → `ATLAS.md` (the long
read) → `CLAIMS.md` (the falsifiable ledger) → `LIMITATIONS.md` (what is not claimed).

## The one-paragraph correction

The audit also determined the exact optimum of the full first Sherali–Adams relaxation for triples. It is `4N/7` for every `N≥11`, with exact rational certificates for the small blocks. Szemerédi’s theorem gives a limiting density of zero for the underlying integer problem. [Relaxation theorem](seats/astra-full-sa.md) · [Certificates](lab/astra_sa_blocks/check.py)

When the same first lift also requires a positive semidefinite moment matrix, its limiting optimum density is exactly one half. A sum over overlapping windows gives the upper bound, and Dash furnished the half-density construction in 2001. [Window proof and boundary cases](seats/astra-psd-windows.md)

The prior dossier said the three-term frontier was `1/9`. It is not. Raghavan's Mar 2026 (v1; v3 May 2026) theorem gives `r_3(N) ≤ N exp(−c (log N / log log N)^{1/6})`, so the unconditional window for the defect exponent is `[1/6, 1/2]`, not `[1/9, 1/2]`. The phrase "the shape is pinned down" is also too strong: the bounds allow the exponent limit not to exist. This atlas corrects both, and adds the third scale — the forbidden-difference cutoff `D` — that the prior dossier did not have. Erdős asks for a formula at each fixed `k`. The three parameters are research lenses. Exchanging `N` and `k` in the ordinary density already gives unequal iterated limits, 0 and 1. [Diagonal-limit proof](seats/astra-diagonal-limits.md) · [File audit](lab/astra_audit/README.md) · [Research errata](seats/astra-claim-review.md) · [Audit white paper](seats/astra-audit-white-paper/white-paper.pdf)

---

## Quickstart

From a full-history clone, the following PowerShell commands use the Windows Python launcher and Python 3.12. The publication checks require the packages in the hash lock. On Linux or macOS, substitute your Python 3.12 executable for `py -3.12`.

```powershell
py -3.12 -m pip install --require-hashes -r requirements.lock
py -3.12 -B -m unittest discover -s lab/tests -v
py -3.12 -B scripts/verify_academic_pack.py . --require-zip
py -3.12 -B papers/suite/tools/verify_appendices.py --pdf
```

With the pinned Lean 4.35.0 toolchain installed, run `py -3.12 -B scripts/verify_frontier_lean.py` to compile the selected theorems, inspect their axioms and reject a deliberately false return-probability claim. The historical benchmark challenge statements at $(k,D)=(3,52),(4,22),(5,25)$ remain archived in [`CutoffDensity.lean`](lab/atlas_review_20261130/CutoffDensity.lean); $(3,52\text{--}84)$ and $(4,22\text{--}34)$ are now closed via kernel-checked theorems and multi-language certificates, leaving $(3,85)$, $(4,35)$, $(5,25\text{--}26)\in[5/9,3/5]$, and $(6,11)\in[13/20,15/23]$ as the live open cutoff frontier. The finite period-28/52 witnesses and the small opposite-regime table are kernel-checked separately in `lean/FiniteFrontier.lean` (`lake build`; `#print axioms` receipt in `lean/VerifyFiniteAxioms.lean`).

The `just tables`, `just lab` and `just verify` recipes regenerate the registers, run the computational lab and replay the finite-range certificates. [Reproduction recipes](justfile)

---

## Map

| Path | What it is |
|---|---|
| `ATLAS.md` | The master synthesis: the defect exponent, three flows, the D-flow, the local-maximum game, the entropy bridge, the countermodel, the formal audit, programs, signposts. |
| `FINDINGS.tsv` | Live findings in ten classes, with evidence, next action, status and proof label. |
| `BOUND_ZOO.csv` | Live bound register with each result’s object, quantifiers, date, proof label and source. |
| `ZONES.csv` | 20 zones × 4 lenses = 80 views, with yield and key findings. |
| `PORTALS.csv` | 88 adjacent domains, distance, type, risk, first experiment. |
| `CROSS_MODEL.md` | the cross-model register: sibling dossiers dedupe-statused; the state-space identity. |
| `white-paper/` | the multi-format pack: `.md .html .pdf .txt .csv .json .xml .xsd .yaml .xlsx` + `INDEX.md` + `MANIFEST.sha256`. |
| [Source inventory](scripts/audit_inventory.py) | Run `python -B scripts/audit_inventory.py --ref HEAD --out-dir .tmp/source-audit` to hash every tracked blob at that revision and parse supported source formats. The root `AUDIT_INVENTORY.csv` is a dated snapshot. [Diagnostics and their dispositions](docs/research/FIELD_AUDIT.md) |
| `AUDIT_REVIEW.md` | the audit: folder statistics, duplicate groups, largest files, findings. |
| `AUDIT_DOC_MAP.md` | every Markdown/text document with its title line. |
| `google-ai-search/` | the Google AI dump mine: `INDEX.md` (59 blocks), `FIDELITY.md` (26 claims audited), `IDEAS.md` (leads, 25 variants, monster hybrid), `DIGEST.md`, `URLS.tsv`, `MARKERS.tsv`. |
| `HYPOTHESES.md` | T1–T5, O-C1, D1/D2, the entropy and saturation conjectures, the no-limit hypothesis. |
| `PROGRAMS.md` | 15 research programs with first experiments, success/failure, cost, VOI. |
| `FORMALIZATION.md` | The Lean audit: the vacuity proof, the `3 ≤ k` bug, the `answer` hole, the #3 status conflict. |
| `MYTHS.md` | 20 misreadings, including the stale 1/9 frontier and "AI solved #142". |
| `SOURCES.md` | The source spine: 30+ sources, dates, tiers, links. |
| `DEDUPE.md` | Corecursive deduplication: schema, ten passes, fixed point, the 54/202 lattice case study. |
| `SELF_MODEL.md` | The three fixed points, the strange loop, the self-audit, the coverage matrix. |
| `lab/` | Python: exact-value analysis, defect, bounded-difference table, dedupe, tests, outputs. |
| `seats/` | Contributor charters, reports and evidence for Astra, Fable/Opus, Neon, GLM, Grok and MCode. |
| `docs/` | Architecture, methods, glossary, notation. |
| `ERDOS_142.md`, `FRONTIER.md`, `SCALE_COMPARISON.md`, `RESEARCH_ROUTES.md` | Prior work, kept as evidence. |
| `erdos142-codex-computation/` | Verified finite-range certificates and the 54/202 lattice. |
| `opus-dossier/` | Opus lab, Lean vacuity proof, source captures. |
| `REPORT FROM ABLITERATED GLM 5.3.txt` | The prior GLM atlas sweep. |

---

## Five historical hypotheses and their current status

| ID | Shape | Exponent | Evidence | Signpost |
|---|---|---|---|---|
| T1 | `N exp(−(c_k+o(1))(log N)^{p_k})` | `p_3=1/2` | Behrend/EHPS; Kalai 2024 "common belief 1/2"; O-C1 | matching 1/2 exponent upper bound remains open |
| T2 | `N/(log N)^{θ_k+o(1)}` | finite `θ_3` | historical poll hypothesis | refuted for `k=3` by Raghavan’s Theorem 1.4 |
| T3 | intermediate | `1/6 ≤ α < 1/2` at `k=3` | current defect window | a matching upper and lower exponent would identify `α` |
| T4 | no limit | — | jleng01's question; interval of limit points in the ternary-digit counting model | non-convergence proof; subsequence formula |
| T5 | ill-posed | — | formula class unspecified; `answer` hole | formal definition of formula class |

---

## Key numbers (2026-12-03, v0.20.0)

- `r_3(211) = 43` ([43-site lower witness, independent enumeration and Lean proof](lab/witness211/README.md)); `r_3(212) ∈ {43,44}` (Dec 2 128-subproblem C&C archive in `grok-dossier/lab/r3_212/cnc-20261202/`); `r_4(142)=58`; `r_5(115)=67`; `r_6(147)=95`. Default-CI Lean exact tables reach **`r_3(0..49)`**, `r_4(0..30)`, `r_5(0..28)`, `r_6(0..29)` (`140` exact values).
- Longest k=3 plateau: `N=174..193`, value 40, 20 terms.
- `β_3(D)` (**exact through `D = 84`**): `2/3, 2/3, 1/2, 4/9 (4..8), 2/5, 4/11, 1/3, 56/177, 6/19 (13..18), 8/27 (19..26), 2/7 (27), 8/29 (28), 10/37 (29..36), 10/39 (37..38), 3/13 (39..51), 14/65 (52..64), 14/69 (65..68), 1/5 (69..84)` (sharp intercepts `466, 530, 39`; `D = 85` is the next unresolved cutoff).
- `β_4(D)`: exact through `D = 34`, including `16/39` at 22, `11/27` for `23..26`, and **`2/5` for `27..34`** (`D = 35` next open). `β_5(25..26) ∈ [5/9, 3/5]` (`cp = 0`). `β_6(D)`: exact through `D = 10` (`11/15, 5/7, 28/41, 277/412, 75/112, 17/26`), `β_6(11) ∈ [13/20, 15/23]`, plus constructive all-period cyclic ceiling `sup_{P ≥ 8} cap_6(ℤ_P)/P ≤ 2/3` (`RothEscapeCascade.lean`).
- **Four-Pillar frontier (groups, relaxations, saturation, games & counting):** **Q6 CLOSED EXACT: `lim UFull(N)/N = 6/13`** (`SA2ExactLimit.lean` + independent `SA2ExactSixThirteenths.lean`), exact all-`k` `lim SA_1(H_k)/N = (k-1)^2/(k^2-k+1)`, universal Rook-Placement SA law (`lim SA_2(H_4)/N = 21/34`, `lim SA_2(H_5)/N = 52/73`, `SA_3(H_3) ≤ 8/19 < 6/13`), dual unconditional Lean `T5.13`; **first strict `L_3^+(ℤ_13) < L_2^+(ℤ_13)`** (`Lasserre3CyclicSOS.lean`, Safe Rust `p=23,29`) + **`L_2(H_3(N)) ≥ N^{2/3}/2`** (`∀ N ≥ 1000`), exact cyclic `p=5..37`, and `p=41` gap `L_2(ℤ_41) ≥ 10.293788 > 9` (`lab/neon_spectral_sos/`); **all 11/11 order-64 abelian optima + 5-group Order-64 Commutator Rigidity Staircase (`36,36,36,34,32` + `Q_8 × Q_8 = 28`, `112,319`-step Binary-Totalizer Lean LRAT)** (`Order64AbelianComplete.lean`, `Order64CommutatorStaircase.lean` + 345/345 LRAT), `α_4(H_5) = 42`, sharp `(ℤ/4ℤ)^n` dichotomy, infinite `D_{2n}/Q_{4n}/E_d^±` & order-16/32 non-abelian atlases (`Q_32=8 < 9 ≤ α_3(A)`); **exact `s_4(1..46)` census (`30/30` LRAT, LeanLRAT `s_4(1..22)`, `SaturationK4Exact.lean`)**, **`s_5(43^t) ≤ 20^t < N^{4/5}`** & `s_k(N)/√N → ∞` (`∀ k ≥ 4`); general `k`-AP Erdős–Selfridge, Maker–Breaker `k = 3 (5/10)`, `k = 4 (13/17)`, `k = 5` exact `M_MF(5) = 28` & `31 ≤ M_BF(5) ≤ 36`, universal Avoider–Enforcer Step-2 parity monotonicity + quadruple `k = 4` oscillation (`AvoiderEnforcerOscillation.lean`); log-concavity `N = 87..100` (`OI24` closed) + `N = 104` failure (`ρ = 0.937430`).
- **State-space identity**: `|states(β₃(D))| = I₃(2D)` for D=1..16, two independent implementations — the D-flow's cost is the entropy growth.
- The 56/177 certificate: 96,847 states, 140,840 edges, unique 177-cycle; reoptimizing at cutoff 13 gives 6/19; the drop is `2/3363`.
- The 4/9 lattice: 54 of 256 subsets force 4/9; 13 inclusion-minimal sufficient families; 19 inclusion-maximal insufficient.
- Half-extension game: 9 of 50 cases rule out every optimal left half; the ternary Cantor set is a local trap.
- Defect window: `1/6 ≤ liminf log G_3/loglog N ≤ limsup ≤ 1/2`.
- Formal vacuity: `answer := r` makes `erdos_142` an `IsEquivalent.refl`; the `3 ≤ k` hypothesis is missing.

---

## Method and honesty

- Every claim has a label: `verified`, `proof-checked`, `paper-only`, `computer-assisted`, `conjecture`, `speculation`, `reported`, `derived`, `unverified`.
- Every finding is exactly one of: bug, error, issue, problem, concern, dilemma, conflict, gap, hole, blindspot.
- Nothing is deleted. Refuted claims stay with `status: refuted`; gaps stay open; blindspots stay as empty cells.
- Never fabricate. The lab recomputes the exact values, the D-flow, the dedupe case, and the tests.
- The atlas is not the answer. It is the map of the answer's absence.

## Documentation, errata and open issues

- [docs/index.md](docs/index.md) — documentation index
- [docs/NOTATION.md](docs/NOTATION.md) — notation, glyphs, LaTeX and claim-language spine
- [docs/verification.md](docs/verification.md) — every verification rung with its command and status
- [docs/DATA_DICTIONARY.md](docs/DATA_DICTIONARY.md) — tables, columns and generators
- [docs/ERRATA.md](docs/ERRATA.md) — versioned errata and every `Corrects:` row
- [grok-dossier/OPEN_ISSUES_REGISTER.md](grok-dossier/OPEN_ISSUES_REGISTER.md) — every open bug, error, conflict, gap and Alex-only action, with owner and next step
- Cite with [CITATION.cff](CITATION.cff). No DOI has been minted yet.

---

## License and provenance

- License: Apache-2.0 for the whole repository (code, text, docs, papers, tables, certificates); see [`LICENSE`](LICENSE) and [`NOTICE`](NOTICE). Relicensed from MIT (code) / CC-BY-4.0 (text) by the owner at v0.4.0; earlier tags keep their original terms.
- OEIS data (b-files and quoted values): CC BY-SA 4.0 under the OEIS End-User License Agreement; attribute the OEIS and keep the share-alike terms (E28, OI31). Not relicensed.
- Other third-party material (vendored Build Standard, README snapshots, third-party manuscripts) keeps its own terms; see `NOTICE`.
- Prior work by Codex, Opus, GLM, and the named model teams is kept in place with its provenance. The canonical atlas cites it; it does not overwrite it.
- AI disclosure: model names, versions, dates, and roles are recorded in `AGENTS.md`, `seats/`, and `SOURCES.md`.
