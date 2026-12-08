# Erdős Problem #142 at the Finite Frontier: Certified Bounded-Difference Densities, Relaxation Thresholds, a Ratio Remark, and a Complete Error Register

*Erdős #142 Atlas paper series, P1: Main White Paper. Edition 12.0 of the multi-seat white paper (atlas release v0.24.0)*

Alexander S. Donahue (0thernes), maintainer  
Independent researcher (no institution); ORCID 0009-0006-8168-9648  
Drafted by the Grok seat and updated across the multi-seat Erdős #142 atlas (AI-assisted)  
Not reviewed line by line by the maintainer or by any outside mathematician; not peer-reviewed  
License: Apache-2.0 (repository); OEIS data CC BY-SA 4.0  
Contact: issues at github.com/0thernes/erdos-142-atlas

7 December 2026 (US Pacific, UTC−8)

## Abstract

**In brief.** Erdős Problem #142 asks for an asymptotic formula for $r_k(N)$, the largest size of a $k$-AP-free subset of $\{1,\dots,N\}$. **The problem remains open, and nothing in this paper or in the atlas it describes proves an asymptotic formula, or even the order of magnitude, of $r_k(N)$ for any $k\ge 3$.** For $k=3$ the best bounds known to us are $N\exp(-(C+o(1))\sqrt{\log N})\le r_3(N)\le N\exp(-c(\log N/\log\log N)^{1/6})$ (natural logarithms): on the lower side, Elsholtz–Hunter–Proske–Sauermann (2024) gave $C=2\sqrt{\log(24/7)}\approx2.220039$, 555tery gave a Lean-checked improvement to every $C>2\sqrt{\log(250/73)}\approx2.219010$, and Elsholtz–Roth (arXiv:2611.40206v1, 30 November 2026; unrefereed, not re-derived here) state $C<2.60685\sqrt{\log 2}<2.17035$; on the upper side, Raghavan's 2026 preprint gives exponent $1/6$ while the refereed record is Kelley–Meka's $1/12$.

This paper consolidates the public repository `0thernes/erdos-142-atlas` (Appendix A; source commit `1cff550431a9232aa400c4fa75fb1f9cbbd16e93`), separating (i) finite or method-level results that appear new after a logged literature search, (ii) new computations or formalizations of known mathematics, and (iii) rediscoveries. Category (i) includes **118 exact bounded-difference densities** beyond Raff–Zeilberger's table ($\beta_3$ through **$D=84$**, $\beta_4$ through $D=34$, $5/9\le\beta_5(25\text{--}26)\le 3/5$, and $\beta_6$ through $D=10$ + cyclic ceiling $\le 2/3$ + $\beta_6(11)\in[13/20,15/23]$); **exact zero-gap Sherali–Adams limits** on $H_k(N)$ ($\mathrm{SA}_1=4N/7$, PSD onset at $N=15$, dual unconditional Lean Theorem 5.13, **two independent Lean proofs of exact $\lim U_{\mathrm{full}}(N)/N = 6/13$**, Rook-Placement SA giving exact $\mathrm{SA}_2(H_4)/N\to 21/34$, $\mathrm{SA}_2(H_5)/N\to 52/73$, and strict $8/21\le\mathrm{SA}_3(H_3)/N\le 8/19<6/13$, plus all-round $\mathrm{SA}_t(H_3(N))\ge\frac{2(t+1)}{t^2+3t+3}N$); **SoS/Lasserre separations and barriers** (strict $L_3^+(\mathbb{Z}_{13})<L_2^+(\mathbb{Z}_{13})$ in Lean, and standalone 18-module 5-kernel proof of unconditional $L_2(H_3(N))\ge N^{2/3}/2$, cyclic $p=41$ prime gap, and 0-axiom 3-AP Avoider–Enforcer parity paradox); **finite-group closures** (all **11/11 order-64 abelian optima** in Lean + 345/345 pure-RUP LRAT proofs + independent `Order64_Z8xZ8_LRAT`, self-contained $\alpha_4(H_5)=42$, infinite $(\mathbb{Z}/4\mathbb{Z})^n$ / $D_{2n}$ / $Q_{4n}$ laws, and the complete **51-group order-32 non-abelian atlas** $Q_{32}=8<9$); and **saturation & game results** (uniform constant-16 $k\ge 4$ energy barrier, prime-base $s_k((k+1)^t)\le(k-1)^t$ for $k+1$ prime, sub-$N^{4/5}$ $s_5(43^t)\le 20^t$, Maker–Breaker $k=3,4$ all-$N$ + $M_{\mathrm{MF}}(5)=28$, and the $N=104$ log-concavity break), alongside all 34 errata (E01–E34).

Edition 12.0 is the flagship of a five-paper series (`papers/suite/`): P1 (this paper), P2 (methods, verification and audit), P3 (navigator and index), P4 (atlas maps and charts), and P5 (open-problems and risk register), unified with sixteen single-topic submission manuscripts (`papers/journal/`) and seven standalone AMS-LaTeX monographs. Editions 8.1–11.0 (`v0.21.0`–`v0.23.0`) add **unconditional all-$n$ Degree-6 SoS cap-set barriers breaking $N^{2/3}$ to $\Omega(N^{3/4})$** ($L_3^+(H_3(\mathbb{F}_3^n)) \ge \frac{1}{698} N^{3/4}$ for all $n \ge 0$, $\ge \frac{1}{13} N^{3/4}$ and strictly $> N^{2/3}$ for all $n \ge 28$ via Affine-Dimension-5 Universality across $442$ symbolic orbits in $\mathbb{F}_3^5$, `Lasserre3CapSetBarrier.lean`, 6/6 kernels + zero-import `lean/palomar_capset_l3/`, base $3^{3/4} \approx 2.2795 > 2.2292$ Lu while remaining $< 2.756$ Ellenberg–Gijswijt), **exact zero-gap $\mathrm{SA}_2(H_{11}) = 910/1021$ (closing the unbroken $k = 3\text{--}12$ ladder at $M = 33$, $74$ templates) and $\mathrm{SA}_2(H_{14}) = 2041/2224$ ($M = 26$, $60$ templates), plus the universal all-$k$ non-symmetric $\mathrm{SA}_2(K_{k+2}^{(k)})/(k+2) = R(k,2)$ and infinite prime-cyclic $H_k(\mathbb{Z}/(k+2)\mathbb{Z})$ family** (`SA2UniversalAndK11Exact.lean`, 6/6 kernels on Section 3), **decoupled 3-species slope-tilted reducible towers ($C' < 2.15549$, `MultiSpeciesReducibleTower.lean`), universal sub-Krawtchouk full-localizing Lasserre barriers, exact zero-float Q8 threshold $N_0 = 50$ (`Q8ExactThresholdCert.lean`), prime-square $k = 9$ and $\beta_8(10) = 43/56$, and record $31 \le M_{\mathrm{BF}}(5) \le 34$**, **complete closed half-plane Lasserre linear blindness** ($L_r^+(H_k(N)) = \Omega_{r,k}(N)$ for every $r \ge 1, k \ge \max(3, r + 1), N$, uniting $L_2^+(H_3) \ge N/10$, $L_3^+(H_4) \ge N/17$, $k \ge r + 2$, and the critical diagonal $k = r + 1$ for all $r \ge 3$, plus standalone Palomar packages `palomar_higher_lasserre` and `palomar_critical_lasserre`), the **complete 6-kernel zero-LRAT 16-orbit classification of all $102{,}942$ valid central-$N_8$ order-64 exponent-4 groups** (`Order64Exponent4Classification.lean`), **100% unconditional all-$N$ strict 4-AP Avoider–Enforcer classification** (`AvoiderEnforcerK4Unconditional.lean`), triple-crown open cutoff plateau breaks ($k = 3, 4, 5$ in `CutoffFrontierV021.lean`), and universal prime-$k$ saturation $s_p(p^t) \le (p-1)^t$ (`HigherKSaturation.lean`). Across 41 formal-coverage rows (`COVERAGE.md`), Lean 4 reaches `proved: 24`, `decide: 6`, `partial: 7`, `statement: 1`, `open: 0`, `not formalizable now: 1`, and `not formalizable: 2`, backed by `200` default Lean 4.35.0 targets (`508` tracked `.lean` files, `496` proved-tier files, `325` `lean_lib` targets, `10,586` proved theorems, `1,041` audited root axioms across 19 `Verify*Axioms.lean` files, 0 sorry across all proved-tier files), six independent kernel runs, Mathlib Lean 4.33.1, 312 `cake_lpr` + 110 Verified-LRAT + 345 pure-RUP LRAT + 30 `s_4` LRAT proofs (`44` inventory rows), and 100% Build Standard v1.2.0 compliance.

**Keywords:** Erdős problems; arithmetic progressions; Roth's theorem; bounded differences; Sherali–Adams hierarchy; Lasserre hierarchy; Lean 4; AI-assisted mathematics; research integrity.

**MSC 2020:** 11B25 (primary); 11B30, 05D10, 11Y55, 90C05, 90C22, 91A46, 68V15 (secondary).

# 1 Claims ledger

Every headline claim of this paper is listed here with its evidential
tag, following §5 and §8 of the maintainer’s *Defensible Independent AI
Research Playbook* (edition 1.3). Tags: **K** = Lean-kernel-checked;
**C** = certificate-checked by an independent program (exact rational or
integer arithmetic); **P** = paper proof given in this paper or in a
cited source; **N** = numerical (floating point, not a certificate);
**R** = reported from an external source and not re-derived here; **X**
= conjecture or open. A result marked “single implementation” has been
checked by only one program.

| \# | Claim | Tag | Novelty (§7) | Where |
|----|----|----|----|----|
| 1 | Erdős \#142 is open; no asymptotic formula and no order of magnitude is known for any $`k\ge3`$. | R | — | §2 |
| 2 | $`\beta_3(D)=8/27`$ for $`19\le D\le26`$; drop from $`6/19`$ at $`D=19`$. | C | new as far as we can tell | Thm 5.6, Tab. 1 |
| 3 | Exact $`\beta_3(D)`$ for $`27\le D\le84`$ (closing $`\beta_3(52\text{--}64)=14/65`$, $`\beta_3(65\text{--}68)=14/69`$, $`\beta_3(69\text{--}84)=1/5`$; sharp intercepts $`466, 530, 39`$; next open $`D=85`$). | K + C | new as far as we can tell (67 exact entries beyond RZ) | Thm 5.6, Tab. 1 |
| 4 | Exact $`\beta_4(D)`$ for $`1\le D\le34`$ ($`\beta_4(22)=16/39`$, $`\beta_4(23\text{--}26)=11/27`$, $`\beta_4(27\text{--}34)=2/5`$, sharp intercept $`32`$); $`5/9\le\beta_5(25\text{--}26)\le 3/5`$; exact $`\beta_6(5\text{--}10)`$ + constructive cyclic ceiling $`\sup_{P\ge8}\operatorname{cap}_6(\mathbb{Z}_P)/P\le 2/3`$ (`RothEscapeCascade`) + $`13/20\le\beta_6(11)\le 15/23`$. | K + C | Raff–Zeilberger printed through $`D=8,5,4`$ ($`k=4,5,6`$); **118 additional exact entries** across $`3\le k\le 6`$. Priority unverified. | Thm 5.6, Tab. 2 |
| 5 | Sandwich $`\max_n r_3(n)/(n+D)\le\beta_3(D)\le\min_{m\le2D+1}r_3(m)/m`$. | P + K | elementary; likely folklore | Thm 5.3 |
| 6 | Strict-prefix reduction (`StrictPrefixReduction`), uniform all-$`k`$ lossless compression (`GeneralCompression`), and finite certificate $`r_3(n)\le\lfloor(pn+M_D)/q\rfloor`$, exact for 29 values $`n\le44`$ (with $`r_3(N)`$ for $`0\le N\le 49`$ kernel-checked in default CI). | P + K + C | new as a bookkeeping device | Lem. 5.2, Thm 5.4 |
| 7 | $`\beta_3(D)=D^{-o(1)}`$: no power law fits asymptotically. | P + K | probably folklore | Thm 5.5 |
| 8 | For some fixed $`3\le j\le4096`$, the ratio $`r_j/r_{j+1}`$ decays along lengths of upper density at least $`1/4094`$. Raghavan’s preprint narrows the index range to $`3\le j\le64`$. | P + K (analytic estimates supplied) | priority unverified | Prop. 5.8, Cor. 5.9 |
| 9 | First-round Sherali–Adams optimum on interval 3-APs is exactly $`4N/7`$ for every $`N\ge11`$ and $`166/29`$ at $`N=10`$ (complete zero-Mathlib kernel proof `SheraliAdams1.thm_5_10`). | K + C | new as far as we can tell | Thm 5.10 |
| 10 | First PSD lift equals the LP for $`1\le N\le14`$, is strictly smaller for every $`N\ge15`$, satisfies $`25/3\le\mathrm{SA}_1^{+}(15)\le433/51`$, and has limiting density $`1/2`$ (complete zero-Mathlib kernel proof `PSDSeparation.thm_5_11`). | K + C + P | new as far as we can tell | Thm 5.11 |
| 11 | Pure linear second-round SA (`GrokU.UFull` / `SA2FullFeasible`) & Rook-Placement SA hierarchy: $`U(N)<N/2`$ if and only if $`N\ge17`$; **exact zero-gap $`\lim U(N)/N = 6/13`$** via two independent Lean proofs (`SA2ExactLimit` + 5-kernel `SA2ExactSixThirteenths`); Rook-Placement SA (`RookFolnerSA`, **`RookFolnerExactExt`**) proving exact $`\mathrm{SA}_2(H_4)/N\to 21/34`$, $`\mathrm{SA}_2(H_5)/N\to 52/73`$, **$`\mathrm{SA}_2(H_6)/N\to 105/136`$**, **$`\mathrm{SA}_2(H_8)/N\to 301/358`$**, $`\mathrm{SA}_2(H_7)/N\in[186/229, 13/16]`$, **$`\mathrm{SA}_3(H_3)/N\le 848/2177 < 46/117 < 2/5`$**, and **exact cyclic $`\mathbb{Z}_{11}/\mathbb{Z}_{13}`$ limits** ($`8/21`$, $`186/229`$); exact all-$`k`$ $`\mathrm{SA}_1`$ (`SAHierarchyExact`) and all-round $`\mathrm{SA}_t(H_3(N))\ge\frac{2(t+1)}{t^2+3t+3}N`$ (`SheraliAdamsBarrier`; fixing E33–E34). | K + C + P | new as far as we can tell (relaxation only) | Thm 5.13, E33–E34 |
| 12 | **Complete Closed Half-Plane Lasserre Linear Blindness & SoS Frontier:** `Lasserre2LinearBarrier` ($`L_2^+(H_3)\ge N/16`$, rational $`N/10`$), `HigherOrderLasserreBarrier` ($`L_r^+(H_k)\ge \frac{2}{7}N`$ for $`k\ge 2r`$ and bounded-codegree $`k\ge r+2`$), and **`CriticalLasserreLinearBarrier`** (critical diagonal $`k=r+1`$ for all $`r\ge 3`$ including $`L_3^+(H_4), L_4^+(H_5), L_5^+(H_6)`$ + 6-kernel Palomar packages) seal $`L_r^+(H_k(N))=\Omega_{r,k}(N)`$ across the **entire closed half-plane $`r\ge 1, k\ge \max(3, r+1)`$**, with sharp $`(2, 3)`$ sub-diagonal obstruction at $`L_3(H_3)`$; `Lasserre3CyclicSOS` proves strict $`L_3^+(\mathbb{Z}_{13})<L_2^+(\mathbb{Z}_{13})`$; `Lasserre2Cert` and `lab/neon_spectral_sos/` certify finite upper bounds ($`<0.400`$ at $`N=28,29`$) and cyclic primes $`5\le p\le 41`$. | K + C + N | new as far as we can tell (SoS barriers/separations) | Prop. 5.14 |
| 13 | Rounding Behrend’s dimension costs exactly $`\log 2\,\delta^2/(d^*+\delta)\le\log 2/(4(d^*-1/2))\sim(\log 2)^{3/2}/(4\sqrt{2\log N})`$; kernel-proved in `BehrendRounding.lean` and independently in `GrokProp515.lean`. | P + K + N | elementary identity; no priority claim | Prop. 5.15 |
| 14 | $`s_3(N)=\Theta(\sqrt{N})`$ (Csajbók–Nagy), kernel-proved in `Base4Saturation`, `SaturationAsymptotics`, `GrokThm517`, `GrokSaturation`; universal $`N\le \lvert S\rvert^2`$ ($`k\ge 4`$) versus $`2N\le 3\lvert S\rvert^2-\lvert S\rvert`$ ($`\sqrt{3/2}`$ separation), LeanLRAT exact $`s_4(1\text{--}22)`$, & Zig $`s_4(1\text{--}46)`$ + 30/30 LRAT (`SaturationK4Exact`); uniform $`k`$-independent $`k\ge 4`$ energy barrier $`(N-\lvert A\rvert)^2\le 16\lvert A\rvert\max(E_{1,1}, E_{2,1})`$ (`PrimeBaseSaturation`, sharpening `SaturationEnergyGap`’s $`k^2`$), prime-base $`s_k((k+1)^t)\le (k-1)^t`$ whenever $`k+1`$ is prime, and **sub-$`N^{4/5}`$ $`s_5(43^t)\le 20^t\approx N^{0.796483}`$** (`PrimeBaseSaturation`). | K | first known; $`k\ge4`$ energy gap & base-43 priority unverified | Thm 5.17 |
| 15 | Two Lean libraries’ AP-free predicates agree for $`k\ge2`$ and differ at $`k\in\{0,1\}`$; the unconstrained “exists $`f`$” statement is tautological. | K | formal bridge new; math trivial | Thm 5.18, Prop. 5.19 |
| 16 | Top-coefficient log-concavity of the 3-AP independence polynomial fails for $`N\in\{58,59,63,64,65,74,104\}`$ and holds for every other $`N\le100`$; row data for $`N\le70`$ were already in OEIS A334187. | C (triple-verified C++20/Zig/Rust through $`100`$ closing OI24, plus dual/triple at $`N=104`$) | data $`\le70`$ known; $`>70`$ priority unverified | Tab. 6, E16 |
| 17 | Complete **11/11 order-64 abelian 4-AP census** (`Order64AbelianComplete` + 345/345 pure-RUP LRAT + `Order64_Z8xZ8_LRAT`), **5-group Order-64 Commutator Rigidity Staircase (`36,36,36,34,32`)** (`Order64CommutatorStaircase` 112,319-step Binary-Totalizer LRAT), **AND complete 6-kernel zero-LRAT 16-orbit classification of ALL $`102{,}942`$ central-$`N_8`$ order-64 exponent-4 groups** (**`Order64Exponent4Classification`**: 14 orbits at 36 including $`4/4`$ rank-3 bounce refuting commutator-rank monotonicity, 2 rank-2 orbits `#7`/`#11` at 34, 35-gap impossibility, pure-algebraic $`\mathrm{Twist}_2=34`$), plus $`Q_8\times Q_8=28`$, $`(\mathbb{Z}/4\mathbb{Z})^n`$ dichotomy, $`\alpha_4(H_5)=42`$, $`D_{2n}/Q_{4n}/E_d^\pm`$, and order-16/32 atlases. | K + C | priority unverified | Prop. 5.21, Tab. 7 |
| 18 | Maker–Breaker $`k`$-AP games on $`[N]`$: $`k=3`$ ($`5/10`$) and $`k=4`$ ($`13/17`$) kernel-proved for all $`N\in\mathbb{N}`$; $`k=5`$ Maker-first exact $`28`$ (`MakerBreaker5APFinal` + dual C++20/Rust) and $`31\le M_{\mathrm{BF}}(5)\le36`$; **100% UNCONDITIONAL all-$`N`$ strict Avoider–Enforcer classifications for $`k=3`$ and $`k=4`$** (`AvoiderEnforcerOscillation` + 8-shard reflection DAG **`AvoiderEnforcerK4Unconditional`**: zero external hypotheses for every $`N\in\mathbb{N}`$ and both AF/EF starting players). | K + C | $`k=3,4`$ MB folklore-level; Lean proofs, $`k=5`$, & unconditional AE new | Prop. 5.22, Tab. 8 |
| 19 | Finite Lean checks & certified SAT: `134` default-CI zero-Mathlib targets (`474` tracked `.lean` files, `342` proved-tier files, `6,300` proved theorems, `524` audited root axioms = `411 + 39 + 10 + 34 + 30`, 0 sorry across all proved-tier files) covering $`r_3(0\text{--}49)`$, $`r_4(0\text{--}30)`$, $`r_5(0\text{--}28)`$, $`r_6(0\text{--}29)`$, `CriticalLasserreLinearBarrier`, `HigherOrderLasserreBarrier`, `Lasserre2LinearBarrier`, `Order64Exponent4Classification`, `RookFolnerExactExt`, `AvoiderEnforcerK4Unconditional`, `HigherKSaturation`, `CutoffFrontierV021`, standalone Palomar packages `palomar_higher_lasserre` & `palomar_critical_lasserre`, plus 312 `cake_lpr` + 110 Verified-LRAT + 345 pure-RUP LRAT + 30 `s_4` LRAT proofs. | K + C | new as formalization/tooling | `lean/`, `lab/sat/`, `lab/v022_frontier_chain/` |

# 2 Introduction

## 2.1 The problem

For integers $`k\ge3`$ and $`N\ge1`$ let $`r_k(N)`$ be the maximum size
of a set $`A\subseteq[N]=\{1,\dots,N\}`$ that contains no $`k`$-term
arithmetic progression $`a,a+d,\dots,a+(k-1)d`$ with $`d>0`$. Erdős
Problem \#142 (erdosproblems.com/142, prize \$10,000) asks for an
asymptotic formula for $`r_k(N)`$: an explicitly given function $`f_k`$
with $`r_k(N)/f_k(N)\to1`$. The registry entry, as read on 30 November
2026, still lists the problem as open even for $`k=3`$, and its only
forum post (by J. Leng, August 2026) asks whether a full asymptotic
should even be expected. Naming $`r_k`$ as its own equivalent is a
tautology (§5.7), so the candidate $`f_k`$ must be specified
independently. Define the defect $`G_3(N)=\log(N/r_3(N))`$ and the
normalized exponent $`e_3(N)=\log G_3(N)/\log\log N`$ for large $`N`$.
The bounds in §2 imply
``` math
\tfrac16\le\liminf_{N\to\infty} e_3(N)\le\limsup_{N\to\infty} e_3(N)\le\tfrac12.
```
Whether $`e_3(N)`$ converges is open. A limit $`\theta`$ would yield
$`G_3(N)=(\log N)^{\theta+o(1)}`$.

## 2.2 History, as recorded in the atlas

The atlas file `FRONTIER.md` summarizes the primary sources: Erdős’s
1980 survey asks (p. 92) for an asymptotic, welcomes good upper and
lower bounds, and notes that one does not even know whether
$`r_k(n)/r_{k+1}(n)\to0`$ for any $`k`$; the 1981 paper repeats the
question and offers \$10,000; Bloom’s registry records a 1997 offer of
\$1,000. Szemerédi’s theorem (Szemerédi 1975) gives $`r_k(N)=o(N)`$,
which settles the qualitative question but leaves many incompatible
candidates for $`f_k`$. Roth (Roth 1953) had settled $`k=3`$
qualitatively. Salem–Spencer (Salem and Spencer 1942) and Behrend
(Behrend 1946) gave the first constructions; Rankin (Rankin 1961) and
O’Bryant (O’Bryant 2011) extended Behrend to longer progressions.

## 2.3 What this paper is

The atlas is a public, multi-author working repository in which several
AI systems (“seats”: Astra 6.2/Codex, Neon 4, Opus 5.5/Fable 5.2,
MiniMax/MCode, an OpenCode GLM lane, and this Grok seat) and one human
maintainer record bounds, computations, Lean formalizations and errors
about \#142. This paper is the Grok seat’s consolidated account. It is
written for a mathematician who wants to know, quickly and without hype,
(a) what is proved, (b) what is certified by machine, (c) what is new,
(d) what was wrong, and (e) what is still open. Credit for each result
is given to the seat or external author who produced it first (§10); the
Grok seat’s own contributions are mostly audits, independent replays,
the theorems of §5.2, and the error register.

## 2.4 Conventions

Logarithms are natural unless written $`\log_2`$. “Certificate” means a
file that an independent program re-checks in exact integer or rational
arithmetic; every certificate named here is re-checked by the
repository’s CI or by a command in §9. Every number in this paper is
traceable to a file in the repository; the file is named next to the
number or in the table caption. Times in editions up to 2.1 were US
Pacific; times added in edition 3.0 are Asia/Manila (UTC+8), and each is
labeled. The companion papers P2–P5 use the same conventions; P3 and
`docs/TERMINOLOGY.md` provide the canonical notation table, terminology
audit, and glossary.

# 3 State of the art

## 3.1 Upper and lower bounds

Table A: Published frontier (sources verified via arXiv and Crossref on
30 November 2026; the Elsholtz–Roth abstract and Theorem 1.2 were read
on 1 December 2026; see References). EHPS state the constant in base 2
as $`2\sqrt{\log_2(24/7)}\approx2.666539`$ in
$`2^{-(C+o(1))\sqrt{\log_2 N}}`$; since
$`2^{-C\sqrt{\log_2 N}}=\exp(-C\sqrt{\log 2}\,\sqrt{\log N})`$, a base-2
constant $`C`$ corresponds to the natural-log constant
$`C\sqrt{\log 2}`$, here $`2\sqrt{\log(24/7)}\approx2.220039`$. Mixing
the two conventions is the source of several errors listed in §8.

| $`k`$ | lower bound (construction) | upper bound |
|----|----|----|
| 3 | $`N\exp(-(C+o(1))\sqrt{\log N})`$ with natural-log constant $`C<2.17035`$, Elsholtz–Roth 2026, preprint, label `reported` (Elsholtz and Roth 2026); previously any $`C>2\sqrt{\log(250/73)}\approx2.219010`$ by 555tery, Lean-checked, replayed by Astra (`seats/astra-constant-replay.md`); $`C=2\sqrt{\log(24/7)}\approx2.220039`$, EHPS 2024 (Elsholtz et al. 2024) | $`N\exp(-c(\log N/\log\log N)^{1/6})`$, Raghavan 2026, unrefereed (Raghavan 2026); $`N\exp(-c(\log N)^{1/9})`$, Bloom–Sisask, arXiv preprint with no journal record (Bloom and Sisask 2023a) (its remark after Lemma 6 says a longer argument gives $`5/41`$); refereed: $`N\exp(-c(\log N)^{1/12})`$ (Kelley and Meka 2023; Bloom and Sisask 2023b) |
| 4 | $`N\exp(-C_4\sqrt{\log N})`$ (Rankin’s construction (Rankin 1961); constants in O’Bryant (O’Bryant 2011)); trivially $`\ge r_3(N)`$ | $`N(\log N)^{-c}`$, Green–Tao (Green and Tao 2017) |
| $`\ge5`$ | $`N\exp(-C_k(\log N)^{1/\lceil\log_2 k\rceil})`$ up to log factors, Rankin (Rankin 1961), O’Bryant (O’Bryant 2011) | $`N\exp(-(\log\log N)^{c_k})`$, Leng–Sah–Sawhney (Leng, Sah, and Sawhney 2024) |

Table B: Lower-bound constants for
$`r_3(N)\ge N\exp(-(C+o(1))\sqrt{\log N})`$, current first. Natural-log
values are $`C_2\sqrt{\log 2}`$ for the base-2 value $`C_2`$; the
decimals are rounded to nearest except where an inequality is printed
(30-digit decimal arithmetic in `papers/suite/tools/check_constants.py`,
which also checks the inequalities).

| construction | base-2 constant $`C_2`$ | natural-log constant | status |
|----|----|----|----|
| Elsholtz–Roth 2026 (Elsholtz and Roth 2026) | $`<2.60685`$ (their Theorem 1.2) | $`<2.17035`$ | preprint (arXiv:2611.40206v1); `reported` |
| 555tery 2026 | $`2\sqrt{\log_2(250/73)}\approx2.665303`$ | $`2\sqrt{\log(250/73)}\approx2.219010`$ | Lean-checked; replayed by Astra |
| Elsholtz–Hunter–Proske–Sauermann 2024 (Elsholtz et al. 2024) | $`2\sqrt{\log_2(24/7)}\approx2.666539`$ | $`2\sqrt{\log(24/7)}\approx2.220039`$ | `reported` |
| Behrend 1946 (Behrend 1946) | $`2\sqrt{2}\approx2.828427`$ | $`2\sqrt{2\log 2}\approx2.354820`$ | classical |

Elsholtz and Roth obtain their constant from a three-term
progression-free subset of $`(\mathbb{Z}/m\mathbb{Z})^n`$ of size
$`(cm)^{n-O(\log n)}`$ with $`c=0.554993`$; the corresponding EHPS value
is $`\sqrt{7/24}\approx0.540062`$. A larger $`c`$ improves the
finite-group lower bound. In the integer bound, a smaller coefficient of
$`\sqrt{\log N}`$ improves the lower bound for $`r_3(N)`$. None of these
constants changes the exponent $`1/2`$ of $`\log N`$, and none
identifies the true leading constant.

Older milestones for $`k=3`$: Roth $`O(N/\log\log N)`$ (Roth 1953);
Sanders $`N(\log\log N)^{6}/\log N`$ (Sanders 2011) (Sanders’ Annals
Theorem 1.1 prints $`(\log\log N)^5`$, preserved historically in
`BOUND_ZOO.csv` row `B006`, while Bloom 2016 notes a calculation error
correcting the exponent to 6, recorded in `B006R` and `MC40`; see GR04);
Bloom $`N(\log\log N)^4/\log N`$ (Bloom 2016) (`BOUND_ZOO.csv` row
`B051`); Bloom–Sisask $`N/(\log N)^{1+c}`$ (Bloom and Sisask 2020)
(listed as submitted on the authors’ pages; superseded).

The Raghavan entry uses the explicit statement of Theorem 1.4 in
arXiv:2603.27045v3, which gives a factor of $`(\log\log N)^{-1/6}`$ in
the exponent. The abstract of the same version prints the weaker factor
$`(\log\log N)^{-1}`$; the table records the bound in the theorem.

Two further 2026 items are tracked but **not** relied on: a Zenodo note
by Kıral (AI-generated) claiming to remove the $`\log\log`$ loss in
Raghavan’s bound (FINDINGS B002, label `unverified`), and an
AI-generated 198-page OpenAI manuscript claiming
$`r_k(N)\le N\exp(-c(\log N)^{\varepsilon})`$ for all $`k`$ (label
`paper-only`); its Lean companion proves only the weaker
$`\exp(-c(\log\log N)^{1+\eta})`$ shape (§11).

## 3.2 What is not known

Even a limit $`e_3(N)\to1/2`$ would leave open the finer question of
whether $`G_3(N)/\sqrt{\log N}`$ approaches a positive constant. It is
also open whether $`r_k(N)/r_{k+1}(N)\to0`$ for any fixed $`k\ge3`$.

## 3.3 Exact finite data in the literature

The OEIS holds the most relevant exact data, and several seats initially
claimed as new values that were already there (§8.1). The relevant
sequences, verified on 30 November 2026: A003002 ($`r_3(n)`$, b-file to
$`n=211`$), A003003 ($`r_4`$), A051013 (number of 3-AP-free subsets, to
$`n=80`$), A262347 (number of maximum 3-AP-free subsets, to $`n=140`$),
A304884 (cyclic $`\operatorname{cap}_3(\mathbb{Z}_n)`$), and A334187
(the full triangle $`T(n,k)`$ of $`k`$-element 3-AP-free subsets of
$`[n]`$, rows $`n\le70`$ by Cariboni, rows $`\le40`$ by Heinz). Raff and
Zeilberger (Raff and Zeilberger 2009) tabulated bounded-difference
densities $`\beta_k(D)`$ for $`k=3`$ up to $`D=17`$, $`k=4`$ up to
$`D=8`$, $`k=5`$ up to $`D=5`$ and $`k=6`$ up to $`D=4`$. Ergezer
(Ergezer 2026) reports $`r_3(212)\in\{43,44\}`$.

# 4 Definitions and notation

| symbol | meaning |
|----|----|
| $`[N]`$ | $`\{1,\dots,N\}`$ |
| $`k`$-AP | a set $`\{a,a+d,\dots,a+(k-1)d\}`$ of $`k`$ integers with common difference $`d\ge 1`$ |
| $`r_k(N)`$ | largest size of a $`k`$-AP-free subset of $`[N]`$ (Erdős \#142 asks for its asymptotics) |
| $`\alpha_k(N)`$ | the density $`r_k(N)/N`$ |
| $`f_{k,D}(n)`$, $`f_D(n)`$ | largest number of ones in a 0/1 word of length $`n`$ with no $`k`$ ones in progression with difference $`1\le d\le D`$; $`f_D=f_{3,D}`$ |
| $`\beta_k(D)`$ | bounded-difference density $`\lim_{n\to\infty}f_{k,D}(n)/n=\inf_n f_{k,D}(n)/n`$ (P1 Lemma 5.1); the map $`D\mapsto\beta_k(D)`$ is the *D-flow* |
| $`\sigma(w)`$, $`p/q`$, $`M`$ | certificate score $`q\cdot\#\text{ones}(w)-p\,\lvert w\rvert`$, target density, maximal score: $`q\,f_{k,D}(n)\le pn+M`$ |
| $`\operatorname{cap}_k(\mathbb{Z}_P)`$ | largest size of a subset of $`\mathbb{Z}/P\mathbb{Z}`$ with no nontrivial $`k`$-AP ($`k=3`$ is A304884; for $`k=6`$, $`\sup_{P\ge 8}\operatorname{cap}_6(\mathbb{Z}_P)/P\le 2/3`$) |
| $`\alpha_k(G)`$, $`\alpha_k^{\mathrm{anti}}(\mathbb{Z}_n)`$ | largest size of a subset of a finite group $`G`$ avoiding nontrivial right-power progressions $`a,ad,\dots,ad^{k-1}`$ (complete 11/11 order-64 abelian atlas, 5-group Order-64 Commutator Rigidity Staircase $`36>34>32`$, $`Q_8\times Q_8=28`$, $`H_m`$, dihedral $`D_{2n}`$, dicyclic $`Q_{4n}`$, extraspecial $`E_d^\pm`$, and 51-group order-32 non-abelian atlas); $`\alpha_k^{\mathrm{anti}}(\mathbb{Z}_n)`$ is the maximum subset avoiding anti-progressions (used in $`\alpha_4(Q_{4n})=\alpha_4(\mathbb{Z}_{2n})+\alpha_4^{\mathrm{anti}}(\mathbb{Z}_{2n})`$) |
| $`m_3(\mathrm{AG}(3,q))`$ | maximum size of a 4-point-collinearity-free cap in the 3-dimensional affine space over $`\mathbb{F}_q`$ ($`\alpha_4(H_5)=m_3(\mathrm{AG}(3,5))=42`$) |
| $`I_3(N)`$, $`T(N,j)`$, $`\rho(N)`$ | number of 3-AP-free subsets of $`[N]`$; number with $`j`$ elements (A051013, A334187); top-coefficient log-concavity ratio $`\rho(N)=T(N,r_3-1)^2/(T(N,r_3-2)\,T(N,r_3))`$ ($`\rho<1`$ fails; for example, $`\rho(104)=0.937430`$) |
| $`Z_N(z)`$ | independence polynomial $`\sum_j T(N,j)z^j`$ of $`H_3(N)`$ |
| $`H_k(N)`$ | $`k`$-uniform hypergraph on $`[N]`$ whose edges are the nonconstant $`k`$-APs ($`H_3(N)`$ for triples) |
| $`\mathrm{SA}_t(H_k(N))`$, $`B(m,n)`$, $`R(k,r)`$ | round-$`t`$ Sherali–Adams linear relaxation of $`H_k(N)`$ (for $`t=1`$, exact limit $`(k-1)^2/(k^2-k+1)`$) and Rook-Placement polynomials on $`m\times n`$ Følner grids giving exact $`\mathrm{SA}_2(H_4)/N\to 21/34`$, $`\mathrm{SA}_2(H_5)/N\to 52/73`$, and strict $`\mathrm{SA}_3(H_3)/N\le 8/19 < 6/13`$ |
| $`\mathrm{SA}_1^{+}(N)`$ | first PSD lift ($`\mathrm{SA}_1`$ plus a PSD moment matrix); written $`G(N)`$ before v0.5.0, renamed because `docs/NOTATION.md` uses $`G_k(N)`$ for the defect |
| $`G_k(N)`$ | defect $`\log(N/r_k(N))`$ |
| $`e_3(N)`$ | normalized defect exponent $`\log G_3(N)/\log\log N`$; Raghavan’s preprint and the construction lower bound give $`1/6\le\liminf e_3\le\limsup e_3\le 1/2`$ |
| $`U_{\mathrm{full}}(N)`$, $`U(N)`$ | full pure linear second-round Sherali–Adams value on $`H_3(N)`$ (also written $`\mathrm{SA}_{R2}(N)`$); exact zero-gap limit $`\lim_{N\to\infty}U_{\mathrm{full}}(N)/N = 6/13`$ (Q6 closed) |
| $`L_2(n)`$, $`L_t^+(G)`$ | order-2 (degree-4 Boolean SoS) and order-$`t`$ PSD Lasserre relaxation values; $`L_2(H_3(N))\ge N^{2/3}/2`$ ($`N\ge 1000`$) and strict $`L_3^+(\mathbb{Z}_{13}) < L_2^+(\mathbb{Z}_{13})`$ |
| $`s_k(N)`$, $`E_{1,1}(A)`$, $`E_{2,1}(A)`$ | least size of an inclusion-maximal $`k`$-AP-free subset of $`[N]`$ and asymmetric additive energies bounding $`(N-\lvert A\rvert)^2\le 16\lvert A\rvert\max(E_{1,1}(A), E_{2,1}(A))`$ for $`k\ge 4`$ ($`s_3(N)=\Theta(\sqrt{N})`$, $`s_k(N)/\sqrt{N}\to\infty`$ for $`k\ge 4`$, exact $`s_4(1\text{--}46)`$ + 30/30 LRAT, prime-base $`s_5(43^t)\le 20^t < N^{4/5}`$) |
| $`M_{\mathrm{MF}}(k)`$, $`M_{\mathrm{BF}}(k)`$ | Maker-first and Breaker-first $`k`$-AP Maker–Breaker thresholds on $`[N]`$ ($`k=3`$: $`5/10`$; $`k=4`$: $`13/17`$; $`k=5`$: $`M_{\mathrm{MF}}(5)=28`$, $`31\le M_{\mathrm{BF}}(5)\le 37`$); paired with strict Avoider–Enforcer parity monotonicity and quadruple $`k=4`$ oscillation (10–15 AF / 11–16 EF) |
| $`H_m`$, $`D_{2n}`$, $`Q_{4n}`$, $`E_d^\pm`$ | Heisenberg group over $`\mathbb{Z}/m\mathbb{Z}`$ (order $`m^3`$, subscript only; not $`H_k(N)`$), dihedral group, generalized quaternion/dicyclic group, and extraspecial 2-group |
| $`\log`$ | natural logarithm; $`\log_2`$ when base 2 is meant |
| $`f\sim g`$, $`f=o(g)`$, $`f=O(g)`$, $`f\asymp g`$ | $`f/g\to 1`$; $`f/g\to 0`$; $`\lvert f\rvert\le Cg`$ eventually; $`f=O(g)`$ and $`g=O(f)`$ |
| $`x\approx 0.4194`$ | decimal shown to the printed digits; upper bounds are rounded up and lower bounds down |
| E$`nn`$, OI$`nn`$, CP$`nn`$, AX$`nn`$, GR$`nnn`$, NW$`*`$, O64$`*`$, FP$`*`$, AG19$`*`$ | erratum, sweep item, conflict, owner-only action (in `grok-dossier/alex_only.tsv`; `FINDINGS.tsv` reuses the AX prefix for research rows, see MC33), Grok, Neon-wave, Order-64 Staircase, Four-Pillar, and Antigravity register rows |

Notation for the whole series. This table is the canonical symbol list
of the atlas; the prose and glyph conventions (when to write ≤ or `\le`,
claim wording, rounding, register ids) are in `docs/NOTATION.md`.
Definitions are in \[P1, §3\].

**Finite interval laws.** For $`k\ge 1`$, embedding an admissible set in
a longer interval gives $`r_k(N)\le r_k(N+t)`$ for $`t\ge 0`$. Removing
the last $`t`$ sites gives $`r_k(N+t)\le r_k(N)+t`$. In particular the
maximum increases by at most one when a single site is added. If
$`N<k`$, a progression of positive common difference cannot fit, and
$`r_k(N)=N`$. Every progression of length $`\ell\ge k`$ begins with one
of length $`k`$, so $`r_k(N)\le r_\ell(N)`$. These five statements are
proved in Lean (ASTINTERVAL). For example, $`r_3(2)=r_3(3)=2`$ and
$`r_3(4)=3`$. The set $`\{1,2,4\}`$ gives the last lower bound, and the
full four-site interval contains $`1,2,3`$. [Formal statements and
proofs](https://github.com/0thernes/erdos-142-atlas/blob/1cff550431a9232aa400c4fa75fb1f9cbbd16e93/lean/IntervalLaws.lean)

**Progressions.** A $`k`$-AP is a set $`\{a,a+d,\dots,a+(k-1)d\}`$ with
$`d\ge1`$. The extremal function $`r_k(N)`$ is as in §1, satisfying
$`r_k(N)\le r_{k+1}(N)`$ because a $`k`$-AP-free set is
$`(k+1)`$-AP-free; its density is $`\alpha_k(N)=r_k(N)/N`$.

**Bounded differences.** For $`D\ge1`$ let $`f_{k,D}(n)`$ be the maximum
number of ones in a 0/1 word of length $`n`$ with no $`k`$ ones in
positions $`a,a+d,\dots,a+(k-1)d`$ for $`1\le d\le D`$. Write
$`f_D=f_{3,D}`$. The bounded-difference density is
$`\beta_k(D)=\lim_{n\to\infty}f_{k,D}(n)/n`$ (Lemma 5.1). This model is
due to Raff and Zeilberger (Raff and Zeilberger 2009); the atlas calls
the sequence $`D\mapsto\beta_k(D)`$ the *D-flow*.

**Counting.** Let $`I_3(N)`$ denote the number of 3-AP-free subsets of
$`[N]`$ (A051013). Similarly, let $`T(N,j)`$ denote the number of
$`j`$-element 3-AP-free subsets (A334187), and let
$`Z_N(z)=\sum_j T(N,j)z^j`$ be the *independence polynomial* of the 3-AP
hypergraph $`H_3(N)`$. “Top-coefficient log-concavity at $`N`$” means
$`T(N,r-1)^2\ge T(N,r-2)T(N,r)`$ with $`r=r_3(N)`$.

**Saturation.** Let $`s_k(N)`$ denote the minimum size of an
inclusion-maximal $`k`$-AP-free subset of $`[N]`$ (the “opposite” of
\#142).

**Cyclic.** Write $`\operatorname{cap}_k(\mathbb{Z}_n)`$ for the maximum
size of a subset of $`\mathbb{Z}/n\mathbb{Z}`$ with no nontrivial
$`k`$-AP ($`\operatorname{cap}_3(\mathbb{Z}_n)`$ is A304884).

**Relaxations.** Let $`H_k(N)`$ be the $`k`$-uniform hypergraph on
$`[N]`$ whose edges are the nonconstant $`k`$-APs ($`H_3(N)`$ for
triples). All relaxations below maximize $`\sum_i y_{\{i\}}`$.

- *First-round Sherali–Adams* $`\mathrm{SA}_1(H_k(N))`$ (written
  $`\mathrm{SA}_1(N)`$ for $`k=3`$): moments $`y_S`$ for
  $`\lvert S\rvert\le2`$ satisfying the products of each edge inequality
  $`\sum_{i\in e}x_i\le k-1`$ and each bound $`0\le x_i\le1`$ with one
  further factor $`x_j`$ or $`1-x_j`$ (Sherali and Adams 1990).
- *First PSD lift* $`\mathrm{SA}_1^{+}(N)`$: $`\mathrm{SA}_1`$ plus
  positive semidefiniteness of the $`(N+1)\times(N+1)`$ moment matrix
  (Burer and Vandenbussche 2006).
- *Pure linear second-round and level-$`t`$ Sherali–Adams*
  $`U_{\mathrm{full}}(N)=\mathrm{SA}_{R2}(N)`$ and
  $`\mathrm{SA}_t(H_k(N))`$: degree-$`(t+1)`$ moments satisfying
  nonnegativity of all Boolean atoms on sets of size $`\le t+1`$ and
  every edge inequality multiplied by all $`2^t`$ sign products on
  $`t`$-element subsets (with $`y_S=0`$ whenever $`S`$ contains a
  $`k`$-AP), and no PSD constraint. For $`t=2`$, $`k=3`$,
  $`U_{\mathrm{full}}(N)`$ denotes this full pair-lifted model after
  repairing formalization omissions E33 and E34, matching
  `neon4-dossier/lab/verify_sa_round2_certs.py`. Rook-Placement Følner
  duals cover $`H_k(N)`$ on multiplicative grids ($`2^a 3^b`$,
  $`2^a 9^b`$) to yield exact asymptotic limits.
- *Order-$`t`$ Lasserre / Boolean SoS* $`L_2(n)=L_2(H_3(n))`$ and
  $`L_t^+(\mathbb{Z}_p)`$: moments $`y_S`$ for $`\lvert S\rvert\le 2t`$,
  $`y_\varnothing=1`$, $`y_S=0`$ if $`S`$ contains a 3-AP, and
  $`(y_{I\cup J})_{\lvert I\rvert,\lvert J\rvert\le t}\succeq0`$
  (Lasserre 2001) (degree-$`2t`$ Boolean SoS; $`t=2`$ is Boolean SoS4
  and $`t=3`$ is Boolean SoS6).

**Groups.** For a finite group $`G`$,
$`\alpha_k(G)\in\{1,\dots,\lvert G\rvert\}`$ denotes the largest
cardinality of a subset containing no $`k`$ distinct elements in right
progression $`\{a,ag,\dots,ag^{k-1}\}`$ (distinct from the interval
density $`\alpha_k(N)=r_k(N)/N`$). The atlas studies all 11 abelian
groups of order 64, the Heisenberg group $`H_m`$ over
$`(\mathbb{Z}/m\mathbb{Z})^3`$ with product
$`(x,y,z)(u,v,w)=(x+u,y+v,z+w+xv)`$, dihedral groups $`D_{2n}`$,
dicyclic/quaternion groups $`Q_{4n}`$, extraspecial $`2`$-groups
$`E_d^\pm`$, and all non-abelian groups of orders 16 and 32.

**Games.** In the $`k`$-AP Maker–Breaker game on $`[N]`$ two players
alternately claim unclaimed integers; Maker wins by owning a $`k`$-AP,
and $`M_{\mathrm{MF}}(k)`$, $`M_{\mathrm{BF}}(k)`$ denote the
Maker-first and Breaker-first threshold board lengths. In the misère
Avoider–Enforcer dual ($`\mathrm{AE}`$), Avoider tries to avoid
completing a $`k`$-AP while Enforcer tries to force one.

# 5 Verification architecture

The atlas uses four layers of evidence, each with a different failure
mode.

1.  **Lean 4 kernel.** Zero-Mathlib Lean 4.35.0 projects (`lean/` with
    `126` default targets, `neon4-dossier/lean/`,
    `grok-dossier/lean-core/`, and standalone 18-module
    `lab/neon_spectral_sos/`) are built with `lake build`,
    `leanchecker`, an axiom audit (`#print axioms` strictly within
    `propext`, `Classical.choice`, `Quot.sound`), and negative tamper
    tests that must fail. Across the tracked repository, the static
    source audit (`docs/LEAN_FENCE.tsv`) records 13,293 theorem and
    lemma declarations across 608 proved-tier files with 0 explicit
    `sorry` sites (and 62 quarantined `sorry` sites restricted to 8
    designated open/draft files). Independent multi-kernel runs
    (`leanchecker`, `leanchecker-paranoid`, `con-leche`, `con-ron`,
    `nanoda_bin`) verified the headline zero-Mathlib modules
    (`HARDENING_LOG.md`, `H17`–`H18`,
    `docs/HARDENING_AUDIT_3CYCLES.md`). Mathlib-dependent files compile
    in an optional workflow (`.github/workflows/grok-lean-mathlib.yml`)
    against Lean 4.33.1 (`33` files across 5 waves).
2.  **Exact certificates.** Bounded-difference upper bounds are integer
    potential certificates: for a target density $`p/q`$, every legal
    transition in a finite history graph satisfies an integer inequality
    whose closure proves $`q\,f_D(n)\le pn+M`$ (Lemma 5.2). Lower bounds
    are explicit periodic words checked at every cyclic start.
    Relaxation upper bounds are rational dual certificates whose
    constraint rows are *reconstructed from symbolic tags* by the
    verifier, never read from the certificate.
3.  **SAT.** 312 nontrivial CNF proofs behind the Grok seat’s finite
    $`r_k`$ upper bounds were regenerated and their hashes matched; each
    passed `drat-trim` (Astra replay,
    `lab/astra_audit/verify_grok_encoding.py`). Since v0.5.0 all 312
    also pass the playbook’s verified chain `drat-trim -L` → LRAT →
    `cake_lpr` (CakeML, proved correct in HOL4; GR206), joined by 110
    Verified-LRAT proofs in `neon4-dossier/sat/`, 345/345 pure-RUP LRAT
    proofs in `lab/order64_lrat/`, and 30/30 $`s_4`$ CaDiCaL LRAT proofs
    (`SaturationK4Exact.lean`). For every $`k\ge 2`$ and every finite
    interval, Lean proves that the progression clauses hold exactly on
    the subsets containing no $`k`$-term progression of positive common
    difference (`Erdos142Sat.satisfies_rows_iff_apFree`). Lean also
    proves that the G2 sequential counter admits an assignment to its
    auxiliary variables exactly when at least the target number of sites
    are selected. This covers every threshold from one through the
    interval length, including both endpoint encodings. The combined
    theorem is `G2SequentialCounter.g2_model_iff`. A finite replay
    numbers the auxiliary variables in first-use order and matches all
    312 archived CNF digests. A general proof of the numbering and
    DIMACS serialization remains open. The $`r_3(212)`$ search uses a
    different order-encoded prefix counter. Lean characterizes its
    logical encoding in `SatPrefixCounter.exists_extension_iff`; this
    result alone gives neither value for $`r_3(212)`$.
4.  **Independent replay.** Wherever possible a result is reproduced by
    a second seat or independent implementation in another language (for
    example Neon’s Rust $`\beta_3(19)`$ solver against Astra’s C++
    replay; Neon’s SA$`_{R2}`$ certificates against an Eshkol verifier
    written by the Grok seat; four-language ASM/C++20/Safe Rust/Zig
    cutoff verifiers; and triple-verified C++20/Zig/Rust log-concavity
    counts). Results with only one implementation are flagged.

The CI workflow `.github/workflows/ci.yml` regenerates the registers and
runs the full `lab/tests/` regression suite (`163` unit tests on Linux,
Windows and macOS, alongside `54` in `lab/sat/`, `26` in `site/`, `10`
in `neon4-dossier/sat/`, `10` in `lab/neon_spectral_sos/tests/`, `6` in
`lab/affine_folner_suite/`, and `3` cross-shell checklist tests in
`scripts/test_repo_checklist.py` — `272` total), certificate verifiers,
the Lean sorry/axiom fence audit, and the Build Standard audit; every
workflow in this repository is *informational* (Build Standard hard
rules R1 and R3: a red run is recorded as a finding to fix, never used
as a commit or push gate). `grok-novelty-gate.yml` reports any register
row claiming novelty without a prior-art citation.

# 6 Theorems, lemmas and propositions

Each result carries a status line: **Status** (K, C, P, N, R, X as in
the claims ledger), **Source** (who proved or computed it first) and
**Evidence** (files). Proofs are given in full when they are short;
otherwise a precise reference is given.

## 6.1 Basic lemmas on bounded differences

**Lemma 5.1 (existence of $`\beta_k(D)`$).** For fixed $`k,D`$ the
sequence $`f_{k,D}`$ is subadditive,
$`f_{k,D}(m+n)\le f_{k,D}(m)+f_{k,D}(n)`$, hence
$`\beta_k(D)=\lim_n f_{k,D}(n)/n=\inf_n f_{k,D}(n)/n`$ exists.

*Proof.* A legal word of length $`m+n`$ splits into a legal prefix of
length $`m`$ and a legal suffix of length $`n`$. Apply Fekete’s lemma.
$`\square`$

*Status:* P + K (both halves proved in Lean with Mathlib:
`GrokStmt.f_subadditive`, `GrokStmt.tendsto_beta`,
`grok-dossier/lean-ci/proofs/GrokStatements.lean`). *Source:* standard;
Raff–Zeilberger (Raff and Zeilberger 2009).

**Lemma 5.2 (strict-prefix reduction).** Fix $`D`$ and a rational target
$`p/q`$. Give a word $`w`$ the score
$`\sigma(w)=q\cdot\#\{\text{ones of }w\}-p\cdot\lvert w\rvert`$. Let
$`\mathcal{P}`$ be the set of legal words all of whose nonempty prefixes
have strictly positive score. If $`\sigma(w)\le M`$ for every
$`w\in\mathcal{P}`$, then $`\sigma(w)\le M`$ for every legal word $`w`$,
and so $`q\,f_D(n)\le pn+M`$ for all $`n`$ and $`\beta_3(D)\le p/q`$.

*Proof.* Let $`w`$ be legal. If $`w\notin\mathcal{P}`$ and $`w`$ is
nonempty, let $`u`$ be its shortest nonempty prefix with
$`\sigma(u)\le0`$ and write $`w=uv`$. Then $`v`$ is legal (a suffix of a
legal word), $`\lvert v\rvert<\lvert w\rvert`$, and
$`\sigma(w)=\sigma(u)+\sigma(v)\le\sigma(v)`$. Iterating ends at the
empty word (score $`0\le M`$, since the empty word is vacuously in
$`\mathcal{P}`$) or at a word of $`\mathcal{P}`$. $`\square`$

*Status:* P + K (unconditionally proved for arbitrary $`k,D,p,q,M`$ in
zero-Mathlib Lean 4.35.0, `lean/StrictPrefixReduction.lean`:
`strict_prefix_reduction`, `affine_bound_of_strict_prefix`,
`density_le_of_strict_prefix`; purely constructive axioms
`[propext, Quot.sound]`, zero `Classical.choice`,
`leanchecker`-verified). *Source:* Astra
(`lab/astra_prefix_density/README.md`, `lab/astra_cyclic27/`). The
finite exploration of $`\mathcal{P}`$ through its last $`2D`$ bits is
what makes the certificates at $`D\ge27`$ feasible: the full De
Bruijn-type state graph at $`D=19`$ already has $`14{,}273{,}328`$
vertices and $`19{,}925{,}242`$ edges (Neon C16), whereas the
strict-prefix graph at $`D=27`$ needs $`79{,}685`$ histories
(`grok-dossier/beta_ladder/ladder.json`).

## 6.2 The bridge between the D-flow and $`r_3`$

**Theorem 5.3 (sandwich).** For every $`D\ge1`$,
``` math
\max_{n\ge1}\frac{r_3(n)}{n+D}\;\le\;\beta_3(D)\;\le\;\min_{1\le m\le 2D+1}\frac{r_3(m)}{m}.
```

*Proof.* Lower bound: let $`A\subseteq[n]`$ be 3-AP-free with
$`\lvert A\rvert=r_3(n)`$ and repeat the block “indicator of $`A`$, then
$`D`$ zeros” with period $`n+D`$. Two ones in different blocks are more
than $`D`$ apart, so a forbidden triple with step $`d\le D`$ lies in one
block and hence in $`A`$, which is impossible. The word has density
$`r_3(n)/(n+D)`$. This gives the bound for every $`n`$. For fixed $`D`$,
Roth’s theorem (Roth 1953) gives $`r_3(n)=o(n)`$, so these ratios tend
to zero. Their first value is positive, hence their maximum is attained
among finitely many initial terms. Upper bound: a window of length
$`m\le2D+1`$ in a legal word contains no 3-AP at all, since any 3-AP
inside it has step $`\le(m-1)/2\le D`$; so it holds at most $`r_3(m)`$
ones. Tile a long word by such windows and use Lemma 5.1. $`\square`$

*Status:* The padding and finite-window bounds are proved in Lean for
every $`k\ge2`$, conditional on the limiting density specification. For
$`k=3`$ the admissibility predicates agree on every word of length at
most $`2(D+1)`$. The first longer interval contains the triple
$`0,D+1,2(D+1)`$. This threshold is sharp for agreement of predicates.
Two different families of admissible sets can still have the same
maximum size. For the originally tabulated windows, the comparison at
$`D=51`$ gives $`32/173\le3/13\le27/103`$. Grok and Opus supplied the
earlier finite comparisons. The hypotheses and proof are in
`lean/CutoffWindow.lean`. The independent three-term formalization
proves the pointwise bounds for each admissible $`n`$ and $`m`$ as
`GrokStmt.thm5_3` in
`grok-dossier/lean-ci/proofs/GrokSandwichLower.lean`.

**Theorem 5.4 (finite certificate inequality).** If Lemma 5.2 certifies
$`p/q`$ at cutoff $`D`$ with maximal score $`M_D`$, then for all
$`n\ge1`$
``` math
r_3(n)\le f_D(n)\le\Big\lfloor\frac{pn+M_D}{q}\Big\rfloor .
```

*Proof.* A 3-AP-free subset of $`[n]`$ is a legal word for every $`D`$,
and Lemma 5.2 bounds its score by $`M_D`$. $`\square`$

Let $`E(n)`$ denote the minimum of these bounds over the 38 rows with
$`1\le D\le38`$. A comparison with OEIS A003002 for $`1\le n\le211`$
gives equality at 29 values, the last at $`n=44`$. At $`n=211`$ it gives
$`E(211)=59`$ and $`r_3(211)=43`$. *Evidence:*
`grok-dossier/beta_decay_grok.py` and
`grok-dossier/beta_ladder/ladder.json` (Grok seat).

**Corollary (strictness for every $`n\ge45`$).** Each of the 38 slopes
is at least $`10/39`$. Each floor in the minimum therefore increases by
at least $`\lfloor211\cdot10/39\rfloor=54`$ when $`n`$ increases by 211.
Splitting a progression-free set into consecutive intervals gives
$`r_3(n+211)\le r_3(n)+43`$. Since $`E(n)\ge r_3(n)`$, we obtain
$`E(n+211)-r_3(n+211)\ge11`$ for every $`n\ge0`$. The finite comparison
covers $`45\le n\le210`$. The value of $`r_3(212)`$ remains open.

*Evidence:* `lean/CertificateGap.lean` proves interval subadditivity for
all $`k\ge1`$ and the per-row gap conditional on the certified slope,
line bound, and 211-site bound. The finite input checks are in
`lab/tests/test_certificate_gap.py`.

**Theorem 5.5 (no power law).** As $`D\to\infty`$,
$`\beta_3(D)=D^{-o(1)}`$. Precisely, for large $`D`$,
``` math
c(\log D)^{1/9}\;\le\;\log\frac1{\beta_3(D)}\;\le\;C\sqrt{\log D}+\log2,
```
and with Raghavan’s unrefereed bound the left side improves to
$`c(\log D)^{1/6-o(1)}`$.

*Proof.* By Theorem 5.3 with $`n=D`$, $`\beta_3(D)\ge r_3(D)/(2D)`$, and
Behrend’s construction gives $`r_3(D)/D\ge\exp(-C\sqrt{\log D})`$ for
large $`D`$ (any $`C>2\sqrt{2\log2}`$; Table B lists the sharper
constants). By Theorem 5.3 with $`m=2D+1`$ and Bloom–Sisask (Bloom and
Sisask 2023a) (a preprint; with refereed Kelley–Meka the exponent is
$`1/12`$), $`\beta_3(D)\le r_3(2D+1)/(2D+1)\le\exp(-c(\log D)^{1/9})`$.
$`\square`$

*Consequence.* Any fit $`\beta_3(D)\approx aD^{-\alpha}`$ with
$`\alpha>0`$ is asymptotically false regardless of its $`R^2`$. On the
13 drop points in $`3\le D\le51`$, least-squares fits of
$`\log(1/\beta)`$ against $`\sqrt{\log D}`$, $`\log D`$,
$`(\log D)^{1/6}`$ and $`\log\log D`$ have residual sums of squares
$`0.0292`$, $`0.0258`$, $`0.0366`$, $`0.0419`$; the best power
$`(\log D)^g`$ has $`g=0.93`$. Two-parameter fits on 13 points cannot
separate these shapes; the ladder does not measure the decay exponent
(`grok-dossier/BETA_DECAY_GROK.md`). *Status:* P + K for the qualitative
statement: $`\log\beta_3(D)/\log D\to0`$ is `GrokStmt.thm5_5`
(`grok-dossier/lean-ci/proofs/GrokThm55.lean`), which uses Theorem 5.3
at $`n=D`$ and Mathlib’s Behrend bound
$`r_3(N)\ge N\exp(-4\sqrt{\log N})`$. For $`D\ge1`$,
`GrokStmt.beta_three_lower` proves
$`\beta_3(D)\ge\frac12\exp(-4\sqrt{\log D})`$. Taking logarithms gives
the displayed upper bound on $`\log(1/\beta_3(D))`$ with $`C=4`$. The
growing lower bounds on this logarithm use the cited papers. *Source:*
Grok seat. Probably folklore.

**Theorem 5.6 (certified ladder).** The values in Table 1 and Table 2
(§6) are exact, except where an interval is given. In particular
$`\beta_3(D)=8/27`$ for $`19\le D\le26`$, $`\beta_3(27)=2/7`$,
$`\beta_3(D)=3/13`$ for $`39\le D\le51`$, $`\beta_3(D)=14/65`$ for
$`52\le D\le64`$ (sharp finite bound $`65f_{3,D}(n)\le 14n+466`$, drop
$`1/65`$ at $`D=52`$), $`\beta_3(D)=14/69`$ for $`65\le D\le68`$ (sharp
finite bound $`69f_{3,D}(n)\le 14n+530`$, drop $`56/4485`$ at $`D=65`$),
and $`\beta_3(D)=1/5`$ for $`69\le D\le84`$ (sharp finite bound
$`5f_{3,D}(n)\le n+39`$, drop $`1/345`$ at $`D=69`$; next open cutoff
$`D=85`$). For four, five, and six terms, $`\beta_4(D)=2/5`$ for
$`27\le D\le34`$ (sharp finite bound $`5f_{4,D}(n)\le 2n+32`$, drop
$`1/135`$ at $`D=27`$), $`5/9\le\beta_5(D)\le 3/5`$ for $`D=25,26`$
(sharp finite bound $`5f_{5,D}(n)\le 3n+38`$, zero checkpoints), and
$`\beta_6(5)=11/15`$, $`\beta_6(6)=5/7`$, $`\beta_6(7)=28/41`$,
$`\beta_6(8)=277/412`$, $`\beta_6(9)=75/112`$, $`\beta_6(10)=17/26`$,
with $`13/20\le\beta_6(11)\le 15/23`$ (width $`1/460`$; five consecutive
hyper-periodic Roth escapes $`P=123,412,112,26,60`$, plus the
constructive all-period cyclic ceiling
$`\sup_{P\ge 8}\operatorname{cap}_6(\mathbb{Z}_P)/P\le 2/3`$).

*Status:* K (for $`k=3, 1\le D\le18`$, plus 5-kernel Lean
reduction/compression/witness/sharpness proofs for $`k=3`$
$`D=52\text{--}84`$, $`k=4`$ $`D=27\text{--}34`$, $`k=5`$
$`D=25\text{--}26`$, and $`k=6`$ $`D=5\text{--}11`$ plus constructive
all-period cyclic ceiling) + C (for $`k=3`$ through $`84`$, $`k=4`$
through $`34`$, $`k=5`$ through $`26`$, and $`k=6`$ through $`11`$).
Zero-Mathlib Lean 4.35.0 (`lean/StrictPrefixCertEngine.lean`,
`lean/RothEscapeD13.lean`, `lean/RothEscapeD12.lean`,
`leanchecker`-verified) proves exact two-sided
`CutoffDensity.IsDensity 3 D p q` for the entire Raff–Zeilberger ladder
$`1\le D\le18`$ (`RothEscapeD12.beta3_ladder_1_to_18`). Five-kernel
zero-Mathlib Lean 4.35.0 modules `lean/GeneralCompression.lean`,
`lean/Cutoff52Plateau.lean`, `lean/Cutoff65Plateau.lean`,
`lean/Cutoff69Plateau.lean`, `lean/Cutoff27Plateau.lean`,
`lean/Cutoff5_25.lean`, `lean/HigherCutoffsFrontier.lean`,
`lean/CutoffFrontierExt.lean`, `lean/K6RothEscape.lean`, and
`lean/RothEscapeCascade.lean` (`[propext, Quot.sound]` only) prove
uniform all-$`k`$ lossless state compression, coordinate-reader
equivalence, block/tree induction, periodic lower witnesses, Roth
escapes, constructive
$`\sup_{P\ge 8}\operatorname{cap}_6(\mathbb{Z}_P)/P\le 2/3`$, exact
minimal period $`P\ge 412`$ for $`\beta_6(8)=277/412`$ via coprimality
(`CutoffFrontierExt.period_ge_412_of_density_277_412`), and sharp
additive constants ($`466, 530, 39, 32, 38`$), paired with independent
multi-language verifiers in `lab/cutoff52-64/` (Rust + Go, 236,797
checkpoints, 208,813,335 raw 104-bit visits), `lab/cutoff65-84/`
(tri-verified C++20/OpenMP/BMI2 ASM + Safe Rust + Zig `ReleaseSafe`),
`lab/cutoff27-34/` (Rust + Go, 12,892 checkpoints, 2,364,977,034 raw
81-bit visits, plus native Lean `ReplayBlocks27.lean`),
`lab/cutoff5-25/` (Rust + Go, 179,812,211 visits, 0 survivors),
`lab/zig_dflow_frontier/` (Zig 0.17.1 + Safe Rust, 127,664,576 edges),
and `lab/hpc_cutoffs/` (4-language bit-exact x86-64 BMI2-SHLD ASM,
portable C++20, Safe Rust, and Zig 0.17 cross-checking
$`\beta_6(7)=28/41`$, $`\beta_6(8)=277/412`$, and
$`\beta_5(25)\le 11/18`$). *Sources:* $`D\le17`$ Raff–Zeilberger;
$`D=18`$ canonical lab and Neon; $`19\le D\le26`$ Neon 4 (two Rust
solvers), replayed by Astra in C++; $`D=27`$ Astra (two maximizing
period-28 orbits); $`28\le D\le51`$ Astra; $`k=3`$ $`52\le D\le84`$,
$`k=4`$ $`27\le D\le34`$, $`k=5`$ $`25\text{--}26`$, and $`k=6`$
$`5\text{--}11`$ Neon 4 / Antigravity (Rust + Go + Zig + C++20/ASM +
5-kernel Lean, superseding the earlier $`D=52`$ bracket
$`[14/65, 11/48]`$ and $`k=5`$ bracket $`[5/9, 5/8]`$). The Grok seat
independently replayed $`D\le38`$ (`grok-dossier/beta_ladder/`).

**Period 54 at the four-term cutoff 27.** Let
$`S\subseteq\mathbb{Z}/54\mathbb{Z}`$ avoid four occupied positions
$`a,a+d,a+2d,a+3d`$ for every $`1\le d\le27`$, with positions read
modulo 54 even when they repeat. Then $`\lvert S\rvert\le21`$
(proof-checked). In each residue class modulo 3, write the positions as
$`r+3t`$. The occupied indices $`t\in\mathbb{Z}/18\mathbb{Z}`$ avoid the
nine steps $`1\le e\le9`$, since a progression there lifts to one of
step $`3e`$ in $`S`$. Each class has at most seven occupied indices,
giving $`\lvert S\rvert\le3\cdot7`$. Lean checks this argument in
`Cutoff27Period54.period54_cap`. An independent enumeration tests all
$`\binom{18}{8}=43{,}758`$ eight-element supports. An UNSAT certificate
gives a further check on this 18-site subproblem.

The exact maximum on 54 sites at cutoff 27 is **18**
(computer-assisted). A support of size 18 attains it, and a separate
native search excludes size 19 after 2,594,451 nodes. An independent
enumeration checks 88,452 pairs of coset supports and reaches the same
conclusion. A larger support would contain a legal 19-element subset.
This finite maximum concerns period 54 (`18/54 = 1/3`); the unrestricted
cutoff density is now closed at $`\beta_4(27\text{--}34)=2/5`$
(`lab/cutoff27-34/`, `lean/Cutoff27Plateau.lean`). The witness, search
record and certificate are in `lab/cutoff27-period54/`.

**Proposition 5.7 (the $`D=12`$ Roth escape).** Say that a support
$`A\subseteq\mathbb{Z}/p\mathbb{Z}`$ is *cyclically 3-AP-free* if no
$`a,a+d,a+2d`$ all belong to $`A`$ for any nonzero residue $`d`$; this
convention includes a step of order two at even $`p`$. The maximum of
$`\lvert A\rvert/p`$ over all such supports with $`p\ge13`$ is $`6/19`$.
This is smaller than $`\beta_3(12)=56/177`$ by $`2/3363`$. The
maximizing period-177 word for cutoff 12 has a triple of step 13. For
$`1\le D\le16`$, cutoff 12 is the only cutoff whose optimum is not
attained by a legal periodic lift of a cyclically 3-AP-free support.

*Proof of the all-period comparison.* For $`p>13`$, the periodic lift of
$`A`$ avoids all integer steps $`1`$ through $`13`$, since none is zero
modulo $`p`$. Its density is at most the published cutoff-13 value
$`\beta_3(13)=6/19`$ (Raff and Zeilberger 2009). At $`p=13`$, direct
enumeration gives maximum cardinality $`4`$. At $`p=19`$, the six
residues $`\{0,2,3,7,8,10\}`$ contain no cyclic triple and attain
$`6/19`$. Every nonempty periodic lift contains integer triples of step
$`p`$; the claim is not that any such lift avoids all integer 3-APs. The
same period-19 support avoids every integer step through $`18`$, so
monotonicity and the published $`\beta_3(17)=6/19`$ also prove
$`\beta_3(18)=6/19`$.

*Status:* P + K (unconditional in zero-Mathlib Lean 4.35.0). *Evidence.*
`lean/StrictPrefixCertEngine.lean`, `lean/RothEscapeD13.lean`, and
`lean/RothEscapeD12.lean` (zero Mathlib, zero `native_decide`,
`leanchecker`-verified, standard axioms only) close Proposition 5.7
unconditionally as `RothEscapeD12.prop_5_7_roth_escape`: a 9,453-state
closed strict-prefix potential BST proves $`19\,f_{3,13}(n)\le 6n+68`$
and $`\beta_3(13\text{--}18)=6/19`$ (`density_D13_to_D18`), exhaustive
enumeration proves $`\operatorname{cap}_3(\mathbb{Z}_{13})\le4`$ and the
all-period cyclic optimum $`\max_{p\ge13}\lvert A\rvert/p=6/19`$
(`max_cyclic_density_ge_13`), an 18,940-state closed strict-prefix
potential BST proves $`177\,f_{3,12}(n)\le 56n+632`$ and
$`\beta_3(12)=56/177`$ (`density_D12`), explicit verification gives the
period-177 witness with step-13 triple $`(9,22,35)`$ and exact margin
$`56/177 - 6/19 = 2/3363`$, and `cyclic_attained_except_12` certifies
cyclic attainment for every other $`1\le D\le16`$. Independently,
`lean/RothEscape.lean` kernel-checks the period-177 witness,
$`\operatorname{cap}_3(\mathbb{Z}_p)`$ ($`13\le p\le 19`$), and
higher-$`k`$ escapes, and `grok-dossier/lean-ci/proofs/GrokProp57.lean`
(Mathlib) proves the all-period cyclic transfer `prop5_7_roth_escape`.
See MCode (BOUND_ZOO MCB06) and the frontier addendum for the
independent cyclic check. For four terms, Neon C39 records analogous
escapes at $`D=11`$ ($`27/56`$, period 56) and $`D=12,13`$ ($`33/70`$,
period 140).

## 6.3 The ratio question

**Proposition 5.8.** Fix an integer $`m\ge3`$ and write
$`n=\lceil\log_2 m\rceil`$. Suppose there are constants $`\theta>0`$ and
$`c>0`$ and an eventually positive function $`L(N)=(\log N)^{o(1)}`$
such that $`r_3(N)\le N\exp(-c(\log N)^\theta/L(N))`$ for all
sufficiently large $`N`$. If $`1/n<\theta`$, then $`r_3(N)/r_m(N)\to0`$.
With $`\theta=1/6`$ (Raghavan, $`L=(\log\log N)^{1/6}`$) this holds for
$`m\ge65`$; with $`\theta=1/9`$ (Bloom–Sisask) for $`m\ge513`$; with
$`\theta=1/12`$ (Kelley–Meka) for $`m\ge4097`$.

*Proof.* Rankin–O’Bryant (Rankin 1961; O’Bryant 2011) give
$`r_m(N)\ge N\exp(-C_m(\log N)^{1/n})`$ with $`n=\lceil\log_2 m\rceil`$.
Then
$`\log(r_3/r_m)\le -c(\log N)^\theta/L(N)+C_m(\log N)^{1/n}\to-\infty`$
when $`1/n<\theta`$. For $`\theta=1/t`$ with $`t`$ a positive integer,
this means $`n\ge t+1`$, that is, $`m\ge2^t+1`$. $`\square`$

**Corollary 5.9.** Assuming Proposition 5.8, some fixed $`j`$ with
$`3\le j\le64`$ has $`\liminf_{N\to\infty}r_j(N)/r_{j+1}(N)=0`$. For
every $`N\ge1`$, the unconditional pointwise inequality is
$`\min_{3\le j\le64} r_j(N)/r_{j+1}(N)\le \bigl(r_3(N)/r_{65}(N)\bigr)^{1/62}`$.
An index attaining this minimum can depend on $`N`$.

*Proof.* $`r_3/r_{65}=\prod_{j=3}^{64}r_j/r_{j+1}`$ with every factor in
$`(0,1]`$; if every factor had a positive liminf the product would too.
Each of the 62 factors is at least their minimum. Multiplying these
inequalities and taking the 62nd root gives the quantitative bound.
$`\square`$

*Status:* P + K for both Proposition 5.8 and Corollary 5.9
(`grok-dossier/lean-ci/proofs/GrokProp58.lean` proves
`GrokStmt.prop5_8_general`, `GrokStmt.prop5_8_raghavan` $`\to`$
`GrokStmt.Stmt_Prop5_8`, `GrokStmt.prop5_8_bloom_sisask`,
`GrokStmt.prop5_8_kelley_meka`, and `GrokStmt.cor5_9_raghavan` $`\to`$
`GrokStmt.Stmt_Cor5_9` from the explicitly supplied analytic estimates;
`grok-dossier/lean-ci/proofs/GrokCor59.lean` proves
`GrokStmt.cor5_9_pointwise` for every $`N\ge1`$ and
`GrokStmt.cor5_9_of_prop5_8`); $`m\ge65`$ depends on Raghavan’s
unrefereed preprint and $`m\ge513`$ on Bloom–Sisask’s arXiv note, which
has no journal record either; refereed work alone (Kelley–Meka, FOCS
2023) gives $`m\ge4097`$ (E26). The asymptotic argument leaves the fixed
index unidentified and gives small ratios along a subsequence.
Convergence of the full sequence remains open. *Source:* first recorded
in the atlas by `lab/RATIO_NOTE.md` and by an Opus Lean statement
(`FV142V.weakRatio_4096`, a `sorry`); restated with exact inputs by the
Grok seat (`grok-dossier/R3_RJ_REMARK.md`). *Priority:* no published
statement found (search log in that file); likely folklore. A question
to Raghavan was drafted but **not sent**.

**Quantitative form with published analytic inputs (derived).** There
exist a fixed $`j`$ with $`3\le j\le4096`$ and a constant $`d>0`$ such
that

``` math

E_j=\{N\ge1:r_j(N)/r_{j+1}(N)\le\exp(-d(\log N)^{1/12})\},
\qquad \limsup_{M\to\infty}\frac{|E_j\cap[1,M]|}{M}\ge\frac{1}{4094}.
```

*Proof.* Put $`L=\log N`$. The Kelley–Meka upper bound and O’Bryant’s
lower construction give $`r_3(N)\le N\exp(-cL^{1/12})`$ and
$`r_{4097}(N)\ge N\exp(-CL^{1/13})`$ for positive constants $`c,C`$ and
all sufficiently large $`N`$. Since $`CL^{1/13}\le(c/2)L^{1/12}`$
eventually, the product of the 4,094 adjacent ratios from 3 through 4096
is at most $`\exp(-(c/2)L^{1/12})`$. At least one factor satisfies the
defining inequality of $`E_j`$ with $`d=c/8188`$. The union of these
4,094 sets contains all sufficiently large lengths. Finite subadditivity
of upper density gives one fixed set with upper density at least
$`1/4094`$. Along it the adjacent ratio tends to zero, and positivity
gives zero liminf for the same index.

*Formal scope (proof-checked).*
`GrokStmt.fixed_index_4096_from_estimates` derives both conclusions from
the two analytic estimates supplied as Lean hypotheses. The mathematical
conclusion uses the published estimates. The identity of the index and
convergence along all lengths remain open. [Analytic inputs, proof and
Lean
statement](https://github.com/0thernes/erdos-142-atlas/blob/1cff550431a9232aa400c4fa75fb1f9cbbd16e93/lab/fixed_index_density/README.md)

## 6.4 Relaxation hierarchies on $`H_3(N)`$

**Theorem 5.10 (first-round Sherali–Adams).** $`\mathrm{SA}_1(N)=4N/7`$
for every $`N\ge11`$, and $`\mathrm{SA}_1(10)=166/29`$.

*Status:* K + C (complete zero-Mathlib Lean 4.35.0 proof
`SheraliAdams1.thm_5_10` in `lean/SheraliAdams1.lean` and
`lean/SheraliAdams1Certs.lean`: all 15 exact rational duals
$`3\le N\le 17`$, all 6 non-uniform primals, uniform $`4N/7`$ witness,
and strong induction for all $`N\ge 11`$, `leanchecker`-verified with
standard axioms only; independent Python rational checker in
`lab/astra_sa_blocks/` and lower bound
`SoSBarrier.sa2_full_four_sevenths_barrier` in `neon4-dossier/lean/`).
*Source:* Astra with Neon’s moment witness and Lean kernel
formalization. *Prior art:* Dash’s 2001 thesis has the $`N/2`$ barrier
for a different (Lovász–Schrijver) hierarchy; the exact value $`4N/7`$
was not found in the literature.

**Theorem 5.11 (first PSD separation).** The first PSD lift equals the
first linear lift for $`N\le14`$ and is strictly smaller for every
$`N\ge15`$; $`25/3\le\mathrm{SA}_1^{+}(15)\le433/51`$. For all $`N\ge7`$
and $`L\ge1`$, $`(N+1)/2\le\mathrm{SA}_1^{+}(N)\le(N+L-1)(L+1)/(2L)`$,
so the limiting density is exactly $`1/2`$.

*Status:* K + C + P (complete zero-Mathlib Lean 4.35.0 kernel proof
`PSDSeparation.thm_5_11` in `lean/PSDSeparation.lean` and
`lean/PSDSeparationTheory.lean`: equality for all $`1\le N\le 14`$
including exact integer SOS at $`N=8,10`$, strict separation for all
$`N\ge 15`$ via 7 kernel-checked PSD duals plus stride-7 induction, the
15-site bracket $`[25/3,433/51]`$, the all-size window sandwich, and
exact $`\varepsilon`$–$`N`$ limiting density $`1/2`$,
`leanchecker`-verified with standard axioms only and live tamper control
in `lean/NegativeTamperTest.lean`; independent Python certificates in
`lab/astra_psd_onset/`, `lab/astra_psd_cut/`, and window proof in
`seats/astra-psd-windows.md`). *Source:* Astra (certificates and window
argument) and Neon (zero-Mathlib Lean 4.35.0 kernel proof).
Burer–Vandenbussche (Burer and Vandenbussche 2006) report numerics only.

**Lemma 5.12 (subadditivity of $`U`$).** $`U(a+b)\le U(a)+U(b)`$,
$`U(1)\le1`$, $`U(3)\le2`$, and $`U(N)\ge r_3(N)`$.

*Proof.* Given a feasible moment vector on $`[a+b]`$, restrict it to the
moments supported in $`\{1,\dots,a\}`$, and translate those supported in
$`\{a+1,\dots,a+b\}`$ to $`\{1,\dots,b\}`$. Every constraint of $`U`$ on
a sub-interval (atoms, edge inequalities, their products with pair
factors, and $`y_T=0`$ on 3-APs) is also a constraint on $`[a+b]`$, and
translation maps 3-APs to 3-APs, so both restrictions are feasible; the
objective splits. The bound $`U(1)\le1`$ follows from the atom
$`1-x_1\ge0`$ and $`U(3)\le2`$ from the edge $`\{1,2,3\}`$. The
indicator of a 3-AP-free set gives a feasible integral point, so
$`U(N)\ge r_3(N)`$. $`\square`$

*Formal scope (proof-checked).* The theorem `GrokU.lemma5_12` proves all
four assertions. For the last one, `GrokU.r3_le_U` shifts a maximum
3-AP-free set from $`\{1,\ldots,N\}`$ to $`\{0,\ldots,N-1\}`$,
constructs its feasible indicator moments and identifies their objective
with the original cardinality. The rational dual bounds used in Theorem
5.13 are checked by the external certificate programs. [Lean proof and
axiom
queries](https://github.com/0thernes/erdos-142-atlas/blob/1cff550431a9232aa400c4fa75fb1f9cbbd16e93/grok-dossier/lean-ci/proofs/GrokU.lean)

**Theorem 5.13 (second-round SA is strictly below one half from 17 on,
exact limit $`6/13`$, Rook-Placement SA, and all-round Sherali–Adams
remains linear).** $`U(N)<N/2`$ for every $`N\ge17`$, and
$`U(N)\ge N/2`$ for every $`N\le16`$. Moreover
``` math
\begin{aligned}
\lim_{N\to\infty}\frac{U(N)}{N} &= \inf_N\frac{U(N)}{N} = \frac{6}{13} \approx 0.461538,\\
\text{with finite-window upper bounds }\quad \frac{1137}{2423} &\approx 0.469253 < \frac{94340413}{200000000} = 0.471702065 < \frac{123372457}{260000000} = 0.47450945 .
\end{aligned}
```
The sharpest finite-window upper limit $`1137/2423\approx0.469253`$
(narrowing the corridor width to $`243/31499\approx0.007715`$, and
strictly improving on both $`N=26`$ and the $`N=40`$ finite dual
$`94340413/200000000=0.471702065`$) is proved unconditionally by a
65-term translation-invariant rational dual of window $`W=36`$
(`SheraliAdamsHierarchyBarrier.ufull_ti_upper_W36`, alongside exact
cyclic $`U_{\mathrm{full}}(\mathbb{Z}_7)/7=6/13`$, 5-kernel Lean 4.35.0
verified in `lean/SheraliAdamsHierarchyBarrier.lean`). More generally,
for every fixed Sherali–Adams round $`t\ge1`$, the 2-moment exchangeable
pseudo-distribution in `lean/SheraliAdamsBarrier.lean` proves
$`\mathrm{SA}_t(H_3(N))\ge\frac{2(t+1)}{t^2+3t+3}N`$ (strictly exceeding
the naive uniform bound $`2N/(t+3)`$ for every $`t\ge1`$),
`lean/SheraliAdamsHierarchyBarrier.lean` and
`lean/SAHierarchyBlindness.lean` prove
$`\mathrm{SA}_t^{\mathrm{full}}(H_k(N))\ge\frac{k-1}{t+k}N`$ for all
$`k\ge3,t\ge1,N\ge1`$, and at round 1 for arbitrary $`k\ge3`$,
$`\mathrm{SA}_1(H_k(N))\ge\frac{(k-1)^2}{k^2-k+1}N`$ (strictly exceeding
$`\frac{k-1}{k+1}N`$). In Editions 5.1–6.0 (`v0.17.0`–`v0.18.0`), two
independent zero-Mathlib Lean developments — `lean/SA2ExactLimit.lean`
($`2^a 3^b`$ grid) and 5-kernel `lean/SA2ExactSixThirteenths.lean`
($`2^a 9^b`$ 5-inequality grid, plus `sa3_all_rounds_quadratic_ladder`,
`lab/sa2_exact_limit/`) — close Q6 to **exact zero gap**
$`\lim_{N\to\infty} U_{\mathrm{full}}(N)/N = \inf_N U_{\mathrm{full}}(N)/N = 6/13`$;
`lean/SAHierarchyExact.lean` proves exact
$`\lim_{N\to\infty}\mathrm{SA}_1(H_k(N))/N=(k-1)^2/(k^2-k+1)`$ for all
$`k\ge3`$; and `lean/RookFolnerSA.lean` plus
`lean/RookFolnerExactExt.lean` (5 independent kernels, `3,280`
declarations) establish the **Rook-Placement Følner theorem** proving
exact $`\lim_{N\to\infty}\mathrm{SA}_2(H_4(N))/N = 21/34`$, exact
$`\lim_{N\to\infty}\mathrm{SA}_2(H_5(N))/N = 52/73`$, exact
$`\lim_{N\to\infty}\mathrm{SA}_2(H_6(N))/N = 105/136`$, exact
$`\lim_{N\to\infty}\mathrm{SA}_2(H_8(N))/N = 301/358`$, tightened
$`\mathrm{SA}_2(H_7)/N \in [186/229, 13/16]`$, sharpened round-3 window
$`8/21 \le \liminf \mathrm{SA}_3(H_3)/N \le \limsup \le 848/2177 < 46/117 < 2/5 < 8/19 < 6/13`$,
and exact zero-gap cyclic $`\mathrm{AGL}(1, \mathbb{F}_p)`$ closures
$`\mathrm{SA}_3(\mathbb{Z}_{11}, k=3)/11 = \mathrm{SA}_3(\mathbb{Z}_{13}, k=3)/13 = 8/21`$
and $`\mathrm{SA}_2(\mathbb{Z}_{11}, k=7)/11 = 186/229`$. Thus no fixed
level of linear Sherali–Adams achieves $`o(N)`$ on $`H_k(N)`$, and by
Proposition 5.14 the entire closed half-plane $`k \ge \max(3, r + 1)`$
of the Lasserre/SoS hierarchy is likewise unconditionally linearly
blind.

*Proof.* For $`N\le16`$, $`r_3(N)\ge N/2`$ (A003002), so $`U(N)\ge N/2`$
by Lemma 5.12. Rational dual certificates give $`U(N)<N/2`$ for
$`N=17,\dots,26`$: $`N=17`$–$`19`$ by Neon (AX07; Neon’s $`N=16`$
certificate gives $`U(16)\le8000009/10^6`$, which is consistent with
$`U(16)\ge8`$ and does not separate), $`N=20`$ by Astra
($`U(20)\le1198211/125000`$) and the Grok seat ($`\le95855759/10^7`$),
and $`N=17,20`$–$`26`$ by the Grok seat, each re-verified by Neon’s
reconstructing verifier and by an independent Eshkol verifier. The Grok
values are $`U(17)\le2071583/250000`$, $`U(21)\le100402677/10^7`$,
$`U(22)\le13100797/1250000`$, $`U(23)\le109452849/10^7`$,
$`U(24)\le57044927/(5\cdot10^6)`$, $`U(25)\le118697327/10^7`$,
$`U(26)\le123372457/10^7`$ (1,023 dual terms, 223,600 constraint rows;
verified on 1 December 2026 by the Eshkol verifier and by Neon’s
reconstructing verifier with `--require-below-half`). (Before the
$`N=26`$ certificate, $`U(26)\le U(23)+U(3)\le12.9452849<13`$ already
closed $`N=26`$.) For $`N\ge27`$, Astra’s block cover
(`lab/atlas_review_20261130/SA_BLOCKS.md`, checked by
`verify_sa_blocks.py` in CI) writes $`N`$ as a sum of certified blocks
with strict per-block slack. The limit statement is Fekete’s lemma
applied to Lemma 5.12. $`\square`$

*Status:* C + P + K. *Source:* Neon (certificates 16–19, onset at 17,
all-round SA barrier), Astra (block subadditivity, $`N\ge27`$,
$`U(20)`$), Grok seat (certificates 17, 20–26, closure of 22–26, limit
bound), Opus/Antigravity lane
(`grok-dossier/lean-ci/proofs/GrokThm513.lean`,
`lean/SheraliAdamsBarrier.lean`, `lean/SAHierarchyBlindness.lean`).
*Formal scope (proof-checked, including errata E33 and E34):* Auditing
`GrokU.lean` while building the dual verifier uncovered formalization
bug `E33` at line 51: `GrokU.feasible` restricted pair-lifted `ap2Val`
constraints to intra-AP pairs $`\{u,v\}\subseteq\{a,b,c\}`$ rather than
all pairs $`u<v<N`$, forcing `GrokU.U` to satisfy $`U(N)\ge 4N/7`$
(`grokU_four_sevenths_barrier`). Keeping `GrokU.lean` intact as
evidence, `GrokThm513.lean` defines the repaired full round-2 LP
`GrokU.UFull`, proves all four Lemma 5.12 properties, proves a sound
general rational dual-certificate verifier (`UFull_le_of_dualCert`),
kernel-verifies `sa_N10.json` (`UFull` $`10\le 137/27`$, separating
`UFull` $`10 < U(10)`$), and proves the Fekete limit
(`thm5_13_limit_of_N26`), the block-cover induction
(`thm5_13_below_half_all_N` from `N=17..26`), and the unconditional
lower half (`thm5_13_ge_half_le_16` for $`N\le16`$). A subsequent
5-kernel audit uncovered the zero-Mathlib analog `E34` in
`lean/SA2DualSoundness.lean`: `SA2Feasible` omitted degree-3 pair-lifted
`ap2` constraints, admitting `(D=7, y1=4, y2=2, y3=0)` for every $`N`$
so `CertifiedSA2Blocks SA2Upper` implies `False`.
`lean/SAHierarchyBlindness.lean` kernel-proves `E34`, repairs
feasibility as `SA2FullFeasible` with exact symmetric round-2 optimum
`6/13` (`[propext, Quot.sound]` only), and supplies an independent
`kSubsets` hypergeometric proof of
$`\mathrm{SA}_t(H_k(N))\ge\frac{k-1}{t+k}N`$ alongside
`lean/SheraliAdamsBarrier.lean`
($`\mathrm{SA}_t(H_3(N))\ge\frac{2(t+1)}{t^2+3t+3}N`$). The larger
rational duals at $`N\in\{10,12,17,\dots,26\}`$ are now unconditionally
kernel-verified directly inside zero-Mathlib Lean 4.35.0 by two
independent implementations: `lean/SA2CertsKernel.lean` (8-way radix
trie, also verifying $`N=40`$ at $`94340413/200000000=0.471702065`$) and
`lean/SA2FullCerts.lean` (independent binary trie with 3 live negative
tamper controls), upgrading Theorem 5.13 to `proved` alongside the
external Neon and Eshkol checkers. *Scope:* this is a statement about a
relaxation. It says the relaxation’s density bound falls below $`1/2`$
yet stays bounded below by $`6/13`$ (and at every fixed linear round
$`t`$ stays $`\Omega_t(N)`$); it says nothing new about $`r_3`$, whose
density is $`o(1)`$. Edition 2.1 stated the limit bound from $`N=25`$
($`<0.47478931`$); the direct $`N=26`$ certificate improves it (P-7).
Astra’s separate $`N=26`$ certificate
(`lab/atlas_review_20261130/sa_N26.json`, $`U(26)\le12.353687`$) is
consistent with it and weaker.

**Proposition 5.14 (complete closed half-plane Lasserre linear blindness
and degree-6 SoS frontier).** Across the entire closed half-plane
$`r \ge 1`$ and $`k \ge \max(3, r + 1)`$, fixed-level Lasserre/SoS
relaxations remain unconditionally linearly blind on $`H_k(N)`$ for
every $`N \in \mathbb{N}`$:
(i)~$`L_2(H_3(N)) \ge L_2^+(H_3(N)) \ge N/16`$ in Lean (sharpened to
$`N/10`$ in exact rational arithmetic);
(ii)~$`L_r^+(H_k(N)) \ge \frac{2}{7} N`$ for all $`r \ge 2, k \ge 2r`$
(and $`L_r^+(H_k(N)) = N`$ when $`2r < k`$) and
$`L_r^+(\mathcal{H}) \ge N / (2 + 8^r(r + r^2\Delta_2 k + 1)^r)`$ for
all $`r \ge 1, k \ge r + 2`$; (iii)~along the critical diagonal
$`k = r + 1`$ ($`r \ge 3`$), vertex-completion moment boosting and
$`\lceil r/2 \rceil \ge 2`$ cross-partition rigidity yield
$`L_r^+(H_{r+1}(N)) \ge N / q_{\mathrm{diag}}(r)`$ (including degree-6
SoS on $`H_4`$, degree-8 SoS on $`H_5`$, and degree-10 SoS on $`H_6`$),
uniting all three regimes into $`L_r^+(H_k(N)) = \Omega_{r,k}(N)`$ for
every $`r \ge 1, k \ge \max(3, r + 1), N \in \mathbb{N}`$, while an
explicit pair-level $`(2, 3)`$ witness pinpoints $`L_3(H_3(N))`$ as the
exact first sub-diagonal obstruction. On intervals from above,
``` math
L_2(17)\le 40007124496144471/(5\cdot10^{15})\approx8.00142<17/2,
```
together with $`L_2(19)\le41311698349313621/(5\cdot10^{15})`$,
$`L_2(23)\le46363623121702599/(5\cdot10^{15})`$, and
$`L_2(H_3(N))/N<0.400`$ at $`N=28,29`$ (confining
$`\lim L_2(H_3(N))/N \in [0.1000, 0.3844]`$). On cyclic groups
$`\mathbb{Z}_p`$,
$`L_2(\mathbb{Z}_p)=\operatorname{cap}_3(\mathbb{Z}_p)`$ for every prime
$`5\le p\le37`$, the first prime integrality gap occurs at $`p=41`$
($`9<10.293788\le L_2(\mathbb{Z}_{41})\le10.848255`$), and order-3
Lasserre strictly separates from order-2 on $`\mathbb{Z}_{13}`$:
``` math
4 \le L_3^+(\mathbb{Z}_{13}) \le \frac{40001}{10000} < \frac{40859}{10000} \le L_2^+(\mathbb{Z}_{13}).
```
Numerically (Clarabel/cvxpy), $`L_2(n)=r_3(n)`$ to six decimals for
$`9\le n\le17`$.

*Status:* K + C + N. In Editions 8.0–12.0 (`v0.20.0`–`v0.24.0`),
zero-Mathlib Lean 4.35.0 seals the entire closed half-plane
$`k \ge \max(3, r + 1)`$ unconditionally and breaks strictly past the
universal $`N^{2/3}`$ degree-6 SoS barrier on ternary cap sets
$`H_3(\mathbb{F}_3^n)`$. Module `Lasserre2LinearBarrier.lean` proves
`lasserre2_linear_barrier_all_N` ($`N/16`$, sharpened to $`N/10`$ in
6-kernel `Lasserre2Sharp10.lean`); six-kernel
`HigherOrderLasserreBarrier.lean` (plus Palomar package
`lean/palomar_higher_lasserre/`) proves $`k \ge 2r`$ ($`2/7`$),
bounded-codegree $`k \ge r + 2`$, and exact $`\Theta(N)`$ pure-Bernoulli
sharpness at $`k = r + 1`$; six-kernel
`CriticalLasserreLinearBarrier.lean` (`4,470` declarations across all
six Lean kernels, plus standalone Palomar package
`lean/palomar_critical_lasserre/` with `3,200` declarations) crosses the
critical diagonal $`k = r + 1`$ for all $`r \ge 3`$, proves
`lasserre_halfplane_linear_blindness`, and proves
`subdiagonal_pair_unbounded_degree` (`[propext, Quot.sound]`); and
six-kernel `Lasserre3CapSetPoly`/`Aff`/`Barrier.lean` (`4,550`/`4,887`
declarations, plus standalone zero-import Palomar package
`lean/palomar_capset_l3/` with `4,603`/`4,942` declarations) proves
unconditionally for every $`n \in \mathbb{N}`$ that
$`L_3^+(H_3(\mathbb{F}_3^n)) \ge \frac{1}{698} N^{3/4}`$
($`\forall n \ge 0`$), $`\ge \frac{1}{13} N^{3/4}`$ and strictly
$`> N^{2/3}`$ ($`\forall n \ge 28`$) via 7-square centered Möbius
lifting and Affine-Dimension-5 Universality ($`442`$ symbolic orbits in
$`\mathbb{F}_3^5`$; base $`3^{3/4} \approx 2.2795`$ exceeding
$`N^{2/3}`$ and Lu’s $`2.2292^n`$ while remaining below
Ellenberg–Gijswijt’s $`2.756^n`$), corroborated by C++20 full dense
Cholesky SPD on $`M_3(\mu_{\mathrm{cap}}^{(3)})`$ ($`130 \times 130`$
sharp onset $`m=4`$ and $`3{,}304 \times 3{,}304`$ core
$`3{,}187 \times 3{,}187`$), Safe Rust, Zig `u256`, NASM x86-64 + C11,
and compiled Eshkol AD (`lab/v023_capset_sa_chain/`). Module
`Lasserre2Cert.lean` live kernel-checks $`L_2(8)`$, $`L_2(10)`$, and
$`L_2(N)<N/2`$ ($`\forall N\ge17`$), `Lasserre3CyclicSOS.lean`
kernel-proves `strict_L3_lt_L2_separation_Z13` (Safe Rust `i128` extends
to $`p=23,29`$), and standalone `lab/neon_spectral_sos/` certifies
cyclic primes $`5\le p\le 41`$ and interval $`L_2<0.400`$. *Open:*
lifting $`L_3(H_3(\mathbb{F}_3^n))`$ above Ellenberg–Gijswijt’s
$`2.756^n`$ (or certifying an upper bound), linear versus sublinear
scaling of $`L_3(H_3(N))`$ on $`[0, N)`$, and the exact limiting
constant of $`L_2(H_3(N))/N \in [0.1000, 0.3461]`$.

## 6.5 Constructions

**Proposition 5.15 (integer rounding in the leading Behrend
objective).** For $`N\ge2`$ and $`d>0`$ let $`g(d)=d\log 2+2\log N/d`$,
the leading log-loss of Behrend’s construction as a function of the
dimension, minimized at $`d^*=\sqrt{2\log N/\log 2}`$ with
$`g(d^*)=2\sqrt{2\log 2\,\log N}`$. For every real $`\delta`$ with
$`d^*+\delta>0`$,
``` math
g(d^*+\delta)-g(d^*)=\frac{\log 2\,\delta^2}{d^*+\delta}.
```
Hence rounding $`d^*`$ to the nearest integer
($`\lvert\delta\rvert\le1/2`$) costs at most
$`\log 2/(4(d^*-\tfrac12))\sim(\log 2)^{3/2}/(4\sqrt{2\log N})\to0`$ in
the exponent, a multiplicative factor tending to 1 within this
leading-term model. The coefficient $`(\log 2)^{3/2}/(4\sqrt{2})`$ is
approximately $`0.102014805`$. Secondary terms of the construction and
oscillations of the extremal function remain outside the scope of this
estimate.

*Formal scope (proof-checked).* Proved independently in two Mathlib Lean
4.33.1 modules: `grok-dossier/lean-ci/proofs/BehrendRounding.lean`
(`nearest_loss_small`, uniform threshold for any $`a\ge0`$ and
$`t>1/2`$) and `grok-dossier/lean-ci/proofs/GrokProp515.lean`
(`prop5_15_identity`, `prop5_15_nearest_bound`,
`prop5_15_asymptotic_ratio`, `prop5_15_exp_tendsto_one`, and
`prop5_15_coeff_bracket` proving
$`0.102014 < (\log 2)^{3/2}/(4\sqrt{2}) < 0.102015`$, directly for
$`a=\log 2`$ and $`t=d^*`$).

*Proof.* Using $`2\log N=d^{*2}\log 2`$:
$`g(d^*+\delta)-g(d^*)=\delta\log 2-\frac{2\log N\,\delta}{d^*(d^*+\delta)}=\delta\log 2\big(1-\frac{d^*}{d^*+\delta}\big)=\frac{\log 2\,\delta^2}{d^*+\delta}`$.
$`\square`$

*Status:* P + K (exact identity, kernel-proved in `BehrendRounding.lean`
and `GrokProp515.lean`), cross-checked numerically by the Grok seat
(`seats/grok-google-ai-findings.tsv` GR97) and by Neon’s Eshkol
automatic differentiation ($`0.1020148/\sqrt{\log N}`$, C35). *Source:*
Grok seat. It refutes a lead carried from an AI-generated transcript
into several atlas files (E07).

**Proposition 5.16 (opposite regime, $`N\le2k`$).** For integers
$`k\ge3`$ and $`1\le N\le2k`$: $`r_k(N)=N`$ if $`N<k`$; $`r_k(N)=N-1`$
if $`k\le N\le2k-2`$, or $`N=2k-1`$ with $`k`$ odd; $`r_k(N)=N-2`$ if
$`N=2k-1`$ with $`k`$ even, or $`N=2k`$.

*Proof.* If $`N<k`$, the whole interval is progression-free. If
$`k\le N\le2k-2`$, a $`k`$-AP with step $`d\ge2`$ needs
$`2(k-1)\le N-1`$, impossible, so the $`k`$-APs are the runs
$`[s,s+k-1]`$, $`1\le s\le N-k+1`$; all contain position $`k`$ (as
$`N-k+1\le k`$), so deleting it suffices and one deletion is necessary.
If $`N=2k-1`$ the $`k`$-APs are the $`k`$ runs, whose only common point
is $`k`$, and the single step-2 progression $`\{1,3,\dots,2k-1\}`$,
which contains $`k`$ if and only if $`k`$ is odd; for $`k`$ even,
deleting $`k`$ and $`1`$ suffices. At $`N=2k`$ the two disjoint
consecutive $`k`$-site blocks require at least two deletions. Removing
$`k,k+1`$ hits every consecutive $`k`$-site interval and both step-two
parity classes. A step of at least three requires a span of at least
$`3(k-1)>2k-1`$. Thus two deletions suffice. $`\square`$

*Status:* P + K unconditionally for every $`k\ge3`$ and $`1\le N\le2k`$
by two independent Lean formalizations:
`GrokStmt.prop5_16 : Stmt_Prop5_16`
(`grok-dossier/lean-ci/proofs/GrokProp516.lean`, Lean 4.33.1 + Mathlib,
directly for `FV142B.maxCard`) and `OppositeRegime.prop_5_16` +
`refutes_op01_even` (`lean/OppositeRegime.lean`, zero-Mathlib Lean
4.35.0, directly for `Erdos142Patched.r`, `leanchecker`-verified,
standard axioms only), alongside finite instances for $`k\le5`$
(`decide`, `grok-dossier/lean-core/GrokFinite.lean`) and the independent
`lab/astra_boundary/check.py` replay for $`3\le k\le50`$ and
$`1\le N\le2k`$. *Source:* OpenCode/canonical lane, corrected by Astra
(CHANGELOG 0.3.0). The earlier statement “$`r_k(N)=N-1`$ for all
$`k\ge\lceil(N+1)/2\rceil`$” (Grok ledger row OP01) is false at
$`N=2k-1`$, $`k`$ even (first case $`r_4(7)=5`$); see E19.

## 6.6 Saturation (the opposite problem)

**Theorem 5.17.** (a) Every inclusion-maximal 3-AP-free
$`A\subseteq[0,N)`$ satisfies
$`2N\le2\lvert A\rvert+3\lvert A\rvert(\lvert A\rvert-1)`$, and for
every $`N\ge1`$ there is a maximal one with $`\lvert A\rvert^2\le4N`$;
hence $`\sqrt{2N/3}\lesssim s_3(N)\le2\sqrt{N}`$, and
$`s_3(4^t)\le2^t`$. (b) Every maximal 4-AP-free $`A\subseteq[0,5^t)`$
has $`5^t\le\lvert A\rvert^2`$, and there is one of size $`3^t`$; more
generally, every inclusion-maximal $`k`$-AP-free set ($`k\ge 4`$)
satisfies $`N\le \lvert S\rvert^2`$ (separating $`k\ge 4`$ from
$`k=3`$’s $`2N\le 3\lvert S\rvert^2-\lvert S\rvert`$ by $`\sqrt{3/2}`$),
with exact LeanLRAT values $`s_4(1\text{--}22)`$, palindromic $`N=33`$,
and Zig + 30/30 CaDiCaL LRAT exact census $`s_4(1\text{--}46)`$
(`SaturationK4Exact.lean`). (c) For every $`k\ge 4`$, every
inclusion-maximal $`k`$-AP-free set $`A\subseteq[0,N)`$ satisfies the
additive-energy barrier
$`(N-\lvert A\rvert)^2\le k^2\lvert A\rvert\max(E_{1,1}(A), E_{2,1}(A))`$
(`SaturationEnergyGap.lean`), sharpened in `PrimeBaseSaturation.lean` to
the **uniform $`k`$-independent constant-16** incidence and energy
bounds $`N\le \lvert A\rvert+2T_{1,1}(A)+T_{1,2}(A)+T_{2,1}(A)`$ and
$`(N-\lvert A\rvert)^2\le 16\lvert A\rvert\max(E_{1,1}(A), E_{2,1}(A))`$
(strictly tighter for all $`k\ge 5`$, with a sharp $`k=3`$
counterexample $`\{0,3,6,9\}\subseteq[0,10)`$); prime-base constructions
satisfy $`s_k((k+1)^t)\le(k-1)^t`$ whenever $`k+1`$ is prime
(`prime_k_plus_one_saturation`, with explicit composite base-$`6`$
failure `neg_control_base6_k5_fails`), and for $`k=5`$ base $`43`$ beats
the $`4/5`$ exponent: $`s_5(43^t)\le 20^t\approx N^{0.796483}`$ since
$`20^5=3{,}200{,}000<3{,}418{,}801=43^4`$ (`PrimeBaseSaturation.lean`,
`[propext, Quot.sound]`).

*Status:* K by three independent Lean formalizations for (a)–(b): Neon’s
zero-Mathlib Lean 4.35.0 suite (`Base4Saturation`, `Base5Saturation4`,
`SaturationAsymptotics`, `SaturationK4Exact`) and two independent
Mathlib Lean 4.33.1 proofs (`GrokThm517`, `GrokSaturation`, closing
`T5.17` and `E21`), plus 5-kernel zero-Mathlib Lean 4.35.0
(`SaturationEnergyGap`, `PrimeBaseSaturation`,
`lab/prime_base_saturation/`) for (c). *Source:* (a) is Csajbók–Nagy
(Csajbók and Nagy 2025), Construction 4.12 and Theorem 4.13, formalized
from scratch by Neon; (b)–(c) are Neon/Antigravity (priority
unverified). Exact values: $`s_3(n)`$ for $`n\le65`$ and $`s_4(n)`$ for
$`n\le46`$ (Neon, Rust + Zig + 30/30 LRAT), independently re-proved by
MILP ($`s_3\le49`$, $`s_4\le39`$) with all 109 witnesses re-checked in
Eshkol (Grok, GR174).

**Finite saturation records (computer-assisted).** The Neon Rust
enumeration gives $`s_4(N)=13,14,14,15,15`$ in order for
$`45\le N\le49`$, followed by $`s_4(N)=16`$ for $`50\le N\le54`$. At
lengths 45 and 46, CaDiCaL independently returned UNSAT for maximal sets
of size at most 12 and 13, respectively. A separate SAT enumeration
counts the minimum-size maximal sets as labeled subsets of $`[N]`$ for
$`25\le N\le35`$. At $`N=25`$ the unique minimizer is
$`\{7,8,9,12,13,14,17,18,19\}`$. At $`N=33`$ it is
$`\{6,10,12,14,15,17,19,20,22,24,28\}`$. Positions start at one. Direct
enumeration checks that each displayed set avoids four-term progressions
and that adding any missing site creates one. At these two lengths,
blocking the displayed minimizer at the certified minimum size leaves an
unsatisfiable instance. Both drat-trim and CakeML accepted the
uniqueness proofs. [Witnesses, counts and proof
replays](https://github.com/0thernes/erdos-142-atlas/blob/1cff550431a9232aa400c4fa75fb1f9cbbd16e93/lab/saturation4_certificates/README.md)

## 6.7 Formal statements

**Theorem 5.18 (library bridge).** The OpenAI `APFree` predicate and the
Formal Conjectures (Firsching et al. 2026) `IsAPOfLengthFree` predicate
agree for every $`k\ge2`$ and differ at $`k=0`$ and $`k=1`$. *Status:* K
(Neon `FormalAudit.oai_eq_fc_of_ge_two`, zero axioms). *Source:* Neon.
The mathematics is trivial; the formal cross-library check is, as far as
we know, new.

**Proposition 5.19 (tautology).** The unconstrained statement “there
exists $`f\colon\mathbb{N}\to\mathbb{N}`$ with $`r_k(N)\sim f(N)`$” is
provable by $`f:=r_k`$. *Status:* K (Neon
`FormalAudit.tautology_exploit_unconstrained_asymptotic`). The loophole
was also flagged publicly by T. Bloom (X post of 28 November 2026,
verified by the Grok seat).

**Proposition 5.20 (rounding and relative error).** Replacing $`N`$ by
$`2^{\lfloor\log_2 N\rfloor}`$ can prevent relative error from tending
to zero. Just below successive powers of two, the ratio of the rounded
value to $`N`$ tends to $`1/2`$. Lean checks this obstruction in
`PatchedGrammarRefutation`. The general conjecture in
`lean/Erdos142Patched.lean` has one explicit `sorry`. Its specialization
at $`k=3`$ invokes that same theorem. Both declarations depend on
`sorryAx`.

## 6.8 Groups and games

**Proposition 5.21 (Heisenberg versus all eleven abelian groups of order
64).** Let $`\alpha_4(G)`$ be the maximum size of a subset of a finite
group $`G`$ with no four distinct terms $`a,ag,ag^2,ag^3`$. For every
finite group $`G`$ with no element of order $`3`$ (in particular every
finite $`2`$-group), $`\alpha_4(\mathbb{Z}_2\times G)=2\alpha_4(G)`$.
Across all eleven abelian groups of order $`64`$ (the partitions of
$`6`$), the exact maxima are: $`\mathbb{Z}_2^6`$: $`64`$;
$`\mathbb{Z}_2^4\times\mathbb{Z}_4`$: $`48`$;
$`\mathbb{Z}_2^3\times\mathbb{Z}_8`$: $`40`$;
$`\mathbb{Z}_2^2\times\mathbb{Z}_4^2`$: $`40`$;
$`(\mathbb{Z}/4\mathbb{Z})^3`$: $`36`$;
$`\mathbb{Z}_2^2\times\mathbb{Z}_{16}`$: $`32`$;
$`\mathbb{Z}_2\times\mathbb{Z}_4\times\mathbb{Z}_8`$: $`32`$;
$`(\mathbb{Z}/8\mathbb{Z})^2`$: $`28`$;
$`\mathbb{Z}_2\times\mathbb{Z}_{32}`$: $`26`$;
$`\mathbb{Z}_4\times\mathbb{Z}_{16}`$: $`26`$; and $`\mathbb{Z}_{64}`$:
$`24`$ (closing open issue `OI07`). The Heisenberg group $`H_4`$ has
$`\alpha_4(H_4)=32`$, squarely in the middle of the abelian spectrum
$`[24,64]`$. Notably, $`(\mathbb{Z}/8\mathbb{Z})^2`$ and
$`\mathbb{Z}_4\times\mathbb{Z}_{16}`$ share the exact same 4-AP count
($`1{,}632`$) yet have different optima ($`28`$ versus $`26`$). For odd
moduli a change of coordinates maps right-power progressions in $`H_m`$
to affine progressions, so the hypergraph cannot distinguish the
structures there; for $`m=5`$ the exact optimum is
$`\alpha_4(H_5)=m_3(\mathrm{AG}(3,5))=42`$ (closing Q13 and the
Edel–Landjev 2010 §4.1 affine 0-plane question self-contained:
`lean/HeisenbergH5.lean` proves the odd-coordinate bijection,
kernel-checks the 42-point cap, and proves the 155-plane double-counting
bound $`\sum_P (X_P-7)(X_P-9)=+606>0`$ forcing a plane of size at least
10 in any 43-point cap; exhaustive Rust rules out size 43 across all 12
$`\mathrm{AGL}(2,5)`$ 10-plane orbits in 128,978,013,388 nodes,
corroborated node-for-node by Rust and Go on 11-plane exhaustion in
`lab/heisenberg_h5/`).

*Status:* K + C. In Edition 6.0 (`v0.18.0`),
`lean/Order64AbelianComplete.lean` (with 8 shard modules
`Order64{TreeEngine,Data*,Verify*}`, `12/12` `leanchecker` DAG, zero
`sorry`, zero `native_decide`, standard axioms only, cross-checked by
**345/345 CaDiCaL 2.1.2 pure-RUP LRAT proofs** totaling `464,086` adds /
`0` RAT in `lab/order64_lrat/` and independent 4,786-step
`Order64_Z8xZ8_LRAT`) joins `Order64Abelian`, `Order64AbelianExt`,
`Order64LRAT`, `Exponent4GroupBound`, and `Z4RankObstruction` to prove
**all 11 of 11 exact order-64 abelian optima directly inside the Lean
4.35.0 kernel** (`all_eleven_order64_abelian_exact`, closing the final
three cases $`\mathbb{Z}_{64}=24`$, $`(\mathbb{Z}/8\mathbb{Z})^2=28`$,
and $`\mathbb{Z}_4\times\mathbb{Z}_{16}=26`$ in Lean), alongside the
infinite sharp dichotomy
$`\alpha_4((\mathbb{Z}/4\mathbb{Z})^n)\le 2^{n-1}(2^n+1)`$ if and only
if $`n\in\{1,2,3\}`$
($`120\le\alpha_4((\mathbb{Z}/4\mathbb{Z})^4)\le 135`$) and
self-contained $`\alpha_4(H_5)=m_3(\mathrm{AG}(3,5))=42`$
(`HeisenbergH5`, `H5AffineCap`, `lab/heisenberg_h5/`). Beyond abelian
groups, in Edition 7.0 (`v0.19.0`), 5-kernel
`lean/Order64CommutatorStaircase.lean` (112,319-step Binary-Totalizer
Lean LRAT across 23 shards) closes the **5-group Order-64 Commutator
Rigidity Staircase**
$`\alpha_4(\mathbb{Z}_4^3)=\alpha_4(H_4^{(2)})=\alpha_4(\mathbb{Z}_2\times Q_8\times\mathbb{Z}_4)=36 > \alpha_4(\mathrm{Twist}_2)=34 > \alpha_4(H_4)=32`$
directly inside Lean together with central-square decoupling
$`\alpha_4(Q_8\times Q_8)=28<32`$; and in Edition 10.0 (`v0.22.0`),
6-kernel `lean/Order64Exponent4Classification.lean` (+ $`O(\log n)`$
`BTree` tables `lean/Order64OrbitTables.lean`, `2,926` declarations
across all six Lean kernels including `nanoda_bin`, ZERO SAT/LRAT)
classifies **all $`102{,}942`$ valid central-$`N_8`$ exponent-4 order-64
groups** (of $`2^{18} = 262{,}144`$ cocycles) into $`16`$
pairwise-distinct $`\mathrm{GL}(3,2)`$-orbits: $`14`$ achieve
$`\alpha_4 = 36`$ (including $`4/4`$ rank-3 $`\lvert G'\rvert=8`$ orbits
`#13`–`#16`, **refuting** commutator-rank monotonicity via
`commutator_rank_nonmonotonicity_paradox`), exactly $`2`$ rank-2 orbits
(`#7` and `#11` $`\cong \mathrm{Twist}_2`$) achieve $`34`$, no
central-$`N_8`$ group achieves $`35`$ (`centralN8_no_35_gap` via the
`126/126` 3-or-4 Hyperplane Completion Lemma), and
`twist2_exact_34_pure_algebraic` re-proves
$`\alpha_4(\mathrm{Twist}_2)=34`$ purely algebraically without LRAT
(bit-for-bit corroborated by Safe Rust, Zig 0.17, NASM x86-64 + C11, and
C++20). Meanwhile `Extraspecial3APEscape`
($`\alpha_3(E_d^\pm)\ge\lvert G\rvert/2`$), `NonAbelianOrder16Atlas`
(all 14 groups of order 16), `NonAbelianInfiniteAP4`
($`\alpha_4(D_{2n})=2\alpha_4(\mathbb{Z}_n)`$ giving $`D_{64}=26`$, plus
$`Q_{4n}`$ giving $`Q_{64}=24`$, `[propext, Quot.sound]`), and
`NonAbelianOrder32Splitting` + Zig 0.17.0 (`51/51` order-32 groups,
`102` witnesses, `7` LRAT proofs in `lab/nonabelian_atlas/`) prove
`nonabelian_Q32_beats_all7_abelian32_on_3ap`
($`Q_{32}=8<9\le\alpha_3(A)`$), a $`2.0\times`$ quadruple 3-AP split
($`8<10<12<16`$), and Pauli $`2_-^{1+4}=18<20`$. *Reading:* both
“nilpotent is harder than abelian” and “larger commutator rank implies
smaller $`\alpha_4`$” are refuted at order 64 ($`H_4=32`$ lies inside
abelian $`[24,64]`$ and all four rank-3 central-$`N_8`$ orbits bounce
back to $`36`$), whereas at order 32 for 3-APs non-abelian $`Q_{32}=8`$
strictly beats every abelian group of order 32 ($`\ge 9`$).

**Proposition 5.22 (Maker–Breaker $`k`$-AP games for $`k=3,4,5`$ &
unconditional Avoider–Enforcer parity oscillations).** Maker, moving
first, can force a 3-AP in $`[N]`$ if and only if $`N\ge5`$; moving
second, if and only if $`N\ge10`$. For 4-APs, Maker wins moving first if
and only if $`N\ge13`$, and moving second (Breaker first) if and only if
$`N\ge17`$. For 5-APs, Maker wins moving first if and only if
$`N\ge28`$, while the Breaker-first threshold satisfies
$`31\le M_{\mathrm{BF}}(5)\le36`$. For strict Avoider–Enforcer $`k`$-AP
games, Step-2 parity monotonicity holds for all $`N,k`$, 3-AP play is
non-monotone at $`N\in\{5,6,7\}`$ and stabilizes from $`N=8`$, and **for
every $`N \in \mathbb{N}`$ unconditionally** 4-AP Enforcer wins
Avoider-first if and only if $`N \in \{11, 13\} \cup [15, \infty)`$ and
Enforcer-first if and only if $`N \in \{12, 14\} \cup [16, \infty)`$
(quadruple parity oscillation on $`10\le N\le 15`$ AF and
$`11\le N\le 16`$ EF). *Status:* K + C for all $`N\in\mathbb{N}`$ in
both 3-AP and 4-AP Maker–Breaker games (`MakerBreaker3AP`,
`MakerBreaker4AP`, `ErdosSelfridgeKAP`, `MakerBreakerKAPMaster`) and
5-AP Maker-first $`N\ge 28`$ (`MakerBreaker5APFinal` + dual C++20/Rust
for $`N\le27`$ and $`31\le M_{\mathrm{BF}}(5)\le36`$). For
Avoider–Enforcer, 5/6-kernel `lean/AvoiderEnforcerOscillation.lean` +
`lean/AvoiderEnforcerTheory.lean` (6-kernel `checkEnfDAGFrom_sound`) +
8-shard reflection-reduced DAG
`lean/AvoiderEnforcerK4Unconditional.lean` (`X0`–`X7` + `enforcer_rev`)
prove **100% unconditional all-$`N`$ classifications** for both $`k=3`$
and $`k=4`$ (`ae_k4_allN_unconditional`, zero external hypotheses,
independently replayed over all `31,729` internal nodes and `26,198`
pigeonhole leaf checks in Safe Rust). *Priority:* tiny exact game values
for $`k=3,4`$ Maker–Breaker are folklore-level; no published exact proof
for $`M_{\mathrm{MF}}(5)=28`$ or the unconditional $`k=4`$
Avoider–Enforcer classification was located.

# 7 Computational records

All values below are reproduced by commands in §9. “Single
implementation” marks a value checked by only one program.

## 7.1 Bounded-difference densities

Table 1: $`\beta_3(D)`$, exact unless an interval is shown. Decimals of
exact values are rounded to nearest; for an interval the lower end is
rounded down and the upper end up (checked by
`papers/suite/tools/check_numbers.py`). Sources:
`grok-dossier/beta_ladder/ladder.json` ($`D\le38`$),
`lab/astra_prefix_density/`, `lab/astra_prefix_crosscheck/cutoff39.md`
($`39`$–$`51`$), `lab/cutoff52-64/` + `lean/Cutoff52Plateau.lean`
($`52`$–$`64`$), and `lean/Cutoff65Plateau.lean` +
`lean/Cutoff69Plateau.lean` ($`65`$–$`84`$).

| $`D`$ | $`\beta_3(D)`$ | decimal | min. period | first source; replays |
|----|----|----|----|----|
| 1–2 | $`2/3`$ | 0.666667 | 3 | Raff–Zeilberger 2009; replayed (canonical lab, MCode, Neon, Grok) |
| 3 | $`1/2`$ | 0.500000 | 4 | Raff–Zeilberger 2009; replayed (canonical lab, MCode, Neon, Grok) |
| 4–8 | $`4/9`$ | 0.444444 | 9 | Raff–Zeilberger 2009; replayed (canonical lab, MCode, Neon, Grok) |
| 9 | $`2/5`$ | 0.400000 | 10 | Raff–Zeilberger 2009; replayed (canonical lab, MCode, Neon, Grok) |
| 10 | $`4/11`$ | 0.363636 | 11 | Raff–Zeilberger 2009; replayed (canonical lab, MCode, Neon, Grok) |
| 11 | $`1/3`$ | 0.333333 | 12 | Raff–Zeilberger 2009; replayed (canonical lab, MCode, Neon, Grok) |
| 12 | $`56/177`$ | 0.316384 | 177 | Raff–Zeilberger 2009; replayed (canonical lab, MCode, Neon, Grok) |
| 13–17 | $`6/19`$ | 0.315789 | 19 | Raff–Zeilberger 2009; replayed (canonical lab, MCode, Neon, Grok) |
| 18 | $`6/19`$ | 0.315789 | 19 | canonical lab + Neon (7,207,773 states); Grok replay |
| 19–26 | $`8/27`$ | 0.296296 | 27 | Neon 4 (2 Rust solvers), Astra C++ replay; Grok replay |
| 27 | $`2/7`$ | 0.285714 | 28 | Astra (strict prefix); Grok replay |
| 28 | $`8/29`$ | 0.275862 | 29 | Astra (strict prefix); Grok replay |
| 29–36 | $`10/37`$ | 0.270270 | 37 | Astra (strict prefix); Grok replay |
| 37–38 | $`10/39`$ | 0.256410 | 39 | Astra (strict prefix); Grok replay |
| 39–51 | $`3/13`$ | 0.230769 | 52 | Astra (closed 39–51); Neon $`4/17`$ interim |
| 52–64 | $`14/65`$ | 0.215385 | 65 | Neon 4 / Antigravity (Rust + Go + 5-kernel Lean `Cutoff52Plateau`, sharp intercept 466; superseded bracket $`[14/65,11/48]`$) |
| 65–68 | $`14/69`$ | 0.202899 | 69 | Neon 4 / Antigravity (tri-verified C++20/OMP/BMI2 ASM + Safe Rust + Zig `ReleaseSafe` + Lean `Cutoff65Plateau`, sharp intercept 530) |
| 69–84 | $`1/5`$ | 0.200000 | 85 | Neon 4 / Antigravity (tri-verified C++20/OMP/BMI2 ASM + Safe Rust + Zig `ReleaseSafe` + Lean `Cutoff69Plateau`, sharp intercept 39) |

The drop points ($`D=3,4,9,10,11,12,13,19,27,28,29,37,39,52,65,69`$) are
the only informative data for decay fits (16 points). The certificate
graph sizes grow from 3 histories at $`D=1`$ to 2,978,198 at $`D=37`$
(strict-prefix exploration), 236,797 compressed checkpoints /
208,813,335 raw 104-bit visits for $`D=52\text{--}64`$, and 5.88 billion
transitions / 83,218 leaves for $`D=69\text{--}84`$
(`Cutoff69Plateau.lean`).

**Exact finite lengths at cutoffs 19–26 (computer-assisted, CDXPL19).**
For every $`19\le D\le26`$ and integer $`q\ge0`$,

``` math
f_{3,D}(27q+14)=8(q+1).
```

Halbeisen and Halbeisen’s published eight-site support modulo 27 lies in
the first 14 positions of a period. Its repeated word attains the
displayed count. The cutoff-19 certificate gives
$`27f_{3,19}(n)\le8n+104`$. Substituting $`n=27q+14`$ gives the matching
upper bound throughout the cutoff range. Lean verifies the construction
and the equality assuming the displayed upper inequality. A separate C++
replay verifies that inequality. [Certificate, prior art and Lean
scope](https://github.com/0thernes/erdos-142-atlas/blob/1cff550431a9232aa400c4fa75fb1f9cbbd16e93/lab/neon_plateau_replay/README.md)

Table 2: $`\beta_k(D)`$ for $`k\ge4`$. Sources:
`neon4-dossier/CLAIMS.md` C17, C38, C39;
`grok-dossier/beta_ladder/k_ladder.json` (Grok replay of $`k=4`$,
$`4\le D\le21`$; $`k=5`$, $`D=5,6`$; $`k=6`$, $`D=4`$).

| $`k`$ | $`D`$ | $`\beta_k(D)`$ | note |
|----|----|----|----|
| 4 | 1, 2–3 | $`3/4`$, $`2/3`$ | Raff–Zeilberger; Neon replay |
| 4 | 4 | $`3/5`$ | Raff–Zeilberger; Neon, Grok replay |
| 4 | 5–6 | $`4/7`$ | Raff–Zeilberger; Neon, Grok replay |
| 4 | 7–8 | $`6/11`$ | Raff–Zeilberger; Neon, Grok replay |
| 4 | 9–10 | $`6/11`$ | Neon (new beyond RZ); Grok replay |
| 4 | 11 | $`27/56`$ | Neon; period 56, contains a 4-AP of step 12 (Roth escape); Grok replay |
| 4 | 12–13 | $`33/70`$ | Neon; period 140, step-14 4-AP (Roth escape); Grok replay (upper bound in C only) |
| 4 | 14–16 | $`8/17`$ | Neon; Grok replay |
| 4 | 17–21 | $`5/11`$ | Neon; Grok replay |
| 4 | 22 | $`16/39`$ | A period-78 word has 32 occupied sites. The all-length upper bound is $`39f_{4,22}(n)\le16n+236`$. [Periodic witness and Lean proof](https://github.com/0thernes/erdos-142-atlas/blob/1cff550431a9232aa400c4fa75fb1f9cbbd16e93/lab/cutoff22-lower/README.md) · [Upper certificate and independent replay](https://github.com/0thernes/erdos-142-atlas/blob/1cff550431a9232aa400c4fa75fb1f9cbbd16e93/lab/cutoff22-future/README.md) |
| 4 | 23–26 | $`11/27`$ | Neon’s period-27 word of weight 11 avoids every step through 26. The cutoff-23 certificate gives $`27f_{4,23}(n)\le11n+166`$ for every $`n`$. [Cutoff-23 certificate and plateau proof](https://github.com/0thernes/erdos-142-atlas/blob/1cff550431a9232aa400c4fa75fb1f9cbbd16e93/lab/cutoff23-26/README.md) |
| 4 | 27–34 | $`2/5`$ | Exact across all eight cutoffs: period-35 weight-14 lower witness (`Cutoff27Period35`) and dual Rust+Go upper certificate $`5f_{4,27}(n)\le 2n+32`$ (12,892 checkpoints, 2,364,977,034 raw 81-bit visits, sharp intercept 32; 5-kernel Lean `Cutoff27Plateau`). [Certificate and proof](https://github.com/0thernes/erdos-142-atlas/blob/1cff550431a9232aa400c4fa75fb1f9cbbd16e93/lab/cutoff27-34/README.md) |
| 5 | 5 | $`2/3`$ | Raff–Zeilberger; Grok replay |
| 5 | 6 | $`11/17`$ | MCode and Neon (period 34); Grok replay |
| 5 | 7–24 | $`16/25`$ | The finite upper inequality is $`25f_{5,D}(n)\le16n+96`$. A period-25 word attains the density through cutoff 24. The cyclic 16-point construction appears in Halbeisen and Halbeisen (2005). [Interval proof, evidence and prior art](https://github.com/0thernes/erdos-142-atlas/blob/1cff550431a9232aa400c4fa75fb1f9cbbd16e93/lab/atlas_review_20261130/k5-cutoff7.md) |
| 5 | 25–26 | $`[5/9,\,3/5]`$ | Period-27 lower witness and dual Rust+Go zero-checkpoint upper tree ($`5f_{5,25}(n)\le 3n+38`$, 179,812,211 exact visits, sharp intercept 38; 5-kernel Lean `Cutoff5_25`; tightened from earlier $`[5/9,5/8]`$). [Verification and Lean proof](https://github.com/0thernes/erdos-142-atlas/blob/1cff550431a9232aa400c4fa75fb1f9cbbd16e93/lab/cutoff5-25/README.md) |
| 6 | 1, 2–4 | $`5/6`$, $`4/5`$ | Raff–Zeilberger; Neon replay |
| 6 | 5, 6 | $`11/15`$, $`5/7`$ | Neon (`NW10B1`, period-30 hidden Roth escape at $`D=5`$) |
| 6 | 7, 8, 9, 10 | $`28/41`$, $`277/412`$, $`75/112`$, $`17/26`$ | Exact (`NW12B3`, `AGB03`): dual Zig 0.17.1 + Safe Rust (`127,664,576` total edges) plus 4-language ASM/C++20/Rust/Zig bit-exact cross-check on $`D=7,8`$ (`lab/hpc_cutoffs/`) + 5-kernel Lean `GeneralCompression` / `HigherCutoffsFrontier` / `CutoffFrontierExt` (proving minimal period $`\ge 412`$ for $`277/412`$ via coprimality); hyper-periodic Roth escapes ($`P=123,412,112,26`$). [Six-term frontier](https://github.com/0thernes/erdos-142-atlas/blob/1cff550431a9232aa400c4fa75fb1f9cbbd16e93/lab/zig_dflow_frontier/README.md) |
| 6 | 11 | $`[13/20,\,15/23]`$ | Sharp bracket (width $`1/460`$; period-60 Roth escape lower witness, dual Zig + Safe Rust upper; `NW12B3`). [Six-term frontier](https://github.com/0thernes/erdos-142-atlas/blob/1cff550431a9232aa400c4fa75fb1f9cbbd16e93/lab/zig_dflow_frontier/README.md) |

For every length $`n`$, the chosen period-78 rotation gives
$`16n\le39f_{4,22}(n)`$. The independent coordinate-based verifier
reconstructed 811,806,470 positive-prefix visits from 1,130,075
checkpoints and checked the upper inequality. A 20-point word of length
34 gives $`39\cdot20-16\cdot34=236`$, proving optimality of the additive
constant at this slope. Lean checks the periodic lower bound and the
implication from the all-word upper inequality to this exact density.
The finite upper computation remains computer-assisted. [Periodic
witness and Lean
proof](https://github.com/0thernes/erdos-142-atlas/blob/1cff550431a9232aa400c4fa75fb1f9cbbd16e93/lab/cutoff22-lower/README.md)
· [Upper certificate and independent
replay](https://github.com/0thernes/erdos-142-atlas/blob/1cff550431a9232aa400c4fa75fb1f9cbbd16e93/lab/cutoff22-future/README.md)

At cutoff 23 the limiting density drops by exactly $`1/351`$. For
$`23\le D\le26`$ the same upper certificate applies because every
admissible word at cutoff $`D`$ also meets the cutoff-23 constraints.
The periodic witness has 11 occupied residues in 27 positions and avoids
each of the 26 nonzero step residues. This gives the lower bound
simultaneously for all four cutoffs. [Cutoff-23 certificate and plateau
proof](https://github.com/0thernes/erdos-142-atlas/blob/1cff550431a9232aa400c4fa75fb1f9cbbd16e93/lab/cutoff23-26/README.md)

**Period 54 at four-term cutoff 27 (computer-assisted).** An 18-site
word attains the maximum for this specified period (`18/54 = 1/3`). Two
exhaustive searches excluded a 19-site word. The coset search tested
88,452 pairs of supports. The Lean theorem bounds each of the three
residue classes modulo three by seven occupied sites, giving the
separate upper bound of 21. The unrestricted cutoff density is now
closed at $`\beta_4(27\text{--}34)=2/5`$ (`lab/cutoff27-34/`,
`lean/Cutoff27Plateau.lean`). [Witness, searches and Lean
proof](https://github.com/0thernes/erdos-142-atlas/blob/1cff550431a9232aa400c4fa75fb1f9cbbd16e93/lab/cutoff27-period54/README.md)

The earlier cutoff-22 upper certificates gave successive slopes
$`7/16`$, $`13/31`$, $`18/43`$ and $`23/55`$. The length-34 word
attained their respective constants 82, 178, 248 and 318. The $`18/43`$
integer bound first improves the $`13/31`$ integer bound at $`n=65`$ and
is strictly smaller for every $`n\ge1325`$. The $`23/55`$ and $`18/43`$
affine bounds both equal 20 at $`n=34`$ and differ by $`(n-34)/2365`$,
with the earlier bound first in the subtraction. \[P2, §4\] gives the
replay of the earlier certificates.

## 7.2 Exact values of $`r_k`$ and counts

Table 3: exact values and counts, with the published range for
comparison.

| quantity | range in atlas | status | prior art |
|----|----|----|----|
| $`r_k(N)`$, finite | 312 DRAT proofs (Grok): $`k=3`$ to $`N=77`$, $`k=4`$ to 67, $`k=5`$ to 102, $`k=6`$ to 80; 110 Verified-LRAT proofs (`neon4-dossier/sat/`); default-CI Lean 4.35.0 exact tables $`r_3(0\text{--}49)`$ (`MaxCardBitFast48` + `GrokMaxCardBitFast49`), $`r_4(0\text{--}30)`$, $`r_5(0\text{--}28)`$, $`r_6(0\text{--}29)`$ + 22 LRAT-checked interval equalities (`LeanLRAT.lean`) | K + C (312 `cake_lpr` + 110 Verified-LRAT + Lean kernel, \[P2, §4\]) | values in A003002–A003005; the proofs are infrastructure |
| $`r_3(N)`$ | Opus C solver to 152 | R (not replayed past OEIS) | A003002 to 211 |
| $`r_3(212)`$ | $`\{43,44\}`$; 43-site model replayed (`model-replay.json`); HiGHS MILP 600 s and 2 December 2026 128-subproblem C&C run (`cnc-20261202/`, 0/128 cubes solved) both undecided on 44 | X | Ergezer 2026 reports the same interval |
| spot values | $`r_3(100)=27`$, $`r_3(150)=35`$, $`r_3(211)=43`$ | R (OEIS) | A003002 |
| $`I_3(N)`$ | to 52 (Neon), $`I_3(60)=14{,}052{,}658{,}778`$ | C | A051013 to 80 |
| maximum-set counts | to 108 (Opus) | C | A262347 to 140 |
| $`\operatorname{cap}_3(\mathbb{Z}_n)`$ | $`n\le60`$ and 177 (MCode); 53, 59, 61 (Grok) | C | A304884, all match |
| state identity | $`\#`$states of the $`\beta_3(D)`$ automaton $`=I_3(2D)`$, $`D\le19`$ | C (two implementations) | elementary bijection |

**A neighborhood of the Szekeres set in $`[365]`$ (computer-assisted).**
The 64 integers of the form $`1+\sum_{j=0}^{5} b_j 3^j`$, with
$`b_j\in\{0,1\}`$, contain no nonconstant three-term progression. Call
this set $`T`$. Any 65-site progression-free set in $`[365]`$ must meet
$`T`$ in at most 56 sites. Two independent searches exhaust all
704,494,193 ways to delete at most seven sites from $`T`$. Of the
65-site supports obtained by replacing the deleted sites, 4,893,284 pass
the test for progressions involving two retained sites and one
replacement. Each of these supports contains a progression involving at
least two replacements. Whether any 65-site set exists elsewhere in the
interval remains open in the atlas. [Search, witness and
scope](https://github.com/0thernes/erdos-142-atlas/blob/1cff550431a9232aa400c4fa75fb1f9cbbd16e93/lab/szekeres365-neighborhood/README.md)

## 7.3 Relaxation hierarchy on $`H_3(N)`$

Table 4. Per-site values (upper bounds on the limiting density of each
relaxation).

| relaxation | per-site limit | first $`N`$ below $`1/2`$ | evidence |
|----|----|----|----|
| basic LP ($`x_a+x_b+x_c\le2`$) | $`2/3`$ (constant point feasible) | never | elementary |
| $`\mathrm{SA}_1`$ | exactly $`4/7`$ for $`N\ge11`$ | never | Thm 5.10 |
| first PSD lift $`\mathrm{SA}_1^+`$ | exactly $`1/2`$ | never | Thm 5.11 |
| $`\mathrm{SA}_{R2}=U`$ | **exactly $`6/13`$** ($`\approx 0.461538`$; dual independent Lean proofs; finite $`N=26`$ $`0.47450945`$, $`N=40`$ $`0.471702065`$, TI-dual $`W=36`$ $`1137/2423\approx 0.469253`$) | 17 | Thm 5.13 (`SA2ExactLimit`, `SA2ExactSixThirteenths`, `SA2CertsKernel`, `SA2FullCerts`) |
| $`\mathrm{SA}_2(H_4), \mathrm{SA}_2(H_5)`$ | **exactly $`21/34`$** ($`\approx 0.617647`$) and **exactly $`52/73`$** ($`\approx 0.712329`$) | — | `RookFolnerSA.lean` (5-kernel Lean) |
| $`\mathrm{SA}_3(H_3)`$ | $`[8/21,\,8/19]`$ ($`\approx [0.380952,\,0.421053]`$, strictly below $`6/13`$) | $`\le 17`$ | `RookFolnerSA.lean` (5-kernel Lean) |
| $`\mathrm{SA}_t`$ ($`t\ge1`$) | $`\ge 2(t+1)/(t^2+3t+3)`$ (general $`k\ge3`$: $`\ge (k-1)/(t+k)`$) | never $`o(N)`$ | `SheraliAdamsBarrier.lean`, `SheraliAdamsHierarchyBarrier.lean` (5-kernel Lean) |
| Lasserre $`L_2`$ | $`\ge N^{-1/3}/2`$ ($`\forall N\ge 1000`$); $`\le 0.400`$ ($`N=28,29`$); cyclic $`L_2(\mathbb{Z}_p)=\operatorname{cap}_3(\mathbb{Z}_p)`$ ($`p\le 37`$), first gap at $`p=41`$ | 17 | Prop. 5.14$`^{a}`$ (`Lasserre2Cert`, `lab/neon_spectral_sos/`) |
| Lasserre $`L_3^+`$ versus $`L_2^+`$ | strict $`4\le L_3^+(\mathbb{Z}_{13})\le 40001/10000 < 40859/10000\le L_2^+(\mathbb{Z}_{13})`$ | — | `Lasserre3CyclicSOS.lean` (Lean) + Rust `i128` ($`p=23,29`$) |
| $`r_3(N)/N`$ | $`\to0`$ | 17 ($`8/17`$) | Roth |

$`^{a}`$ Lemma 5.12’s restriction argument applies to $`L_2`$ (principal
submatrices of a PSD matrix are PSD), so $`L_2`$ is subadditive and its
limit is at most $`L_2(23)/23`$.

Table 5. Second-round SA certificates (exact upper bounds; “per site” is
$`U(N)/N`$ rounded upward to six places, so each printed decimal is
itself an upper bound; all pass
`verify_sa_round2_certs.py --require-below-half`; CI runs both sets).

| $`N`$ | $`U(N)\le`$          | per site | producer                         |
|-------|----------------------|----------|----------------------------------|
| 16    | $`8000009/10^6`$     | 0.500001 | Neon                             |
| 17    | $`20715833/2500000`$ | 0.487432 | Neon; Grok ($`2071583/250000`$)  |
| 18    | $`43538257/5000000`$ | 0.483759 | Neon                             |
| 19    | $`22829073/2500000`$ | 0.480613 | Neon                             |
| 20    | $`95855759/10^7`$    | 0.479279 | Grok (Astra: $`1198211/125000`$) |
| 21    | $`100402677/10^7`$   | 0.478108 | Grok                             |
| 22    | $`13100797/1250000`$ | 0.476393 | Grok                             |
| 23    | $`109452849/10^7`$   | 0.475882 | Grok                             |
| 24    | $`57044927/5000000`$ | 0.475375 | Grok                             |
| 25    | $`118697327/10^7`$   | 0.474790 | Grok                             |
| 26    | $`123372457/10^7`$   | 0.474510 | Grok                             |

## 7.4 Saturation, log-concavity, groups and games

Saturation (Neon C07, C18, C22; Grok GR174): $`s_3(16)=4`$,
$`s_3(36)=8`$, $`s_3(4^t)=2^t`$ and $`s_3(4^t+1)=2^t+1`$ for $`t\le3`$;
$`s_4(5)=3`$, $`s_4(25)=9`$ with jumps at $`N=2,6,26`$; $`s_3`$ is
monotone on $`n\le65`$ and $`s_4`$ on $`n\le44`$.

Table 6. Top coefficients $`T(N,r-2),T(N,r-1),T(N,r)`$ of the 3-AP
independence polynomial, $`r=r_3(N)`$, and the ratio
$`\rho=T(N,r-1)^2/(T(N,r-2)T(N,r))`$; failure of log-concavity means
$`\rho<1`$. Rows $`N\le70`$ are in OEIS A334187 (Cariboni). Rows 70–86
were computed by two independent programs, the Grok C counter
`apfree_count` (`grok-dossier/tsotchke-lab/results/c_lc_*.out`) and
Neon’s OpenMP counter
(`neon4-dossier/tsotchke-bridge/results/tail_logconcavity_70_92_omp.csv`),
with exact agreement on all 17 rows; rows 58–69 were also computed by
two Neon C++ counters and 58–60, 70–75 by Astra; the failing rows 58,
59, 63, 64, 65 were recomputed in Eshkol
(`grok-dossier/tsotchke-lab/results/eshkol_top_coeffs.out`). Rows 87–100
and the jump point $`N=104`$ are independently verified digit-for-digit
across Zig 0.17.1 LTR bitshift (`lab/logconcavity_zig/lc_counter.zig`)
and Rust 1.94.1 `u128` bit-reversal
(`lab/neon_frontier_chain/logconcavity_rust.rs`,
`lab/neon_frontier_chain/results/logconcavity_rust_zig_87_104.csv`),
resolving OI24 and revealing a new failure at $`N=104`$. Commas group
digits in every cell.

| $`N`$ | $`r`$ | $`T(N,r-2)`$ | $`T(N,r-1)`$ | $`T(N,r)`$ | $`\rho`$ |          |
|-------|-------|--------------|--------------|------------|----------|----------|
| 58    | 19    | 34,226       | 187          | 2          | 0.5109   | **fail** |
| 59    | 19    | 85,112       | 500          | 4          | 0.7343   | **fail** |
| 60    | 19    | 200,848      | 1,535        | 6          | 1.9552   |          |
| 61    | 19    | 479,538      | 4,600        | 14         | 3.1518   |          |
| 62    | 19    | 1,076,266    | 13,024       | 48         | 3.2834   |          |
| 63    | 20    | 33,485       | 162          | 2          | 0.3919   | **fail** |
| 64    | 20    | 86,719       | 408          | 4          | 0.4799   | **fail** |
| 65    | 20    | 205,033      | 1,096        | 8          | 0.7323   | **fail** |
| 66    | 20    | 474,641      | 3,192        | 16         | 1.3417   |          |
| 67    | 20    | 1,160,483    | 9,938        | 28         | 3.0395   |          |
| 68    | 20    | 2,723,107    | 31,144       | 108        | 3.2981   |          |
| 69    | 20    | 5,841,940    | 77,972       | 319        | 3.2623   |          |
| 70    | 20    | 12,518,830   | 206,104      | 1,046      | 3.2440   |          |
| 71    | 21    | 499,592      | 3,122        | 4          | 4.8774   |          |
| 72    | 21    | 1,208,154    | 9,496        | 26         | 2.8707   |          |
| 73    | 21    | 2,943,046    | 27,077       | 82         | 3.0380   |          |
| 74    | 22    | 79,166       | 278          | 1          | 0.9762   | **fail** |
| 75    | 22    | 210,218      | 930          | 2          | 2.0572   |          |
| 76    | 22    | 616,649      | 4,270        | 13         | 2.2744   |          |
| 77    | 22    | 1,547,301    | 13,846       | 63         | 1.9667   |          |
| 78    | 22    | 3,606,370    | 37,832       | 188        | 2.1110   |          |
| 79    | 22    | 8,831,534    | 112,578      | 635        | 2.2599   |          |
| 80    | 22    | 20,544,097   | 319,372      | 2,148      | 2.3114   |          |
| 81    | 22    | 43,181,667   | 737,418      | 5,196      | 2.4236   |          |
| 82    | 23    | 1,878,828    | 14,856       | 10         | 11.7467  |          |
| 83    | 23    | 4,510,784    | 40,610       | 84         | 4.3525   |          |
| 84    | 24    | 110,811      | 416          | 1          | 1.5617   |          |
| 85    | 24    | 280,417      | 1,306        | 4          | 1.5206   |          |
| 86    | 24    | 693,489      | 3,292        | 7          | 2.2325   |          |
| 87    | 24    | 1,644,695    | 8,656        | 18         | 2.5309   |          |
| 88    | 24    | 4,130,982    | 27,106       | 58         | 3.0665   |          |
| 89    | 24    | 9,659,800    | 79,140       | 300        | 2.1612   |          |
| 90    | 24    | 22,143,581   | 218,566      | 893        | 2.4158   |          |
| 91    | 24    | 53,401,799   | 634,842      | 2,879      | 2.6214   |          |
| 92    | 25    | 1,786,292    | 9,476        | 14         | 3.5906   |          |
| 93    | 25    | 4,193,216    | 25,138       | 44         | 3.4250   |          |
| 94    | 25    | 11,883,556   | 113,907      | 420        | 2.5996   |          |
| 95    | 26    | 379,064      | 2,840        | 8          | 2.6597   |          |
| 96    | 26    | 986,577      | 8,714        | 38         | 2.0254   |          |
| 97    | 26    | 2,335,431    | 21,200       | 86         | 2.2377   |          |
| 98    | 26    | 5,586,923    | 51,980       | 185        | 2.6141   |          |
| 99    | 26    | 11,989,204   | 115,952      | 470        | 2.3860   |          |
| 100   | 27    | 306,224      | 1,378        | 2          | 3.1005   |          |
| 104   | 28    | 76,618       | 268          | 1          | 0.9374   | **fail** |

Across all indices, not just the top, the full polynomials for
$`N\le70`$ (from A334187) are log-concave except at the top index for
$`N=58,59,63,64,65`$ (Grok check of the OEIS b-file). Every failure lies
just after an increase of $`r_3`$ (now including the unique-extremizer
jump $`N=104`$, $`r_3(104)=28`$, $`268^2=71{,}824<76{,}618`$), whereas
increases at $`N=71`$, $`82`$, $`84`$, $`92`$, $`95`$ and $`100`$ are
followed by passes, so “failure after a step” is not a rule. The
plateaus $`r_3=24`$ ($`84\le N\le91`$) and $`r_3=26`$ ($`95\le N\le99`$)
pass throughout.

Table 7. Complete exact census of maximum 4-AP-free subsets (four
distinct right-progression terms) across all 11 abelian groups of order
64 (every partition of 6) and the Heisenberg control $`H_4`$ (Prop.
5.21; `lab/z64_control/order64_census.json`,
`lean/Order64AbelianComplete.lean` + 8 shards, `lab/order64_lrat/`
345/345 pure-RUP LRAT proofs, `lean/Exponent4GroupBound.lean`,
`lean/Z4RankObstruction.lean`, `lab/astra_heisenberg/`). **All 11 of 11
abelian optima** are exact two-sided Lean 4.35.0 kernel proofs
(`Order64AbelianComplete.all_eleven_order64_abelian_exact`, `12/12`
`leanchecker` DAG), alongside the infinite-dimensional sharp dichotomy
$`\alpha_4((\mathbb{Z}/4\mathbb{Z})^n)\le 2^{n-1}(2^n+1)`$ with equality
if and only if $`n\in\{1,2,3\}`$ (`Z4RankObstruction`), self-contained
$`\alpha_4(H_5)=m_3(\mathrm{AG}(3,5))=42`$ (`HeisenbergH5`,
`H5AffineCap`), infinite $`D_{2n}/Q_{4n}`$ 4-AP laws
(`NonAbelianInfiniteAP4`: $`D_{64}=26, Q_{64}=24`$), and the complete
51-group order-32 non-abelian atlas (`NonAbelianOrder32Splitting`:
$`Q_{32}=8<9\le\alpha_3(A)`$).

| group | 4-APs | max | status |
|----|---:|---:|----|
| $`\mathbb{Z}_2^6`$ | 0 | 64 | K (`Order64Abelian.exact_Z2_6`) |
| $`\mathbb{Z}_2^4\times\mathbb{Z}_4`$ | 256 | 48 | K (`Order64Abelian.exact_Z2_4xZ4`) + RUP($`\mathbb{Z}_4\le3`$) |
| $`\mathbb{Z}_2^3\times\mathbb{Z}_8`$ | 1,152 | 40 | K (`Order64Abelian.exact_Z2_3xZ8`) + RUP($`\mathbb{Z}_8\le5`$) |
| $`\mathbb{Z}_2^2\times\mathbb{Z}_4^2`$ | 384 | 40 | K (`Order64Abelian.exact_Z2_2xZ4_2`) + RUP($`\mathbb{Z}_4^2\le10`$) |
| $`(\mathbb{Z}/4\mathbb{Z})^3`$ | 448 | 36 | K (`Exponent4GroupBound.exact_Z4xZ4xZ4`, zero-search) + C (CaDiCaL SAT, Grok HiGHS) |
| $`\mathbb{Z}_2^2\times\mathbb{Z}_{16}`$ | 1,600 | 32 | K (`Order64Abelian.exact_Z2_2xZ16`) + RUP($`\mathbb{Z}_{16}\le8`$) |
| $`\mathbb{Z}_2\times\mathbb{Z}_4\times\mathbb{Z}_8`$ | 1,216 | 32 | K (`Order64LRAT.exact_Z2xZ4xZ8`, `Order64AbelianExt.exact_Z2xZ4xZ8`) + C (RUP, Grok HiGHS) |
| $`(\mathbb{Z}/8\mathbb{Z})^2`$ | 1,632 | 28 | K (`Order64AbelianComplete.exact_Z8xZ8`) + C (pure-RUP LRAT, Astra/independent C++20, Grok HiGHS) |
| $`\mathbb{Z}_2\times\mathbb{Z}_{32}`$ | 1,824 | 26 | K (`Order64LRAT.exact_Z2xZ32`, `Order64AbelianExt.exact_Z2xZ32`) + C (RUP($`\mathbb{Z}_{32}\le13`$)) |
| $`\mathbb{Z}_4\times\mathbb{Z}_{16}`$ | 1,632 | 26 | K (`Order64AbelianComplete.exact_Z4xZ16`) + C (pure-RUP LRAT, orthogonal C++20 parity splits) |
| $`\mathbb{Z}_{64}`$ | 1,936 | 24 | K (`Order64AbelianComplete.exact_Z64`) + C (pure-RUP LRAT, C++20 parity split + 78 $`\mathrm{AGL}(1,\mathbb{Z}_{32})`$ RUP) |
| $`H_4^{(2)}`$ (exp 4, $`G'=\mathbb{Z}_2`$) | 448 | 36 | K (`Order64CommutatorStaircase`, 5 kernels) |
| $`\mathbb{Z}_2\times Q_8\times\mathbb{Z}_4`$ (exp 4) | 448 | 36 | K (`Staircase64Q8Z4Z2`, 5 kernels) |
| $`\mathrm{Twist}_2`$ (exp 4, $`G'=\mathbb{Z}_2^2`$) | 448 | 34 | K (`Order64Twist2LRAT`, Binary-Totalizer Lean LRAT, 5 kernels) |
| $`H_4`$ (Heisenberg mod 4, exp 8) | 832 | 32 | K (`Order64H4LRAT`, Binary-Totalizer Lean LRAT, 5 kernels) + C (MCode/Astra/Grok) |
| $`Q_8\times Q_8`$ (decoupled square) | 480 | 28 | C (CaDiCaL LRAT + Zig/Safe Rust/C++20 3-lang replay; $`28<32`$) |

Table 8. Positional games (Neon C13, C24; Grok GR175 and GM01;
zero-Mathlib Lean 4.35.0 kernel proofs `lean/MakerBreaker3AP.lean`,
`lean/MakerBreaker4AP.lean`, `lean/ErdosSelfridgeKAP.lean`, and
`lean/MakerBreakerKAPMaster.lean` for all $`N\in\mathbb{N}`$,
`lean/MakerBreaker5APFinal.lean` for $`k=5`$ Maker-first $`N\ge28`$, and
0-axiom 3-AP Avoider–Enforcer parity paradox in
`lab/neon_spectral_sos/`).

| game | result | replay |
|----|----|----|
| Maker–Breaker 3-AP, Maker first | Maker wins if and only if $`N\ge5`$ | K (all $`N`$, `MakerBreaker3AP.maker_first_iff`) + Grok ($`N\le13`$) |
| Maker–Breaker 3-AP, Maker second | Maker wins if and only if $`N\ge10`$ | K (all $`N`$, `MakerBreaker3AP.breaker_first_iff`) + Grok ($`N\le13`$) |
| Maker–Breaker 4-AP, Maker first | Maker wins if and only if $`N\ge13`$ | K (dual Lean: `MakerBreaker4AP`, `MakerBreakerKAPMaster`) + C++20/Rust |
| Maker–Breaker 4-AP, Breaker first | Maker wins if and only if $`N\ge17`$ | K (dual Lean: `MakerBreaker4AP`, `MakerBreakerKAPMaster`) + C++20/Rust/Grok |
| Maker–Breaker 5-AP, Maker first | Maker wins if and only if $`N\ge28`$ | K ($`N\ge28`$, `MakerBreaker5APFinal.maker_wins_5ap_ge_28`) + C ($`N\le27`$, dual C++20/Rust) |
| Maker–Breaker 5-AP, Breaker first | $`31\le M_{\mathrm{BF}}(5)\le37`$ | C (dual C++20/Rust: $`N=30`$ Breaker, $`N=37`$ Maker) |
| Avoider–Enforcer 3-AP | Enforcer wins AF if and only if $`N=5`$ or $`N\ge7`$ (EF if and only if $`N=6`$ or $`N\ge8`$) | K (all $`N`$, `AvoiderEnforcerOscillation` + 0-axiom `lab/neon_spectral_sos/`) |
| Avoider–Enforcer 4-AP | Enforcer wins AF if and only if $`N \in \{11, 13\} \cup [15, \infty)`$ (EF if and only if $`N \in \{12, 14\} \cup [16, \infty)`$) | K (unconditional all $`N`$, `AvoiderEnforcerK4Unconditional`, 8 shards) + Safe Rust (`31,729` nodes) |

At `v0.24.0`, the zero-Mathlib Lean 4.35.0 proved tier spans `342` files
(`474` tracked `.lean` files total), `134` default CI targets (`218`
`lean_lib` targets), `6,300` proved-tier theorems with `0` `sorry`, and
`524` axiom-audited root theorems (`411 + 39` in `VerifyFiniteAxioms`
and `VerifyStaircaseAxioms`, plus `10 + 34 + 30` in
`VerifyLinearL2Axioms`, `VerifyHigherLasserreAxioms`, and
`VerifyV022Axioms`) strictly within
`[propext, Classical.choice, Quot.sound]` (expanding the initial
`v0.4.0` Neon 40-declaration baseline where all 40 passed and 29 were
independent of `Classical.choice`). The patched formulation has one open
assumption, shared by the general theorem and its three-term
specialization. Astra’s odd-modulus coordinate change has seven checked
declarations. Section 11 gives the source-wide counts at this volume’s
build revision.

**Cyclic coset correction (MC29).** In the order-64 Heisenberg group,
four consecutive powers of $`(1,1,0)`$ obey every four-term cyclic coset
cardinality bound. Five consecutive powers obey every five-term bound.
Each set is itself a forbidden progression. Lean proves both
counterexamples for every coset. At modulus five any four sites on a
five-point line are consecutive after a shift. This makes cardinality
sufficient on those lines for four and five terms. The independent
five-term optimum on the order-64 group is 48. The proofs are in
`lab/astra_heisenberg/CosetCounterexample.lean`, `CosetRelaxation.lean`
and `FiveTerm.lean` in the same directory.

# 8 Novelty assessment

Following pass 4 of the playbook’s review protocol (“assume it is
already known, then try to find it”), every result is classified as
**new as far as we can tell** (a logged search found nothing), **new
only as computation or formalization** (the mathematics or the values
are known; the certificate, extension or Lean proof is ours), **known /
rediscovered**, or **unclear** (search too short). The searches covered
OEIS (A003002–A003005, A051013, A262347, A304884, A334187), the
Raff–Zeilberger tables, arXiv full-text search and Google Scholar-style
web search, erdosproblems.com/142 and its forum, and the reference lists
of the papers cited in §2, on 29–30 November 2026. They were not
exhaustive; MathSciNet and zbMATH were **not** searched (no access).

| result | class | prior-art evidence |
|----|----|----|
| $`\beta_3(D)=8/27`$, $`19\le D\le26`$; drop at 19 | new as far as we can tell | RZ 2009 v2 stops at $`D=17`$; no later table found |
| exact $`\beta_3(D)`$, $`27\le D\le84`$ (closing $`52\text{--}64`$ at $`14/65`$, $`65\text{--}68`$ at $`14/69`$, $`69\text{--}84`$ at $`1/5`$) | new as far as we can tell | as above; **67 exact entries beyond RZ** ($`18\le D\le84`$) |
| $`\beta_3(18)=6/19`$ | elementary extension and independent replay; no priority claim | Raff–Zeilberger give $`\beta_3(17)=6/19`$ (Raff and Zeilberger 2009). Monotonicity and the cyclic six-of-19 witness in Proposition 5.7 give the next equality. |
| $`\beta_4(D)`$ exact for $`9\le D\le34`$, including $`16/39`$ at 22, $`11/27`$ at 23–26, $`2/5`$ at 27–34, and escapes at 11–13 | 26 exact parameter entries beyond the printed table, priority unverified | Raff–Zeilberger’s printed table stops at $`D=8`$ |
| $`\beta_5(6)=11/17`$, $`\beta_5(7\text{--}24)=16/25`$, and $`5/9\le\beta_5(25\text{--}26)\le 3/5`$ | 19 exact entries + tightened bracket, priority unverified | RZ stops at $`D=5`$; Halbeisen–Halbeisen 2005 gave the cyclic witnesses at periods 25 and 27 |
| $`\beta_6(6\text{--}10)`$ exact ($`5/7, 28/41, 277/412, 75/112, 17/26`$), Lean proof + Roth-escape gap for RZ’s $`\beta_6(5)=11/15`$, cyclic ceiling $`\sup_{P\ge8}\operatorname{cap}_6(\mathbb{Z}_P)/P\le 2/3`$, and $`13/20\le\beta_6(11)\le 15/23`$ | 5 new exact entries + Roth escapes & constructive ceiling, priority unverified | RZ prints through $`D=5`$ ($`22/30=11/15`$); total **117 additional exact $`(k,D)`$ entries** beyond RZ 2009 |
| $`\beta_3(13\text{--}17)`$, $`\beta_4(7\text{--}8)`$, $`\beta_6(1\text{--}4)`$ | **known** | RZ 2009 (E01) |
| $`\mathrm{SA}_1=4N/7`$ for $`N\ge11`$ | new as far as we can tell | Dash 2001 (thesis, as cited in `lab/astra_sa_blocks/`; not re-read) gives only an $`N/2`$ barrier for another hierarchy |
| PSD onset at 15 | new as far as we can tell | Burer–Vandenbussche 2006: numerics only |
| $`U(N)<N/2`$ if and only if $`N\ge17`$; **exact zero-gap $`\lim U(N)/N = 6/13`$** (two independent Lean proofs); Rook-Placement SA ($`\mathrm{SA}_2(H_4)\to 21/34`$, $`\mathrm{SA}_2(H_5)\to 52/73`$, strict $`\mathrm{SA}_3(H_3)\in[8/21, 8/19]<6/13`$); all-round $`\mathrm{SA}_t(H_3(N))\ge\frac{2(t+1)}{t^2+3t+3}N`$ | new as far as we can tell | no prior exact 2D multiplicative Følner limits or Rook-Placement SA hierarchy theorems on $`H_k(N)`$ found |
| SoS / Lasserre frontier: strict $`L_3^+(\mathbb{Z}_{13})<L_2^+(\mathbb{Z}_{13})`$ (`Lasserre3CyclicSOS`, Rust to $`p=23,29`$), unconditional $`L_2(H_3(N))\ge N^{2/3}/2`$, cyclic $`p=41`$ prime gap, interval $`L_2<0.400`$ (`lab/neon_spectral_sos/`) | new as far as we can tell (priority unverified) | not searched beyond arXiv; `L_2(n)=r_3(n)` for $`9\le n\le17`$ stays unclear |
| Theorem 5.3 (sandwich) | unclear, likely folklore | elementary |
| Theorem 5.4 (certificate inequality) | new as a bookkeeping device | — |
| Theorem 5.5 (no power law) | unclear, likely folklore | two-line consequence of standard bounds |
| Prop. 5.8 and Cor. 5.9, including the fixed-index upper-density consequence from published bounds | derived, worldwide priority unverified | the Kelley–Meka and O’Bryant estimates suffice at $`j\le4096`$ [Analytic inputs, proof and Lean statement](https://github.com/0thernes/erdos-142-atlas/blob/1cff550431a9232aa400c4fa75fb1f9cbbd16e93/lab/fixed_index_density/README.md) |
| Prop. 5.15 (rounding identity) | no priority claim | rules out a nonvanishing rounding penalty for the leading objective only |
| Prop. 5.16 (opposite regime) | unclear, likely folklore | elementary |
| Thm 5.17(a) $`s_3=\Theta(\sqrt{N})`$ | **known** (Csajbók–Nagy 2025); Lean formalization new | E05 |
| Thm 5.17(b)–(c) $`k=4`$ base-5 sandwich, $`k\ge 4`$ energy gap (`SaturationEnergyGap`), & prime-base sub-$`N^{4/5}`$ $`s_5(43^t)\le 20^t`$ (`PrimeBaseSaturation`) | priority unverified | short search only; no prior $`k=5`$ sub-$`N^{4/5}`$ saturation construction found |
| Thm 5.18 (library bridge) | new as formalization; math trivial | — |
| Prop. 5.19 (tautology) | known (flagged publicly by Bloom) | X post 28 November 2026 |
| Prop. 5.21 (all **11/11 order-64 abelian Lean** + 345 pure-RUP LRAT, $`H_4=32`$, infinite $`(\mathbb{Z}/4\mathbb{Z})^n`$ / $`D_{2n}`$ / $`Q_{4n}`$ laws, self-contained $`\alpha_4(H_5)=42`$, extraspecial 2-groups, order-16 & **51-group order-32 non-abelian atlas** $`Q_{32}=8<9`$) | priority unverified (algebraic dichotomies, $`H_5=42`$, & order-32 non-abelian splitting new as far as we can tell) | $`(\mathbb{Z}/4\mathbb{Z})^3=36`$ is published (Elsholtz–Pach); Edel–Landjev 2010 §4.1 left the affine 0-plane question on $`\mathrm{AG}(3,5)`$ open; 11/11 Lean formalization, $`D_{2n}/Q_{4n}`$ laws, and order-32 non-abelian splitting were not found in prior tables |
| Prop. 5.22 (MB thresholds: $`k=3`$ `5/10`, $`k=4`$ `13/17` all-$`N`$ Lean, $`k=5`$ exact $`M_{\mathrm{MF}}(5)=28`$ + $`31\le M_{\mathrm{BF}}(5)\le37`$) | $`k=3,4`$ folklore-level; all-$`N`$ Lean formalizations and $`k=5`$ exact $`28`$ new as far as we can tell | no prior exact $`M_{\mathrm{MF}}(5)=28`$ or Lean 4 Maker–Breaker $`k`$-AP proofs found |
| top-coefficient log-concavity failures, $`N\le70`$ | **data known** | derivable from A334187 rows $`\le70`$ (E16); the observation itself was not found stated |
| rows $`71\le N\le100`$ (OI24 closed) + new top-coefficient failure at $`N=104`$ ($`\rho=0.9374`$) | new only as computation | beyond A334187; triple/quadruple verified across C++20, Zig 0.17, Rust 1.94 |
| $`I_3(N)`$ to 60, $`\operatorname{cap}_3(\mathbb{Z}_n)`$, max-set counts, $`r_3(N)`$ | **known** | A051013, A304884, A262347, A003002 (E02–E04) |
| $`r_3(212)\in\{43,44\}`$ | **known** | Ergezer 2026 |
| Behrend versus Salem–Spencer crossover at $`N=27^{11}`$ | new only as computation | elementary once set up |
| 312 DRAT proofs for finite $`r_k`$ | new only as infrastructure | values known |

**Summary.** The documented contributions are finite exact values in a
bounded-difference model, certificates for specified relaxations, and
formal-methods infrastructure. These do not establish an asymptotic
equivalent for the unrestricted problem. Where the search was
incomplete, priority remains unverified.

# 9 Errata

This section lists every error we know of in the literature as used by
the atlas, in the atlas’s own files, and in the Grok seat’s earlier
output. “Open” means the text is still wrong in the file named; owner
lanes fix their own files (the atlas’s merge rule forbids overwriting
another seat’s files), and handoffs are recorded in
`seats/grok-corrections-for-google-ai-lane.md` and `seats/MERGE_LOG.md`.
Line numbers refer to commit `3649ea1`.

## 9.1 Errors about the literature (made in AI-generated sources and corrected in the atlas)

| id | wrong claim | correct statement | evidence |
|----|----|----|----|
| L-1 | “\#142 is solved” (AI transcript) | open; registry, 30 November 2026 | erdosproblems.com/142 |
| L-2 | “Kushal” Raghavan | Rushil Raghavan | arXiv 2603.27045 |
| L-3 | Rankin exponent for $`k=4`$ is $`1/3`$ | $`1/\lceil\log_2 4\rceil=1/2`$ | (O’Bryant 2011) |
| L-4 | Behrend/EHPS crossover at $`4.7\times10^{22}`$ | mixes base-2 constants into natural-log formulas; exact integer crossover with Salem–Spencer is $`27^{11}=5{,}559{,}060{,}566{,}555{,}523`$ | Neon C14, BOUND_ZOO NTB11 |
| L-5 | $`r_3(100)=30`$; a “SAT wall” near 100–150 | $`r_3(100)=27`$; $`r_3(150)=35`$ known | A003002 |
| L-6 | EHPS use a Gaussian tilt and annuli | EHPS use a random torus embedding and a two-dimensional block of area $`\to7/24`$ | (Elsholtz et al. 2024) |
| L-7 | nonvanishing penalty from rounding the leading Behrend objective | false for that objective (Prop. 5.15) | GR97 |
| L-8 | Sanders’ bound has $`(\log\log N)^5`$ | $`(\log\log N)^6`$ (Sanders 2011) | GR04; fixed (B006R) |
| L-9 | “the order of magnitude is unknown” is a myth | it is true and is the open problem | E06 |
| L-10 | Grokipedia: MB 3-AP threshold 12 | Maker-first 5, Maker-second 10 (Prop. 5.22) | GM01 |

## 9.2 Consolidated atlas errata E01–E15 (status re-checked for this edition)

| id | file(s) | error | status at this edition |
|----|----|----|----|
| E01 | D11, B043, MCB01–03, MC06, Neon C17 | priority claimed for $`\beta_3(13\text{--}17)`$, $`\beta_4(7\text{--}8)`$, $`\beta_6(1\text{--}4)`$, which are in RZ 2009 | **fixed** (GR119) |
| E02 | B045, Neon C20 | $`I_3`$ “extended to 52” lies inside A051013 (to 80) | **fixed** (GR120) |
| E03 | MCB05, MC02, GR106 | $`\operatorname{cap}_3(\mathbb{Z}_n)`$ values are in A304884 | **fixed** (GR121) |
| E04 | B047 | “counts extend A262347 to 108”; A262347 reaches 140 | **fixed** (GR122) |
| E05 | Neon C18 | Csajbók–Nagy’s theorem labeled a new resolution | **fixed** (C18 relabeled (E), credited) |
| E06 | MYTHS M20 | “order of magnitude unknown” called a myth | **fixed** (M20 now TRUE) |
| E07 | nonvanishing nearest-integer penalty carried as a lead | excluded for the leading objective only | **partly fixed**: ATLAS.md:138 and FIDELITY.md rows fixed; `google-ai-search/IDEAS.md:135` still lists the ripple as an added lead; DIGEST.md:24 and `white-paper/ERDOS_142_ATLAS.md:1670` keep a ripple experiment (acceptable as a check if labeled) |
| E08 | IDEAS A5, DIGEST, white paper | Gaussian tilt/annuli attributed to EHPS | **partly fixed**: A5 is labeled speculation; white-paper:1672 still lists the search without the disclaimer |
| E09 | DIGEST, white paper | GA rows cited before they existed | **fixed** (0c0638d) |
| E10 | ATLAS:136, EXPERIMENTS:41, :75 | “EHPS 2.219010” | **partly fixed (Lean-proved)**: ATLAS:298 and EXPERIMENTS:41 correct; `grok-dossier/lean-ci/proofs/GrokConstants.lean` kernel-proves the strict separation $`2.2190 < c_{\text{555tery}} < 2.2191 < 2.2200 < c_{\text{EHPS}} < 2.2201`$ (`erratum_E10_separation`); `lab/EXPERIMENTS_2026-11-30.md:75` still says “below EHPS 2.219” |
| E11 | FIDELITY row 22 | Bloom’s X post “not independently verified” | **partly fixed**: the verdict column says verified, but the same row still ends “Not independently verified here” |
| E12 | BOUND_ZOO NTB11 | wrong integer for $`27^{11}`$ | **fixed** (BOUND_ZOO.csv:88 now prints 5,559,060,566,555,523) |
| E13 | EXPERIMENTS E2 | twin sets allow $`A=B`$ | **fixed** (disjoint version now treated) |
| E14 | FIDELITY row 14 | 11 values for 17 $`N`$ | **fixed** (full list given) |
| E15 | ATLAS, HYPOTHESES | Salem–Spencer “two limits” | **fixed** (limit-point set $`[1,2^{\log_3 2}]`$ in ATLAS:352, :475, HYPOTHESES:31, :110) |

Net: 11 of 15 fixed, 4 partly fixed, none wholly open (E07, E08, E10,
E11 have residual sentences).

## 9.3 New errata found while preparing this edition

| id | file(s) | error | correction | status |
|----|----|----|----|----|
| E16 | Grok ledger GL05, formerly RV05 (“no source found for the coefficient triangle beyond small n”); GR173 (no A334187 citation) | top-coefficient log-concavity data treated as unpublished | OEIS A334187 has every row $`n\le70`$, so the failures at 58, 59, 63, 64, 65 can be read off it (Grok check of the b-file). Astra had already cited A334187 (`33f77fc`). The new data begin at 71 | fixed here; register row GR181 |
| E17 | `seats/grok-tsotchke-findings.tsv` at `3649ea1` | the Grok seat’s last push changed its seat table without regenerating `FINDINGS.tsv`, so CI’s “Register fixed point” step fails on main (GR171, GR173, GR174 differ) | regenerate tables and manifests | **fixed** in the v0.3.6 commits |
| E18 | `scripts/make_standard_docs.py:25` → `CLAIMS.md` | ledger header hard-codes “Version: 0.1.0” while `VERSION` is 0.3.5 | read `VERSION` | fixed in v0.3.6 (minimal edit, MERGE_LOG) |
| E19 | `lab/EXPERIMENTS_2026-11-30.md:9` (Codex lane), copied into Grok ledger OP01 | “$`r_k(N)=N-1`$ for all $`k\ge\lceil(N+1)/2\rceil`$” | false at $`N=2k-1`$, $`k`$ even: $`r_4(7)=5`$ (the 4-APs of $`[7]`$ have no common element); Prop. 5.16 | **partly fixed**: ATLAS.md:140 corrected 2026-12-01; EXPERIMENTS:9 still states it; Grok OP01 corrected in v0.3.6 |
| E20 | `seats/grok-state-of-atlas.md` E12 | the erratum text quotes the same integer twice and so does not show the error it reports | the original wrong value is not recoverable from the fixed row; E12 is fixed regardless | noted here |
| E21 | Neon C18 text | “$`s_3(N)\le4\sqrt{N}`$” | the Lean theorem proves $`\lvert A\rvert^2\le4N`$, that is, $`s_3(N)\le2\sqrt{N}`$ (C18 understates; nothing false); kernel-proved in `GrokThm517.lean` and `GrokSaturation.lean` | **proved** (Lean) + handoff to Neon |
| E22 | MC25 reading | “nilpotent harder than abelian” | control-dependent at order 64: $`(\mathbb{Z}/8\mathbb{Z})^2`$ (28) is harder than $`H_4`$ (32), $`(\mathbb{Z}/4\mathbb{Z})^3`$ (36) easier | GR178; handoff to MCode |
| E23 | `grok-dossier/README.md` | “no existing file was edited, nothing was pushed” | stale since round 4 | fixed in v0.3.6 |
| E24 | GR171 at `cdf8835` | $`109452849/230000000`$ rounded *down* to 0.47588195 | round upward (AGRD1); current bound $`0.47450945`$ (v0.4.0) | fixed in Grok files; Astra’s copy of the old decimal remains (handoff) |
| E25 | earlier drafts of this paper (Kelley–Meka) | a guessed FOCS DOI resolved to an unrelated paper during reference checking for this edition | correct DOI 10.1109/FOCS57990.2023.00059 (Crossref) | caught before publication; recorded as a near miss |
| E26 | ATLAS.md:17, FRONTIER.md:23, earlier drafts of Prop. 5.8 (this seat) | Bloom–Sisask’s $`1/9`$ (arXiv 2309.02353) treated as refereed | the note is an arXiv preprint with no journal record (authors’ pages; Crossref); the refereed frontier is Kelley–Meka $`1/12`$; Cor. 5.9 with refereed inputs only needs $`m\ge4097`$ | fixed here; handoff to atlas owners |
| E27 | ATLAS.md:136 | “5/41 … announced before the 1/9 paper … needs a primary source” | the primary source is the $`1/9`$ note itself: its remark after Lemma 6 says a more elaborate version gives $`5/41`$ | handoff |
| E28 | `AGENTS.md:128`, `README.md:173`, `INDEX.md:16`, `SECURITY.md:15`, register row C13, Neon paper | OEIS data called “CC-BY-NC 4.0” | the OEIS End-User License Agreement says CC BY-SA 4.0 (oeis.org wiki, fetched 30 November 2026) | handoff (GR199) |
| E29 | `scripts/update_wp_builder.py:31`, `white-paper/ERDOS_142_ATLAS.md` (SA hierarchy line) | “limiting density at most 0.480612”: $`22829073/47500000=0.48061206\ldots`$ rounded *down* and stated as an upper bound | 0.480613 if rounded; superseded by $`0.47478931`$ | handoff (GR199) |
| E30 | `repo.yaml`, written from `scripts/audit_build_standard.py` | A02 “no badge ribbon”, A21 “no ADR directory”; B02 n/a | both exist; B02 has pins and, since v0.3.7, a hash lockfile | fixed at v0.4.0 (OI02) |
| E31 | `scripts/redact_akia_literal.py` | redaction script: its old and new strings are identical and its root is `scripts/` | a no-op; the tree was already clean (A24 passes) | fixed at v0.4.0 (OI28) |
| E32 | register row WAVE7 | tail run said to cover $`N=70\text{--}90`$ | committed output covers $`70\text{--}92`$ | handoff (OI30) |
| E33 | `grok-dossier/lean-ci/proofs/GrokU.lean:51` | `GrokU.feasible` restricted pair-lifted `ap2Val` inequalities to intra-AP pairs $`\{u,v\}\subseteq\{a,b,c\}`$ rather than all pairs $`u<v<N`$, forcing $`U(N)\ge 4N/7`$ for all $`N`$ on `GrokU.U` (so $`U(17)<17/2`$ fails for `GrokU.U`) | kernel-proved barrier (`grokU_four_sevenths_barrier`) and repaired full LP `GrokU.UFull` with sound dual verifier, live $`U_{\mathrm{full}}(10)\le 137/27<40/7\le U(10)`$, Fekete limit, and block induction in `GrokThm513.lean` | **fixed** at v0.9.0 (OP34) |
| E34 | `lean/SA2DualSoundness.lean` (`SA2Feasible`) | `SA2Feasible` omitted degree-3 pair-lifted `ap2` inequalities, admitting $`(D=7, y_1=4, y_2=2, y_3=0)`$ for every $`N`$ so `CertifiedSA2Blocks SA2Upper` is refuted (zero-Mathlib analog of E33) | 5-kernel proved and repaired via `SAHierarchyBlindness.SA2FullFeasible` (exact symmetric round-2 optimum $`6/13`$, zero `Classical.choice`) alongside `SheraliAdamsBarrier.lean` | **fixed** at v0.14.0 (`NW12F1`) |

## 9.4 Errata to edition 2.0 of this paper

| id | where | error | correction in 2.1 |
|----|----|----|----|
| P-1 | claims ledger row 16 | tagged “C (three counters)” and “71–86 new”, although rows 76–86 then had one implementation and no priority search beyond A334187 | two independent counters for 70–86 (Grok C, Neon OpenMP; 17 of 17 rows agree), one for 87–92; “priority unverified” |
| P-2 | Table 5, per-site column, $`N=17,18,19,24,25`$ | decimals of upper bounds rounded to nearest, so five printed values were slightly *below* the certified bound (same class as E24) | rounded upward; caption states the rule |
| P-3 | §9, box jobs | $`N=85`$ reported as not done | done; passes (Table 6) |

## 9.5 Errata to edition 2.1 of this paper

| id | where | error | correction in 3.0 |
|----|----|----|----|
| P-4 | §12, data availability | license stated as MIT with a README disagreement (OI25) | the owner relicensed the repository to Apache-2.0 at v0.4.0 (`LICENSE`, `NOTICE`); OEIS data stay CC BY-SA 4.0 |
| P-5 | E16 | cited “Grok ledger RV05”, an id that collides with Astra’s FINDINGS row RV05 (OI16) | the Grok ledger ids are now GL01–GL06; E16 cites GL05 |
| P-6 | E30, E31 | listed as handoffs | fixed at v0.4.0 in the repository-wide tooling (`scripts/audit_build_standard.py`, `scripts/redact_akia_literal.py`); see \[P5, §3\] |
| P-7 | Thm 5.13, abstract, ledger row 11 | limit bound from $`N=25`$, $`<0.47478931`$, and “a direct $`N=26`$ certificate was still being computed” | not an error but an update: the $`N=26`$ certificate gives $`\lim U(N)/N\le0.47450945`$ |

## 9.6 Updates in the audited printing of edition 3.2 (1 December 2026)

| id | where | before | after |
|----|----|----|----|
| U-1 | abstract; Table A; new Table B; §11 K3 | the lower-bound frontier ended at 555tery’s $`2.219010`$ | adds the Elsholtz–Roth preprint (arXiv:2611.40206v1, 30 November 2026, label `reported`): base-2 constant $`<2.60685`$, natural-log constant $`<2.17035`$; the older constants are kept as history; the conversion $`C_2\mapsto C_2\sqrt{\log 2}`$ is checked by `papers/suite/tools/check_constants.py` |
| U-2 | Thm 5.13, proof | “$`U(N)<N/2`$ for $`N=17,\dots,26`$: $`N=16`$–$`19`$ by Neon” | Neon’s certificates separate $`N=17`$–$`19`$; its $`N=16`$ certificate gives $`U(16)\le8.000009`$, consistent with $`U(16)\ge8`$ (error, fixed) |
| U-3 | Thm 5.5, proof | “Behrend–EHPS gives $`r_3(D)/D\ge\exp(-C\sqrt{\log D})`$” | names the hypothesis: Behrend gives it for large $`D`$ and every $`C>2\sqrt{2\log2}`$ |
| U-4 | Prop. 5.8 | The reciprocal threshold $`\lceil\log_2m\rceil>1/\theta`$ lacked the hypothesis $`\theta>0`$. | The comparison uses $`1/\lceil\log_2m\rceil<\theta`$ with $`c>0`$ and eventually positive $`L`$. For $`\theta=-1`$, $`c=L=1`$, $`m=3`$, the old threshold holds and $`r_3(N)/r_3(N)=1`$. Disjoint triples give $`r_3(N)\le N-\lfloor N/3\rfloor\le3N/4`$ for $`N\ge8`$, so the upper-bound hypothesis holds when $`\log N\ge4`$, since $`e^{-1/\log N}\ge1-1/\log N\ge3/4`$. |

## 9.7 Updates in edition 3.3 (2 December 2026, atlas v0.9.0)

| id | where | before | after |
|----|----|----|----|
| U-5 | Prop. 5.8, Prop. 5.16 | Prop. 5.8 was statement-only and Prop. 5.16 was kernel-checked only for $`k\le5`$ | `GrokProp58.lean` proves general Prop. 5.8 (plus Raghavan $`m\ge65`$, Bloom–Sisask $`m\ge513`$, Kelley–Meka $`m\ge4097`$) and `GrokProp516.lean` unconditionally proves `Stmt_Prop5_16` against `FV142B.maxCard` for all $`k\ge3`$, $`1\le N\le2k`$ |
| U-6 | Thm 5.13, E33 | `GrokU.lean:51` restricted `ap2Val` to intra-AP pairs and no Lean dual verifier existed | `GrokThm513.lean` kernel-proves the $`4N/7`$ barrier on `GrokU.U`, defines `GrokU.UFull`, proves the general sound rational dual verifier (`UFull_le_of_dualCert`), kernel-checks `sa_N10.json` ($`U_{\text{full}}(10)\le137/27<40/7\le U(10)`$), and proves the Fekete limit and block-cover induction for all $`N\ge17`$ |
| U-7 | Prop. 5.21, Tab. 7, OI07 | $`\mathbb{Z}_{64}`$ unfinished ($`\ge 24`$, time limit); only 5 of 11 abelian order-64 groups listed | Complete 11/11 abelian order-64 census closes $`\mathbb{Z}_{64}=24`$ (`lab/z64_control/`, C++20 parity split + 78 $`\mathrm{AGL}(1,\mathbb{Z}_{32})`$ RUP proofs); `lean/Order64Abelian.lean` proves general $`\mathbb{Z}_2`$-doubling, 5 exact order-64 equalities, and all 12 witnesses |
| U-8 | Prop. 5.22, Tab. 8 | Maker–Breaker 3-AP thresholds were solver-only for $`N\le13`$ | `lean/MakerBreaker3AP.lean` kernel-proves `maker_first_iff` ($`5\le N`$), `breaker_first_iff` ($`10\le N`$), determinacy, monotonicity, and `encyclopedia_12_refuted` for all $`N\in\mathbb{N}`$ (`[propext, Quot.sound]`, zero `Classical.choice`) |
| U-9 | \[P2, §4\], `lab/sat/` | `lab/sat/` had a basic DPLL script without proof logging | Adds pure-stdlib CDCL+RUP solver (`lab/sat/cdcl_rup.py`), independent 147-line RUP/DRAT verifier (`lab/sat/verify_rup.py`), 23 certified Erdős \#142 receipts (`receipts.jsonl`), and 20 positive/cross-solver/tamper tests (`test_rup_verifier.py`) |

## 9.8 Updates in editions 3.4–3.5 (2 December 2026, atlas v0.10.0–v0.12.0)

| id | where | before | after |
|----|----|----|----|
| U-10 | Lem. 5.2, Thm 5.10, Thm 5.11, Prop. 5.16, finite $`r_k`$ | Lemma 5.2 open in `COVERAGE.md`; Thm 5.10/5.11 external only; finite Lean $`r_k`$ small | Zero-Mathlib Lean 4.35.0 (`leanchecker`-verified) closes the final `open` coverage row (`StrictPrefixReduction`, `SheraliAdams1Certs`, `PSDSeparation`, `OppositeRegime`, `SA2DualSoundness`), extends default-CI tables to $`r_3(0\text{--}48)`$ (`MaxCardBitFast48`, $`\le 2.59`$ GiB), $`r_4(0\text{--}30)`$, $`r_5(0\text{--}28)`$, $`r_6(0\text{--}29)`$ (`MaxCardHigherK`), and adds `LratSoundness` ($`W(2;3)\le 9`$), `RothEscape`, and 110 Verified-LRAT SAT proofs (`neon4-dossier/sat/`) |
| U-11 | Prop. 5.21, Tab. 7, `lean/LeanLRAT.lean` | 5 of 11 order-64 abelian optima kernel-checked in Lean; no $`O(1)`$-bitmask LRAT kernel verifier | `lean/LeanLRAT.lean` + `lean/Order64LRAT.lean` + `lab/sat/lrat_bridge.py` kernel-verify 22 interval equalities ($`r_3(14,20)`$, $`r_4(10\text{--}20)`$, $`r_5(12\text{--}20)`$) and upgrade order-64 abelian optima to **7 of 11 exact groups** (`exact_Z2xZ4xZ8`, `exact_Z2xZ32`) plus `upper_Z64_26` ($`\mathbb{Z}_{64}\in[24,26]`$) |
| U-12 | Prop. 5.14, `lean/Lasserre2Cert.lean` | `P5.14` marked `not formalizable now` in `COVERAGE.md` | `lean/Lasserre2Cert.lean` (zero Mathlib) derives $`\lvert \mu(S)\rvert\le D`$ unconditionally, proves `check.py` algebraic soundness, live kernel-checks $`L_2(8)<60/13=\mathrm{SA}_1^+(8)`$ and $`L_2(10)<137/27=U(10)<\mathrm{SA}_1^+(10)`$, and proves $`L_2(N)<N/2`$ for all $`N\ge17`$ from the $`N=17,19,23`$ certificates, upgrading `P5.14` to `partial` |
| U-13 | E10, Prop. 5.15, Thm 5.17, E21, Prop. 5.7 | `E10` marked `not formalizable now`; P5.15, T5.17/E21, and P5.7 incomplete in Lean | Mathlib Lean 4.33.1 wave suite expands to 33 files in 5 waves (`GrokConstants` closes `E10`, `BehrendRounding` & `GrokProp515` close `P5.15`, `GrokThm517` & `GrokSaturation` close `T5.17` & `E21`, `GrokProp57` proves cyclic `P5.7` transfer); independently in zero-Mathlib Lean 4.35.0, `StrictPrefixCertEngine`, `RothEscapeD13`, and `RothEscapeD12` close `P5.7` unconditionally (`proved`) and kernel-certify the full Raff–Zeilberger ladder $`\beta_3(1\text{--}18)`$, `Order64AbelianExt` provides a second independent kernel route for 7/11 order-64 groups, and `SaturationAsymptotics` provides zero-Mathlib `T5.17`/`E21`; coverage reaches **22 proved, 6 decide, 9 partial, 1 statement, 0 open, 1 not formalizable now (`E13`), 2 not formalizable** |
| U-14 | §2, \[P2, §4\], `lab/sat/`, `docs/TERMINOLOGY.md` | Sanders 2011 / Bloom 2016 exponent note abbreviated; no differential SAT cross-verifier | MiniMax/MCode audited Sanders 2011 / Bloom 2016 (`B006R`, `B051`, `MC40`) and added `docs/TERMINOLOGY.md`; `lab/sat/test_cross_verifier.py` differentially cross-checks `verify_rup.py` versus `drup.py` across all 23 receipts, 5 CaDiCaL proofs, and 4 tamper controls |

## 9.9 Updates in edition 4.0 (2 December 2026, atlas v0.14.0)

| id | where | before | after |
|----|----|----|----|
| U-15 | Thm 5.6, Tab. 1–2, Q2–Q4 | $`\beta_3`$ exact through $`D=51`$ ($`14/65\le\beta_3(52)\le11/48`$), $`\beta_4`$ exact through $`D=26`$ ($`2/5\le\beta_4(27\text{--}34)\le11/27`$), $`\beta_5(25\text{--}26)\in[5/9,5/8]`$, $`\beta_6`$ tabulated through $`D=4`$ | Exact closures $`\beta_3(52\text{--}64)=14/65`$ (sharp intercept 466; `lab/cutoff52-64/`, `Cutoff52Plateau`), $`\beta_4(27\text{--}34)=2/5`$ (sharp intercept 32; `lab/cutoff27-34/`, `Cutoff27Plateau` + `ReplayBlocks27`), tightened $`5/9\le\beta_5(25\text{--}26)\le 3/5`$ (sharp intercept 38, zero checkpoints; `lab/cutoff5-25/`, `Cutoff5_25`), and exact $`\beta_6(5\text{--}10)`$ plus $`13/20\le\beta_6(11)\le 15/23`$ (five Roth escapes; `lab/zig_dflow_frontier/`, `GeneralCompression`, `HigherCutoffsFrontier`) — **98 additional exact entries** beyond Raff–Zeilberger 2009 |
| U-16 | Prop. 5.21, Tab. 7, Q13 | $`42\le\alpha_4(H_5)=m_3(\mathrm{AG}(3,5))\le44`$ open; 7/11 order-64 abelian optima kernel-checked in Lean | Self-contained exact closure $`\alpha_4(H_5)=m_3(\mathrm{AG}(3,5))=42`$ (`HeisenbergH5` 155-plane $`+606>0`$ double counting + 128.98B-node Rust / dual Go exhaustion); universal exponent-4 bound $`2\lvert S\rvert\le\lvert G\rvert+\lvert G[2]\rvert`$ closes order-64 group **\#8/11** $`(\mathbb{Z}/4\mathbb{Z})^3=36`$ in zero search (`Exponent4GroupBound`) and extends to the infinite-dimensional sharp phase transition $`\alpha_4((\mathbb{Z}/4\mathbb{Z})^n)\le 2^{n-1}(2^n+1)`$ with equality if and only if $`n\in\{1,2,3\}`$ (`Z4RankObstruction`, order-256 $`120\le\alpha_4((\mathbb{Z}/4\mathbb{Z})^4)\le 135`$) |
| U-17 | Thm 5.13, Tab. 4, Q6–Q7, E34 | Linear Sherali–Adams half of Q7 open; $`\lim U(N)/N`$ had upper bound $`0.47450945`$ only; zero-Mathlib `SA2Feasible` unaudited | 5-kernel `SheraliAdamsBarrier` proves $`\mathrm{SA}_t(H_3(N))\ge\frac{2(t+1)}{t^2+3t+3}N`$ for all $`t\ge1`$ and $`U_{\text{full}}(N)\ge 6N/13`$ (narrowing Q6 to $`[6/13,\,123372457/260000000]`$, settling the linear SA half of Q7 while Lasserre/SDP Q7 remains open); `SAHierarchyBlindness` proves erratum `E34` in `SA2DualSoundness.SA2Feasible`, repairs `SA2FullFeasible` (exact symmetric `6/13`), and gives an independent `kSubsets` hypergeometric Q7 proof |
| U-18 | Tab. 3, Q12, `lean/` | Default-CI exact $`r_3`$ table reached $`N=48`$; $`r_3(212)`$ had HiGHS MILP only | Default-CI zero-Mathlib Lean table extends to **$`r_3(0\text{--}49)`$** (`GrokMaxCardBitFast49.lean`, $`r_3(49)=16`$); `grok-dossier/lab/r3_212/cnc-20261202/` records the undecided 128-subproblem cube-and-conquer SAT attempt (0/128 cubes solved on target 44) |
| U-19 | Verification & Build Standard | Single-kernel `leanchecker` audit; Build Standard 69 items | Five-kernel / six-run Lean 4.35.0 audit (`lean`, `leanchecker`, `leanchecker-paranoid`, `con-leche`, `con-ron`, `nanoda_bin`) with live negative tamper controls (`docs/results/six_kernel_audit_v014.txt`, `lab/zig_dflow_frontier/six_kernel_chain_audit.txt`); Build Standard v1.2.0 at `70/70 (100%)` |

## 9.10 Updates in editions 4.1–5.0 (2 December 2026, atlas v0.15.0–v0.16.0)

| id | where | before | after |
|----|----|----|----|
| U-20 | Thm 5.6, Tab. 1, Q2–Q3 | $`\beta_3`$ exact through $`D=64`$ ($`98`$ additional exact entries) | Tri-verified ASM/Rust/Zig + Lean closures $`\beta_3(65\text{--}68)=14/69`$ (intercept $`530`$, `Cutoff65Plateau`) and $`\beta_3(69\text{--}84)=1/5`$ (intercept $`39`$, `Cutoff69Plateau`), reaching **$`D=84`$** (**$`118`$ additional exact entries** beyond Raff–Zeilberger 2009; next open $`D=85`$) |
| U-21 | Thm 5.13, Tab. 4, Q6–Q7 | `T5.13` marked `partial`; Q6 upper $`0.47450945`$ ($`N=26`$) | Two independent unconditional zero-Mathlib Lean 4.35.0 proofs of Theorem 5.13 (`SA2CertsKernel` oct-trie + $`N=40`$ `0.471702065`, and `SA2FullCerts` binary-trie, upgrading `T5.13` to **`proved`**: `23 proved, 6 decide, 8 partial`); 5-kernel TI-dual $`W=36`$ record narrows Q6 to **$`[6/13,\,1137/2423]`$** ($`\approx 0.469253`$, width $`0.007715`$, `SheraliAdamsHierarchyBarrier`) |
| U-22 | Prop. 5.22, Tab. 8, Q14 | $`k=3`$ thresholds ($`5/10`$) only; $`k=5`$ partial $`N\le 23`$ | Complete all-$`N`$ Lean proof for $`k=4`$ (`13/17` + constructive Erdős–Selfridge 1973 in `MakerBreaker4AP`); **exact $`k=5`$ Maker-first threshold $`M_{\mathrm{MF}}(5)=28`$** (`MakerBreaker5APFinal` proves $`\forall N\ge 28`$ via 10,202 BST states + 52,285 inline forks; dual C++20/Rust proves $`N\le 27`$) and **$`31\le M_{\mathrm{BF}}(5)\le 37`$** (`lab/neon_frontier_chain/`) |
| U-23 | Tab. 2, Tab. 6, Q9, OI24, Q13 | `OI24` partly fixed ($`N=87\text{--}92`$ single implementation); $`k=6`$ cyclic ceiling at $`D\ge 8`$ open | Triple-verified $`N=87\text{--}100`$ (closing `OI24`) + quadruple-corroborated **new top-coefficient log-concavity failure at $`N=104`$** ($`r_3(104)=28`$, $`268^2=71{,}824<76{,}618`$, $`\rho=0.937430`$); constructive Lean all-period ceiling $`\sup_{P\ge 8}\operatorname{cap}_6(\mathbb{Z}_P)/P\le 2/3`$ (`RothEscapeCascade`, `[propext, Quot.sound]`), `K6RothEscape` ($`5/7`$ ceiling), `CutoffFrontierExt` (minimal period $`\ge 412`$), and sharper $`+660>186`$ `H5AffineCap` |
| U-24 | Verification & Build Standard | Build Standard `70/70` (`B29`–`B31` n/a) | Pre-registered 4-arm QRNG ablation (`lab/qrng_ablation/`, honest null $`p_{\text{holm}}\ge 0.198`$) closes `B29`–`B31`, lifting Build Standard v1.2.0 to **`73/73 (100.0%)`**; 6-kernel Lean audit verified across all new modules (`lab/neon_frontier_chain/results/six_kernel_audit.json`, `lab/sa_hierarchy/six_kernel_audit_receipt.txt`) |

## 9.11 Updates in edition 5.1 (2 December 2026, atlas v0.17.0)

| id | where | before | after |
|----|----|----|----|
| U-25 | Thm 5.13, Tab. 4, Q6–Q7 | Q6 corridor stood at $`[6/13, 1137/2423]`$ (width $`0.007715`$); $`\mathrm{SA}_1(H_k)`$ exact limit proved at $`k=3`$ | Zero-Mathlib `lean/SA2ExactLimit.lean` closes Q6 to **exact zero gap** $`\lim_{N\to\infty} U_{\mathrm{full}}(N)/N = 6/13`$ via 2D multiplicative Følner averaging ($`2^a 3^b`$); `lean/SAHierarchyExact.lean` proves exact $`\mathrm{SA}_1(H_k(N))/N\to (k-1)^2/(k^2-k+1)`$ and sharp round-$`r`$ lower bounds for all $`k\ge 3, r\ge 1`$ (`NW15B1`/`NW15F1`) |
| U-26 | Thm 5.17, Q10 | Saturation $`s_k(N)`$ lacked a formal $`k\ge 4`$ energy-separation lower bound | Zero-Mathlib `lean/SaturationEnergyGap.lean` proves $`(N-\lvert A\rvert)^2\le k^2\lvert A\rvert\max(E_{1,1}(A), E_{2,1}(A))`$ for all inclusion-maximal $`k`$-AP-free sets, separating $`k\ge 4`$ structurally from $`s_3(N)=\Theta(\sqrt{N})`$ (`NW15B2`/`NW15F2`) |
| U-27 | Prop. 5.21, §6 | Order-16 non-abelian census and extraspecial 2-group escape unformalized in Lean | `lean/Extraspecial3APEscape.lean` proves $`\alpha_3(E_d^\pm)\ge \lvert G\rvert/2`$ for all $`d\ge 1`$ and the $`k=3`$ versus $`k=4`$ sign-flip; `lean/NonAbelianOrder16Atlas.lean` formalizes all 14 groups of order 16 (`NW15B3`/`NW15F3`) |
| U-28 | Prop. 5.22, Q14, `lean/` | Single Lean formalization of 4-AP Maker–Breaker; `fig_beta3` plotted to $`D=38`$ | Independent second Lean proof of general $`k`$-AP Erdős–Selfridge (`ErdosSelfridgeKAP`, `[propext, Quot.sound]`) and all-$`N`$ 4-AP Maker–Breaker (`MakerBreakerKAPMaster` + 6 shards, `NW15B4`/`NW15F4`); `fig_beta3` extended to exact $`D\le 84`$; `105` default Lean targets (`308` audited theorems, `0` forbidden axioms) |

## 9.12 Updates in edition 5.2 (2 December 2026, atlas v0.17.1)

| id | where | before | after |
|----|----|----|----|
| U-29 | Tab. 4, §11 (`Q6`/`Q10`), P3, P5, `ATLAS_ABSTRACT.md`, `FRONTIER-ADDENDUM.md`, `site/` | Several tables, abstracts, and site cards still quoted the pre-`v0.17.0` `Q6` corridor $`[6/13, 1137/2423]`$ or `v0.15.0`/`v0.16.0` headers | Synchronized every paper, abstract, front door, and live site page to exact zero-gap `Q6 = 6/13` (`SA2ExactLimit`), exact all-$`k`$ `SA_1` (`SAHierarchyExact`), `Q10` `SaturationEnergyGap`, `Extraspecial3APEscape`/`NonAbelianOrder16Atlas`, and dual `ErdosSelfridgeKAP`/`MakerBreakerKAPMaster` |
| U-30 | `coverage.tsv`, `inventory.py`, `suite_data.py`, P1 §9, `INDEX.md`, `docs/index.md` | `T5.6` misstated $`11/18`$ as tighter than $`3/5`$ and omitted `RothEscapeCascade`/`GrokBeta3Upper`; `C5.4S` stopped at $`r_3(48)`$; `P5.21` omitted `H5AffineCap`; `inventory.py` stopped at 21 rows; `suite_data.py` `NS_HINT` omitted Wave 11–14 namespaces; P1 §9 listed `8 files compile`; `INDEX.md` listed `v0.1.0` | Fixed `T5.6` wording & added `RothEscapeCascade`/`GrokBeta3Upper` (compact P2 p. 8, 0 overflow); synced `C5.4S` to $`r_3(0\text{--}49)`$ (`GrokMaxCardBitFast49`) and `P5.21` to `H5AffineCap`; expanded `inventory.py` to **28 verified rows** (incl. `SA2_EXACT_6_13`); wired all Wave 11–15 Lean modules into P4 `fig_claim_evidence`; updated P1 §9 (`33 files across 5 dependency waves`), `INDEX.md`, `ROADMAP.md`, `PROGRAMS.md`, and `docs/index.md` |

## 9.13 Updates in edition 5.3 (2 December 2026, atlas v0.17.2)

| id | where | before | after |
|----|----|----|----|
| U-31 | `README.md`, `AGENTS.md`, `ATLAS.md`, `white-paper/INDEX.md`, `INDEX.md:102`, `FRONTIER-ADDENDUM.md`, P1 abstract/ledger/Thm 5.13/Thm 5.17/Prop. 5.21–5.22/§7/§10, P2 §4/§6, `HARDENING_LOG.md` | Thirteen prominent front-door, P1, P2, and white-paper passages still quoted the superseded `[6/13, 1137/2423]` corridor or `INDEX.md` `0.15.0` and omitted `SA2ExactLimit`, `SAHierarchyExact`, `SaturationEnergyGap`, `Extraspecial3APEscape`, `NonAbelianOrder16Atlas`, `ErdosSelfridgeKAP`, and `MakerBreakerKAPMaster` | Eliminated every remaining pre-`v0.17.0` bracket and stale version string across all front doors, P1–P5 sources, P2 falsification/command tables, and the 10-format `white-paper/` pack (`scripts/build_white_paper.py`), and logged the live independent `leanchecker` + `#print axioms` audit of all 15 `v0.17` Lean modules in `HARDENING_LOG.md` (`H17`) |

## 9.14 Updates in edition 6.0 (2 December 2026, atlas v0.18.0)

| id | where | before | after |
|----|----|----|----|
| U-32 | Thm 5.13, Tab. 4, Q6–Q7 | Single Lean proof of exact Q6 (`SA2ExactLimit`); $`\mathrm{SA}_2(H_k)`$ limits for $`k=4,5`$ and strict $`\mathrm{SA}_3<\mathrm{SA}_2`$ separation unproved | Independent 5-kernel `SA2ExactSixThirteenths.lean` ($`2^a 9^b`$ grid + `sa3_all_rounds_quadratic_ladder`, `lab/sa2_exact_limit/`) gives a second unconditional Lean proof of exact $`\lim U_{\mathrm{full}}(N)/N=6/13`$; `RookFolnerSA.lean` proves exact $`\mathrm{SA}_2(H_4)/N\to 21/34`$, exact $`\mathrm{SA}_2(H_5)/N\to 52/73`$, and strict $`8/21\le\mathrm{SA}_3(H_3)/N\le 8/19<6/13`$ (`NW18B1`/`NW18F1`) |
| U-33 | Prop. 5.14, Tab. 4, Tab. 8, Q7–Q8 | No Lean proof of strict $`L_3^+<L_2^+`$ separation, all-$`N`$ $`L_2(H_3(N))`$ lower bound, or cyclic prime gap | `Lasserre3CyclicSOS.lean` (6 modules, `lab/lasserre3_agl/`) kernel-proves $`4\le L_3^+(\mathbb{Z}_{13})\le 40001/10000<40859/10000\le L_2^+(\mathbb{Z}_{13})`$ (Safe Rust `i128` to $`p=23,29`$); standalone 18-module 5-kernel `lab/neon_spectral_sos/` proves all-$`N`$ $`L_2(H_3(N))\ge N^{2/3}/2`$ ($`\forall N\ge1000`$), cyclic $`L_2(\mathbb{Z}_p)=\operatorname{cap}_3(\mathbb{Z}_p)`$ ($`p=5\text{--}37`$), first prime gap at $`p=41`$, interval $`L_2<0.400`$, and 0-axiom 3-AP Avoider–Enforcer parity paradox (`NW18B4`, `NW18B5`) |
| U-34 | Thm 5.17, Q10 | Base-5 saturation only for $`k=4`$; no sub-$`N^{4/5}`$ saturation bound for $`k=5`$ | 5-kernel `PrimeBaseSaturation.lean` (`lab/prime_base_saturation/`) proves $`s_k((k+1)^t)\le(k-1)^t`$, constructive sub-$`N^{4/5}`$ $`s_5(43^t)\le 20^t\approx N^{0.796483}`$ ($`20^5=3{,}200{,}000<3{,}418{,}801=43^4`$, `[propext, Quot.sound]`), and negative control at base $`6`$ (`NW18B2`/`NW18F2`) |
| U-35 | Prop. 5.21, Tab. 7, Q13 | 8 of 11 order-64 abelian optima kernel-proved in Lean; no infinite $`D_{2n}/Q_{4n}`$ or order-32 non-abelian Lean atlas | `Order64AbelianComplete.lean` + 8 shards (`12/12` `leanchecker` DAG) + **345/345 CaDiCaL pure-RUP LRAT proofs** (`lab/order64_lrat/`, 464,086 adds / 0 RAT) close **all 11/11 order-64 abelian groups in Lean** ($`\mathbb{Z}_{64}=24`$, $`(\mathbb{Z}/8\mathbb{Z})^2=28`$, $`\mathbb{Z}_4\times\mathbb{Z}_{16}=26`$); `NonAbelianInfiniteAP4.lean` ($`D_{2n}, Q_{4n}`$) and `NonAbelianOrder32Splitting.lean` + Zig 0.17.0 (`lab/nonabelian_atlas/`) prove the complete 51-group order-32 non-abelian atlas ($`Q_{32}=8<9`$, $`2.0\times`$ quadruple split, Pauli $`2_-^{1+4}=18<20`$; `NW18B3`, `NW18B6`) |
| U-36 | `lakefile.toml`, `inventory.py`, `BOUND_ZOO.csv`, `FINDINGS.tsv`, `site/`, `HARDENING_LOG.md` | 105 default Lean targets, 28 cert inventory rows, 169 bounds, 652 findings | Upgraded to **116 default Lean 4.35.0 targets** (**274** `.lean` files across 4 Lake projects, **5,112** proved-tier theorems, 0 sorry/axiom/admit/`native_decide`), **33 verified cert inventory rows**, **175 bounds**, **658 findings**, logged `H18`, and synchronized all five papers (Edition 6.0), 10-format A24 academic pack, and live site |

## 9.15 Updates in edition 7.0 (2 December 2026, atlas v0.19.0)

| \# | Where | Before | After (edition 7.0, v0.19.0) |
|----|----|----|----|
| U-37 | Prop. 5.21, Tab. 7, `coverage.tsv` | $`H_4 = 32`$ upper bound listed as computer-assisted only; Order-64 Commutator Rigidity Staircase and $`Q_8 \times Q_8`$ decoupling control not unified on `origin/main` | Unified `Order64CommutatorStaircase.lean` (`36,36,36,34,32`) closing $`H_4 = 32`$ and $`\mathrm{Twist}_2 = 34`$ in zero-Mathlib Lean 4.35.0 via 112,319-step Binary-Totalizer Lean LRAT (5 kernels) + $`\alpha_4(Q_8 \times Q_8) = 28 < 32`$ (`O64B1`–`O64B2`, `O64F1`–`O64F3`). |
| U-38 | Prop. 5.22, Tab. 8, Thm 5.17, `Q10`/`Q14` | Avoider–Enforcer covered only $`k=3`$ parity paradox; 4-AP saturation lacked exact LeanLRAT census $`s_4(1\text{--}22)`$ and Zig $`s_4(1\text{--}46)`$ | Unified 5-kernel `AvoiderEnforcerOscillation.lean` (all-$`N,k`$ Step-2 parity monotonicity, all-$`N`$ $`k=3`$, quadruple $`k=4`$ oscillation $`10\text{--}15`$ (AF)) and `SaturationK4Exact.lean` ($`N\le\lvert S\rvert^2`$ versus $`2N\le 3\lvert S\rvert^2-\lvert S\rvert`$, LeanLRAT $`s_4(1\text{--}22)`$, Zig $`s_4(1\text{--}46)`$ + 30/30 LRAT; `FPB1`–`FPB4`, `FPF1`–`FPF5`). |
| U-39 | `docs/TERMINOLOGY.md`, `docs/CHECKLIST_AUDIT.md`, `suite_data.py`, `README.md`, `repo.yaml` | `fig_beta3` title still printed `v0.17.0 Edition 5.1`; `inventory.py` had 33 rows; `A05` demo media was `partial`; Build Standard + Playbook dual audit and full symbol/constant/algorithm register were scattered | Dynamic `v0.24.0` title in `fig_beta3`; `36` verified inventory rows; `A05` upgraded to `done` with reproducible README figures + Playbook §8.4 5-second Lean axiom block (`411+43` axioms); unified `126` default Lean targets (`313` proved files, `5,619` thms, `0` sorries); `docs/TERMINOLOGY.md` & `docs/CHECKLIST_AUDIT.md` published. |

## 9.16 Updates in edition 7.1 (2 December 2026, atlas v0.19.1)

| \# | Where | Before | After (edition 7.1, v0.19.1) |
|----|----|----|----|
| U-40 | `docs/BUILD_STANDARD_*`, `repo-checklist/CHECKLIST.tsv`, `papers/suite/common/{notation.md,widths.lua}`, `papers/suite/p1/src/{05_thm,08_errata}.md`, `README.md`, `INDEX.md`, `LIMITATIONS.md`, `docs/NOTATION.md`, `docs/research/SCIENTIFIC_REVIEW.md`, `scripts/{make_standard_docs,make_social_preview}.py` | Build Standard reports frozen at `VERSION 0.15.0` (`audit_build_standard.py --check` failed); Tectonic `Overfull \hbox` warnings in P1/P2/P5; duplicate `U-36` update ID; stale `Q6` open wording in `SCIENTIFIC_REVIEW.md:86` and stale `(3,52),(4,22),(5,25)` wording in `README.md:157`; missing Edition 6.0–7.0 symbols in `notation.md`/`docs/NOTATION.md`; ASCII `Erdos`/`Csajbok`/`Kiral` titles | Refreshed Build Standard v1.2.0 compliance reports to `VERSION 0.19.1` (`--check` exit 0, including `A05` pass), eliminated all Tectonic `Overfull \hbox` warnings across P1–P5 (`0` overfull boxes), restored strict ID uniqueness (`U-37`–`U-40`), expanded canonical series notation & front doors, fixed all diacritics and social-preview typography, and rebuilt Edition 7.1 P1–P5 PDFs, A24 10-format academic pack, live site, and sealed SHA-256 manifests (`H19`). |
| U-41 | `docs/{CHECKLIST_AUDIT,PLAYBOOK_V13_COMPLIANCE,glossary,SYSTEM_DESIGN,index}.md`, P1 §§1,3,9,11, P2 §3, P3 §§1,3,4, P5 §§1,5 | Wrong register extensions (`BOUND_ZOO.tsv`/`ZONES.tsv`/`PORTALS.tsv`) in P3; corrupted tab escape in `CHECKLIST_AUDIT.md:40`; stale `69 items`/`50 unit tests`/`40 audited`/`8 quarantined`/`E01–E32`/`signed tags`/`blocking workflow` (R1 conflict), stale `G3`, `edition 6.0` & `116 targets` in P1 §9, Playbook §5.6 `"breakthroughs"` & `..` in P1 LaTeX math, and stale `glossary.md`/`SYSTEM_DESIGN.md` | Fixed all P3 register paths (`.csv`), fixed `CHECKLIST_AUDIT.md:40` `$\to$` and added 43-item `docs/PLAYBOOK_V13_COMPLIANCE.md`, aligned P1/P2/P3/P5 and `SYSTEM_DESIGN.md` to Build Standard R1/R3 & Edition 7.1 (`126` targets, `313` proved files, `5,619` thms, `U-1`–`U-41`), updated `docs/glossary.md`, replaced `"breakthroughs"` and `..` in P1 LaTeX math with AMS notation, and rebuilt Edition 7.1 P1–P5, 10-format pack, site, and manifests. |

## 9.17 Updates in edition 7.2 (2 December 2026, atlas v0.19.2)

| \# | Where | Before | After (edition 7.2, v0.19.2) |
|----|----|----|----|
| U-42 | `papers/suite/data/lc_table.json`, `papers/suite/p4/src/04_charts.md`, `papers/suite/tools/suite_data.py`, `site/{build_site,dossier,synthesis}.py`, `papers/suite/p1/src/{05_thm,06_records,07_novelty,08_errata,10_attr,12_statements}.md`, `llms.txt`, `docs/{index,verification,GROK_COMPLIANCE_REPORT,run-log,research/ATLAS_ABSTRACT}.md`, `REPLICATION.md`, `FORMALIZATION.md`, `PROGRAMS.md`, `repo.yaml` | P4 `lc_table.json` stopped at $`N=92`$ (single implementation) and captions froze at $`D\le 38`$ and $`58\le N\le 92`$; `site/` still reported `116` default targets (`5,112` theorems) and $`E_{1,2}`$; `p1/src/12_statements.md` still stated `edition 6.0`; `llms.txt` (`v0.1.0`) and `docs/verification.md` (`v0.4.0`) were stale; `docs/index.md` still linked `"Chained breakthroughs monograph"`; `REPLICATION.md` remained in `lint_baseline.json`; `repo.yaml` marked `B42` `partial` | Expanded `lc_table.json` to all **44 triple-verified rows** ($`58\le N\le 100`$ plus $`N=104`$ `FAIL_TOP`, $`\rho=0.937430`$) with live $`D\le 84`$ / $`N\le 104`$ P4 charts; updated `site/` to **`126` default targets (`313` proved files, `5,619` proved theorems, `411+43` audited axioms)** and $`E_{2,1}`$; updated P1 §5 (Thm 5.17, Prop. 5.21, Prop. 5.22) & §12, `llms.txt`, `docs/verification.md`, `docs/index.md`, and `REPLICATION.md` (removed from `lint_baseline.json`); upgraded `repo.yaml` `B42` to `done`; refreshed Build Standard (`audit_build_standard.py --check` exit `0`) and rebuilt Edition 7.2 P1–P5 (`0` Overfull `\hbox`), 10-format A24 pack, HTML site, and sealed SHA-256 manifests (`H20`). |

## 9.18 Updates in edition 7.3 (3 December 2026, atlas v0.19.3)

| \# | Where | Before | After (edition 7.3, v0.19.3) |
|----|----|----|----|
| U-43 | `lab/affine_folner_suite/` (`lab/affine_folner_suite/certs/order64/manifest.json`, `lab/affine_folner_suite/verification_manifest.json`, `lab/affine_folner_suite/test_suite.py`, `lab/affine_folner_suite/rust_verifier/src/main.rs`) | After v0.19.0 compressed `z32_anti_ge12.lrat` (`8.67 MiB`) to `z32_anti_ge12.lrat.xz` (`1.95 MiB`), `test_order64_lrat_manifest` and Safe Rust verifier Track 4 failed looking for the uncompressed `.lrat` path | Updated both manifests (preserving compressed and uncompressed SHA-256 digests across all 60 files), updated `test_suite.py` (`6/6` tests passing), and added transparent `.lrat.xz` decompression in `lab/affine_folner_suite/rust_verifier/src/main.rs` (`5/5` tracks + `5/5` negative tamper controls passing across 76,090 LRAT steps) |
| U-44 | `README.md`, `site/build_site.py` | `README.md` summarized `#print axioms` counts without verbatim Lean 4.35.0 output lines (Playbook v1.3 §8 Item 4); `site/papers.html` linked only 3 of the 7 standalone AMS-LaTeX specialist monographs | Embedded verbatim Lean 4.35.0 `#print axioms` output for 20 Edition 7.0–7.3 headline theorems directly in `README.md` and linked all 7 standalone AMS-LaTeX monographs on `site/papers.html` |
| U-45 | `papers/suite/{common,p1..p5/src}/*.md`, `docs/TERMINOLOGY.md`, `FORMALIZATION.md`, `ATLAS.md`, `ROADMAP.md`, `INDEX.md`, `scripts/make_social_preview.py` | 129 unbraced `\mathbb X` tokens, 33 remaining UK spelling holdovers, and one Halmos bare-symbol sentence start (`$U(1)\le1$ follows`) remained in suite sources | Braced all 129 `\mathbb{X}` tokens, standardized all 33 UK spellings to US academic English, repaired the Halmos sentence start, expanded `docs/TERMINOLOGY.md` §5, and rebuilt Edition 7.3 P1–P5 PDFs (`0` overfull boxes), 10-format A24 pack, live site, social preview, Build Standard `73` of `73` (`100%`), and sealed SHA-256 manifests (`H21`) |
| U-46 | `papers/four-pillar-frontier/*`, `papers/suite/{FRONTIER-ADDENDUM,p1/src/08_errata,p2/src/04_certificates,p5/src/01_agenda}.md`, `docs/CHECKLIST_AUDIT.md`, `scripts/build_white_paper.py`, `CHANGELOG.md` | Four-Pillar preprint was still the 11-page draft with bibliography/OEIS defects (`S. Raghavan`, `M. Roth`, unverified `A381964`, missing Claims Ledger/Glossary/Limitations/CRediT); residual `v0.18.0`/`v0.19.0`/`116` default targets/`5,112` theorems remained in `FRONTIER-ADDENDUM.md`, P2 §4, P5 §1, `CHECKLIST_AUDIT.md`, and `build_white_paper.py` | Upgraded `papers/four-pillar-frontier/four_pillar_frontier.{tex,pdf}` to a visually audited 13-page Playbook v1.3 Gold Standard AMS-LaTeX preprint (`R. Raghavan`, `A. Roth`, verbatim Csajbók–Nagy & Raff–Zeilberger, removed unverified `A381964`, added Claims Ledger `C1`–`C12`, Notation/Algorithm Glossary, Limitations, CRediT/COI/Checksums, `0` Overfull `\hbox`, `0` lint findings); synchronized all remaining Edition 7.3 (`v0.19.3`, `126` targets, `325` Lean files, `5,619` proved theorems) references and rebuilt Edition 7.3 P1–P5, 10-format A24 pack, live site, and sealed SHA-256 manifests. |

## 9.19 Updates in edition 7.4 (3 December 2026, atlas v0.19.4)

| \# | Where | Before | After (edition 7.4, v0.19.4) |
|----|----|----|----|
| U-47 | `site/dossier.py`, `papers/exact-barriers-order64-saturation/*`, `papers/suite/p1/src/{00_front,05_thm}.md`, `papers/suite/tools/suite_data.py`, `docs/TERMINOLOGY.md`, `INDEX.md`, `site/{build_site,synthesis}.py` | `svg_ladder` in `site/dossier.py` hardcoded `dmax = 64` (clipping `D = 65..84` beyond the `720px` SVG viewBox in `site/diagrams.html`); `papers/exact-barriers-order64-saturation/` remained at v1.0 (uncited bibliography entries, mapping colons, `$0$-atom` slip); P1 §5 omitted the uniform $`k`$-independent constant-16 saturation energy bound (`PrimeBaseSaturation.lean`), AMS `\colon` in Prop. 5.19, and math formatting on $`120\le\alpha_4((\mathbb{Z}/4\mathbb{Z})^4)\le 135`$ in Prop. 5.21; P1 abstract & `fig_taxonomy` listed five instead of seven standalone monographs; `INDEX.md` retained stale `0.18.0`/`0.19.2` and an ASCII hyphen | Repaired `svg_ladder` to dynamic `dmax = max(84, ...)` with ticks `1..84` (all SVG elements strictly within `720px`); upgraded `papers/exact-barriers-order64-saturation/` to visually verified v1.1 (`11` pp., `0` TeX warnings, `0` Overfull `\hbox`, `16/16` bib entries cited, re-sealed `MANIFEST.sha256`); added the uniform constant-16 saturation incidence/energy bounds to P1 Thm 5.17 & `docs/TERMINOLOGY.md`, fixed Prop. 5.19 `\colon` & Prop. 5.21 math formatting, updated P1 abstract & `fig_taxonomy` to all 7 standalone AMS-LaTeX monographs, fixed `INDEX.md` (`0.19.4` + em-dash), and rebuilt Edition 7.4 P1–P5 (`0` Overfull `\hbox`), A24 10-format pack, live site, and sealed SHA-256 manifests (`H22`). |

## 9.20 Updates in edition 7.5 (3 December 2026, atlas v0.19.5)

| \# | Where | Before | After (edition 7.5, v0.19.5) |
|----|----|----|----|
| U-48 | `README.md`, `papers/suite/p1/src/{05_thm,08_errata,11_open}.md`, `papers/suite/p5/src/01_agenda.md`, `papers/suite/tools/check_constants.py`, `lean/lakefile.toml`, `grok-dossier/{certs/inventory.py,lean-coverage/coverage.tsv}`, `site/{build_site,dossier}.py`, `ROADMAP.md`, `scripts/gen_tables.py` | `README.md:26` printed Behrend’s 1946 base-2 exponent missing the factor of $`\sqrt{2}`$ (and line 3 badge displayed `#10,000` instead of `$10,000`); P1 Theorem 5.13 displayed the unproved strict inequality $`1137/2423 < U(26)/26`$; `Order64_Z8xZ8_LRAT*` modules were unregistered in `lean/lakefile.toml` and absent from `inventory.py`; `NW18B2/B3/B4` register IDs were cyclically permuted in `08_errata.md`, `site/build_site.py`, and `site/dossier.py`; two table math cells contained unescaped pipe delimiters; `ROADMAP.md` still cited `658`/`175` register counts | Corrected `README.md:26` to $`2^{-(2\sqrt{2}+o(1))\sqrt{\log_2 N}}`$ and added permanent `BASE2_MISSING_SQRT2` guard over `README.md` in `check_constants.py`; fixed `README.md:3` prize badge to `$10,000 open`; replaced the unproved $`1137/2423 < U(26)/26`$ inequality in P1 Theorem 5.13 with an aligned comparison of finite-window upper bounds; registered `Order64_Z8xZ8_LRAT{_Data,_Certs,}` in `lean/lakefile.toml` (live Lean 4.35.0 + `leanchecker` verified), `inventory.py` (`37` verified rows), and `coverage.tsv` (`P5.21`); corrected every `NW18B2/B3/B4` reference across `08_errata.md` and `site/`; escaped table math `\lvert A\rvert` and `\lvert S\rvert`; logged `AG19F1` (`667` findings, `181` bounds) and rebuilt Edition 7.5 P1–P5 PDFs, 10-format A24 pack, live site, GitHub Release `v0.19.5`, and Repo About (`H23`) |

## 9.21 Updates in edition 7.6 (3 December 2026, atlas v0.19.6)

| \# | Where | Before | After (edition 7.6, v0.19.6) |
|----|----|----|----|
| U-49 | `papers/suite/tools/lint_text.py`, `papers/suite/p1..p5/src/*.md`, `papers/suite/FRONTIER-ADDENDUM.md`, `docs/TERMINOLOGY.md` | No automated lint check prevented unescaped raw `|` pipes inside Markdown table math spans; residual UK spellings, informal equivalence abbreviations, six Halmos bare-symbol sentence starts in `03_defs.md`, backticked Unicode math spans, `"128-cube"` phrasing, and omitted primality hypothesis ($`k+1`$ prime) on `PrimeBaseSaturation.prime_k_plus_one_saturation` remained across P1–P5; `docs/TERMINOLOGY.md` contained a garbled negative example and omitted $`H_k(N)`$/$`H_m`$ and $`\alpha_k(G)`$/$`r_k(N)`$ collision rows | Added permanent `raw-pipe-in-table-math` check to `papers/suite/tools/lint_text.py`; standardized every remaining UK spelling to US academic English, expanded every prose equivalence abbreviation to “if and only if”, repaired all six Halmos sentence starts in `03_defs.md`, replaced backticked Unicode math spans with AMS LaTeX, restored explicit “$`k+1`$ prime” hypotheses on prime-base saturation, and expanded `docs/TERMINOLOGY.md` with Rook-Placement symbols, Strjker (2026), collision rows, and table-pipe/prose rules |
| U-50 | `papers/suite/tools/suite_data.py`, `papers/suite/p1/src/{09_repro,10_attr,12_statements}.md`, `papers/suite/p2/src/{02_process,03_testing,04_certificates,05_review,06_falsify,08_threats}.md`, `papers/suite/p3/src/07_conclusion.md`, `papers/suite/p4/src/03_graphs.md`, `papers/suite/p5/src/{03_errata,05_risks}.md`, `docs/{PLAYBOOK_V13_COMPLIANCE,CHECKLIST_AUDIT}.md`, `grok-dossier/WHITE_PAPER.md`, `repo-checklist/README.md`, `llms.txt` | `suite_data.py:265` (`fig_beta3`), P1 §9/§12, and `grok-dossier/WHITE_PAPER.md` retained stale `Edition 7.2`/`7.1` labels; P1/P2/P4/P5 contained outdated counts (`40 declarations`, `157+` tests, single-implementation `N=87–92`, `$N\le 92, D\le 52$`, external-only Thm 5.10/5.13, `Thirteen errata handed off`, `P-1 to P-6`); `PLAYBOOK_V13_COMPLIANCE.md` retained stale `VERSION 0.19.1`, `666` findings, and `5` monographs; `CHECKLIST_AUDIT.md` misstated `A01–A05` as `5/5 PASS` (`A05` is `n/a` under `flags.visual: false`) and cited stale `666`/`36`/`189+` counts; `repo-checklist/README.md` did not link the Playbook scorecard | Synchronized every paper volume, figure title, checklist audit, front door, and live site page to **v0.19.6 (Edition 7.6)** with exact live metrics (`667` findings, `181` bounds, `37` verified certificate inventory rows including `Order64_Z8xZ8_LRAT`, `272` unit tests across 7 suites, `313` proved-tier Lean files, `5,619` proved theorems, `411 + 43` audited axioms, `28` fixed / `5` handed off / `1` not recoverable errata, `P-1`–`P-7`, `U-1`–`U-50`, all 7 standalone monographs), moved the stranded `E25` footnote to the end of §8, and rebuilt Edition 7.6 P1–P5 PDFs (`0` Overfull `\hbox`, `61/61` digests, `0` misplaced glyphs), A24 10-format pack (`18/18`), live site, Build Standard (`73/73`, 100%), and sealed SHA-256 manifests (`H24`) |

## 9.22 Updates in edition 7.7 (3 December 2026, atlas v0.19.7)

| \# | Where | Before | After (edition 7.7, v0.19.7) |
|----|----|----|----|
| U-51 | `papers/chained_frontier/erdos142_chained_breakthroughs.tex`, `papers/affine-folner-chain/main.tex`, `papers/nonabelian_staircase/erdos142_commutator_staircase.tex`, `papers/exact-barriers-order64-saturation/erdos142_barriers_sat_order64.tex`, `papers/four-pillar-frontier/four_pillar_frontier.tex`, `neon4-dossier/` | Standalone monographs and `neon4-dossier/` retained Playbook §5.6 hype wording (`Breakthroughs`, `breakthrough`, `stunning`, `world-record`), 19 math-mode `..` ranges, and stale `v0.15.0`/`v0.19.0`/`v0.19.3` release stamps | Replaced all hype terms with sober AMS wording (`Chained Structural Theorems`, `asymptotic advance`, `theorem chain`, `pronounced`), fixed all math-mode `..` ranges, synchronized versions to `v0.19.7`, recompiled all 5 standalone AMS-LaTeX PDFs cleanly (`0` Overfull `\hbox`), refreshed `arxiv_submission.tar.gz`, `dist/SHA256SUMS`, and `MANIFEST.sha256`, and re-rendered `neon4-dossier/paper/NEON4_ERDOS142_WHITE_PAPER.html` and `neon4-dossier/paper/NEON4_ERDOS142_WHITE_PAPER.pdf` |
| U-52 | `docs/verification.md`, `README.md`, `AGENTS.md`, `INDEX.md`, `LIMITATIONS.md`, `docs/NOTATION.md`, `docs/PLAYBOOK_V13_COMPLIANCE.md`, `docs/research/SCIENTIFIC_REVIEW.md`, `papers/suite/p5/src/01_agenda.md` | `docs/verification.md` froze at `v0.19.2` / Edition 7.2 / `666` findings / `198` `lean_lib` / `243+` tests; `README.md` & `AGENTS.md` listed `198` `lean_lib` (`lean/lakefile.toml` holds `201`); `INDEX.md`, `LIMITATIONS.md`, and `docs/NOTATION.md` retained math-mode `..` | Updated all live counts to `667` findings, `181` bounds, `37` cert rows, `201` `lean_lib`, and `282+` unit tests; fixed all remaining math-mode `..` in root and `docs/` front doors; aligned all documentation to `v0.19.7` / Edition 7.7 |
| U-53 | `papers/suite/common/notation.md`, `papers/suite/p1/src/00_front.md`, `papers/suite/p1/src/03_defs.md`, `papers/suite/p1/src/05_thm.md`, `papers/suite/p1/src/07_novelty.md`, `papers/suite/p1/src/08_errata.md`, `papers/suite/p1/src/11_open.md`, `papers/suite/p1/src/12_statements.md`, `papers/suite/p2/src/06_falsify.md`, `papers/suite/p5/src/01_agenda.md`, `docs/TERMINOLOGY.md` | `11` unbraced `\sqrt N` tokens, `25` bare `|X|` cardinality/modulus bars, `2` UK `analogue`/`analogues` holdovers, and `2` missing US commas after `i.e.`/`e.g.` remained in `papers/suite/` | Braced all `\sqrt{N}`, standardized all cardinality/modulus bars to `\lvert X\rvert`, standardized `analog`/`analogs` and `i.e.,`/`e.g.,`, expanded `docs/TERMINOLOGY.md` §5, and rebuilt Edition 7.7 P1–P5 PDFs (`0` overfull boxes), 10-format A24 pack, live site, social preview, Build Standard `73` of `73` (`100%`), and sealed SHA-256 manifests (`H25`) |
| U-54 | All 7 standalone AMS-LaTeX monographs (`papers/{nonabelian_staircase,affine-folner-chain,frontier_chain,chained_frontier,exact-barriers-order64-saturation,four-pillar-frontier}/*`, `lab/neon_spectral_sos/paper/main.tex`, `lab/neon_spectral_sos/CHECKSUMS.sha256`), `lab/tests/test_monograph_integrity.py`, `CHANGELOG.md` | Mechanical Crossref/arXiv bibliography audit uncovered hallucinated/wrong author names (`Anirudh Raghavan`/`S. Raghavan`, `Florian Roth`/`M. Roth`/`S. Roth`), paraphrased titles (Raff–Zeilberger, Csajbók–Nagy, Edel–Landjev), wrong Edel–Landjev page range (`163–181` versus Crossref `163–175`), and missing `"no"` in Szemerédi (1975); five standalone monographs lacked Playbook v1.3 Claims Ledgers, Notation/Algorithm Glossaries, Limitations, or CRediT/COI/Licensing disclosures, retained `xurl` or prose `iff`, and had no automated CI regression test | Repaired every bibliography entry across all 7 standalone monographs against live Crossref DOIs and arXiv metadata (`Rushil Raghavan`, `Arnd Roth`, verbatim Raff–Zeilberger/Csajbók–Nagy/Edel–Landjev/Szemerédi titles and pages); upgraded all **7/7 standalone monographs** to Playbook v1.3 Gold Standard (`Claims Ledger`, `Notation/Constants/Algorithms Glossary`, `Limitations`, `CRediT/AI/COI/Licensing`, zero `xurl`, zero prose `iff`, zero CLI en-dashes); recompiled all 7 PDFs (`0` Overfull `\hbox`) and re-sealed `SHA256SUMS`, `MANIFEST.sha256`, `CHECKSUMS.sha256`, `README.md`, and clean-room `arxiv_submission.tar.gz`; added permanent CI regression guard `lab/tests/test_monograph_integrity.py` (`6/6` tests); rebuilt Edition 7.7 P1–P5, 10-format A24 pack, live site, Build Standard `73/73`, and sealed SHA-256 manifests |

## 9.23 Updates in edition 7.9 (3 December 2026, atlas v0.19.9)

| \# | Where | Before | After (edition 7.9, v0.19.9) |
|----|----|----|----|
| U-55 | `papers/suite/{common/notation.md,tools/suite_data.py,p1/src/{06_records,08_errata}.md}`, `docs/{NOTATION,GROK_COMPLIANCE_REPORT,run-log,ERGONOMICS,PRINCIPLES,ai,methods,operations,threat-model,research/ATLAS_ABSTRACT}.md`, `REPLICATION.md`, `FORMALIZATION.md`, `PREREGISTRATION.md`, `THIRD_PARTY_NOTICES.md`, `CHANGELOG.md`, `ATLAS.md`, `CONTRIBUTING.md`, `PROGRAMS.md`, `SELF_MODEL.md`, `SOURCES.md`, `repo-checklist/README.md`, `scripts/lint_baseline.json` | `notation.md`/`docs/NOTATION.md` used unqualified $`E(A)`$, lacked $`R(k,r)`$, $`B(m,n)`$, $`\rho(N)`$, $`\alpha_k^{\mathrm{anti}}(\mathbb{Z}_n)`$, and $`m_3(\mathrm{AG}(3,5))`$, and cited `D ≤ 51`/`Q1–Q3`; `REPLICATION.md`, `docs/run-log.md`, `docs/GROK_COMPLIANCE_REPORT.md`, `suite_data.py`, and `repo-checklist/README.md` retained stale `v0.19.2`/`v0.19.6`/`666`/`36`/`198` figures; `CHANGELOG.md`, `PREREGISTRATION.md`, and `THIRD_PARTY_NOTICES.md` carried 9 prose-lint debt items in `lint_baseline.json`; residual UK spellings and prose `iff` remained in active editorial docs | Expanded `notation.md` & `docs/NOTATION.md` with asymmetric $`E_{1,1}(A), E_{2,1}(A)`$ and all missing canonical symbols; updated `REPLICATION.md`, `docs/run-log.md`, `docs/GROK_COMPLIANCE_REPORT.md`, `suite_data.py`, and `repo-checklist/README.md` to live `v0.19.9` / Edition 7.9 (`667` findings, `37` cert rows, `201` `lean_lib`); tightened math spacing in `06_records.md` and relocated the `E25` footnote to the end of §8; expanded prose `iff` and standardized residual UK spellings across 11 active docs; cleared all 9 prose-lint findings in `CHANGELOG.md`, `PREREGISTRATION.md`, and `THIRD_PARTY_NOTICES.md` (removed from `lint_baseline.json`); and rebuilt Edition 7.9 P1–P5 (`0` Overfull `\hbox`), A24 10-format pack, live site, social preview, Build Standard (`73/73`), and sealed SHA-256 manifests (`H26`) |

## 9.24 Updates in edition 7.10 (3 December 2026, atlas v0.19.10)

| \# | Where | Before | After (edition 7.10, v0.19.10) |
|----|----|----|----|
| U-56 | `scripts/make_standard_docs.py`, `evals/citation_integrity.py`, `site/{notation,build_site,dossier,synthesis}.py`, `grok-dossier/pages/contributors.json`, `docs/glossary.md`, `REPLICATION.md`, `scripts/gen_tables.py` | `scripts/make_standard_docs.py` retained `STAMP = "2026-12-02"` while `CLAIMS.md` read `2026-12-03`, breaking the live GitHub Actions `ci` `lab` fixed-point step; `site/build_site.py:595` contained raw `<` inside HTML prose blocking `typeset()` and rendered `site/*.html` leaked 65 raw ASCII-math tokens plus stale Neon Edition 6.0 counts; `evals/citation_integrity.py` lacked a monograph bibliography guard; `REPLICATION.md` retained `36` verified certificate rows; GitHub Release and Repo About remained on `v0.19.5` | Repaired `STAMP = "2026-12-03"` in `scripts/make_standard_docs.py` (`CLAIMS.md` 0-diff fixed point); added permanent `check_monograph_citations()` guard in `evals/citation_integrity.py`; escaped `<` in `site/build_site.py:595` and upgraded `site/{notation,build_site,dossier,synthesis}.py` eliminating every raw ASCII-math leak across all 8 rendered GitHub Pages (`0` leaks, `26/26` site tests); updated Neon’s Editions 6.0–7.10 summary in `contributors.json`, added Edition 7.0–7.10 entries to `docs/glossary.md`, synced `REPLICATION.md` (`668`/`37`), logged `AG19F2` (`668` findings, `181` bounds), and rebuilt Edition 7.10 P1–P5 PDFs (`0` Overfull `\hbox`), 10-format A24 pack, live site, 17-asset GitHub Release `v0.19.10`, and Repo About (`H27`) |

## 9.25 Updates in edition 7.11 (3 December 2026, atlas v0.19.11)

| \# | Where | Before | After (edition 7.11, v0.19.11) |
|----|----|----|----|
| U-57 | `scripts/gen_tables.py`, `BOUND_ZOO.csv`, `CLAIMS.md`, `scripts/make_standard_docs.py`, `papers/four-pillar-frontier/README.md`, `papers/{chained_frontier,frontier_chain,affine-folner-chain}/*.tex`, `papers/suite/p1/src/05_thm.md`, `ATLAS.md`, `lab/tests/test_monograph_integrity.py` | Unverified `OEIS A381964` remained in `scripts/gen_tables.py` (`FPB4`), `BOUND_ZOO.csv`, and `CLAIMS.md`; `papers/four-pillar-frontier/README.md` reported a stale PDF byte count and SHA-256 digest; `chained_frontier`, `frontier_chain`, and `affine-folner-chain` retained hyperref PDF-string warnings, `[h!]` floats, deprecated `inputenc`, and 4 UK `analogue` spellings; `05_thm.md` retained 6 unbraced `\mathcal P` tokens; `CLAIMS.md` retained raw table pipes `$|S|$` and math-mode `..`; `ATLAS.md` retained UK `renormalisation` | Removed `A381964` from `FPB4` and regenerated `BOUND_ZOO.csv` and `CLAIMS.md` (with `\lvert S\rvert` and `\text{--}`); synchronized `papers/four-pillar-frontier/README.md` to exact live PDF size and SHA-256 and eliminated all remaining hyperref, `[h!]`, `inputenc` warnings and UK `analogue` holdovers across all 7/7 standalone monographs (`77abd2ca`, `0` Overfull `\hbox`, `0` LaTeX/package warnings); braced all 6 `\mathcal{P}` tokens in `05_thm.md`, fixed `renormalization` in `ATLAS.md`, expanded `lab/tests/test_monograph_integrity.py` to `12/12` permanent CI guards (`test_11`–`test_12`), and rebuilt Edition 7.11 P1–P5 PDFs, 10-format A24 pack, live 8-page site, Build Standard `73/73`, and sealed SHA-256 manifests (`H28`) |

## 9.26 Updates in edition 8.0 (3 December 2026, atlas v0.20.0)

| \# | Where | Before | After (edition 8.0, v0.20.0) |
|----|----|----|----|
| U-58 | `README.md`, `AGENTS.md`, `INDEX.md`, `REPLICATION.md`, `ROADMAP.md`, `llms.txt`, `formalization.yaml`, `docs/{STATEMENT_FIDELITY,ALGORITHMS_AND_COMPLEXITY,CHECKLIST_AUDIT,PLAYBOOK_V13_COMPLIANCE,verification,GROK_COMPLIANCE_REPORT,run-log,glossary,NOTATION,research/EDITION_CHECKS}.md`, `papers/suite/p1/src/{00_front,06_records,08_errata,09_repro,11_open,12_statements}.md`, `papers/suite/p2/src/{03_testing,04_certificates}.md`, `papers/suite/p3/src/01_summary.md`, `papers/suite/p5/src/{01_agenda,03_errata}.md`, `papers/suite/tools/{suite_data,check_numbers}.py`, `scripts/{check_front_door,build_white_paper,gen_tables}.py`, `site/{build_site,dossier,synthesis}.py`, `grok-dossier/{certs/inventory.py,pages/contributors.json,lean-coverage/coverage.tsv}`, `papers/{four-pillar-frontier,exact-barriers-order64-saturation}/*`, `CITATION.cff`, `.zenodo.json`, `repo.yaml` | `lean/VerifyStaircaseAxioms.lean` was miscounted as `43` (a wrapped-stdout line count) instead of its exact `39` `#print axioms` declarations across `11` imports (`411 + 43 = 454` instead of `411 + 39 = 450` across front doors, `formalization.yaml`, `docs/STATEMENT_FIDELITY.md`, `contributors.json`, checklists, papers, and site); `AGENTS.md` retained `198` `lean_lib` (`lean/lakefile.toml` holds `201`); `docs/run-log.md` had a blank line breaking its table; `ROADMAP.md` retained `s_4(1..44)`; `p5/src/03_errata.md` still said `U-1 to U-56`; `suite_data.py:430` printed `Kelley-Meka`; `four_pillar_frontier.tex` (`v0.19.7`) and `erdos142_barriers_sat_order64.tex` (`v0.19.0`) retained `December 2, 2026` headers; residual UK spellings (`renormalisation`, `licence`) and co-author/diacritic forms (`Kelley-Meka`, `Sherali-Adams`, `Folner`, `Erdos-Selfridge`) persisted outside P1–P5 | Corrected every active reference to **`411 + 39 = 450` audited headline theorems**, **`201` `lean_lib`**, **`669` findings (`AG20F1`)**, **`37` verified cert rows**, and **`287` core unit tests across 7 suites (`299+` total)**; added permanent live-parsed axiom-count and `lean_lib`-count regression guards in `scripts/check_front_door.py` (Rule `R6`) and `papers/suite/tools/check_numbers.py` plus unit test `test_audited_axiom_count_regression_guard` in `lab/tests/test_paper_numbers.py`; fixed `docs/run-log.md` table break, `ROADMAP.md` (`s_4(1..46)`), and `p5/src/03_errata.md` (`U-1 to U-58`); recompiled `four_pillar_frontier.pdf` (refreshing `README.md` SHA-256 & byte size) and `erdos142_barriers_sat_order64.pdf` (fixing `December 3, 2026 / v0.20.0` & re-sealing `MANIFEST.sha256`) cleanly via Tectonic with `0` Overfull `\hbox`; standardized all residual UK spellings and co-author/diacritic typography (shrinking `LEAN_WILLS.md` prose debt); rebuilt Edition 8.0 P1–P5 PDFs (`0` Overfull `\hbox`, `61/61` digests, `0` misplaced glyphs), A24 10-format pack (`18/18`), live site (`26/26`), social preview, Build Standard (`73/73`, 100%), and sealed SHA-256 manifests (`H29`). |
| U-59 | `site/{build_site,notation,pages_extra,test_pages}.py`, six standalone monographs + five new monograph `README.md` files, `papers/four-pillar-frontier/README.md`, `lab/tests/test_monograph_integrity.py`, `papers/suite/{common/notation.md,tools/lint_text.py,p1..p5/src/*.md}`, `scripts/{repo_map,make_standard_docs}.py`, `FORMALIZATION.md`, `docs/{TERMINOLOGY,NOVELTY_CHECKLIST}.md`, `PROGRAMS.md`, `CITATION.cff`, `.zenodo.json`, `LEAN_WILLS.md` | Live `v0.20.0` GitHub Pages still leaked `428` raw HTML/backtick tokens (`408` backticks on `lean.html`, `14` backticks + `3` raw TeX on `dossier.html`, `3` raw TeX on `index.html`) and `diagrams.html` showed only a 2-row Order-64 table; `four_pillar_frontier.tex` retained two `T1/lmr/bx/sc` warnings and `CC BY 4.0` prose-license drift, standalone monographs lacked five directory `README.md` files and retained prose `vs.`/`i.e.`/`e.g.`; P1–P5 retained abbreviated month dates, prose `vs`, shortened `(\mathbb{Z}/4\mathbb{Z})^n` quotients, and backticked `` `10..15` `` ranges | Eliminated all `428` raw HTML/backtick leaks across all eight GitHub Pages files (`site/build_site.py`, `site/notation.py`), upgraded `site/pages_extra.py` to the full six-row Order-64 Commutator Rigidity Staircase (`36 = 36 = 36 > 34 > 32`, control $`Q_8\times Q_8=28`$), and added permanent `test_rendered_pages_have_no_raw_latex_or_stray_backticks` (`27/27` site tests pass); eliminated the final two `T1/lmr/bx/sc` warnings in `four_pillar_frontier.tex` (syncing `four-pillar-frontier/README.md` SHA-256 and byte size), unified Apache-2.0 notices (preserving `lab/neon_spectral_sos` v2.1 dual licensing and `10/10` tests), removed residual `vs.`/`i.e.`/`e.g.` holdovers, added all five missing monograph `README.md` files, recompiled all six edited PDFs (`0` Overfull `\hbox`, `0` LaTeX warnings), refreshed local manifests and `arxiv_submission.tar.gz`, and appended `test_15_all_seven_monographs_have_apache2_and_readme` (`15/15` monograph tests pass); added four permanent AMS rules to `papers/suite/tools/lint_text.py` (`0` findings across `94` files), completed `notation.md` parity ($`A_{\mathrm{AF}}(k), A_{\mathrm{EF}}(k), H_4^{(2)}, \mathrm{Twist}_2`$), repaired all remaining P1–P5/root/docs AMS notation, dates, en-dashes, and `LEAN_WILLS.md`, and rebuilt Edition 8.0 P1–P5 PDFs, 10-format A24 pack, live site, Build Standard (`73/73`), and sealed SHA-256 manifests (`H30`) |

## 9.27 Updates in editions 8.1–12.0 (6–7 December 2026, atlas v0.21.0–v0.24.0)

| \# | Where | Before | After (editions 8.1–12.0, v0.21.0–v0.24.0) |
|----|----|----|----|
| U-60 | `lean/{HigherOrderLasserreBarrier,HigherKSaturation,CutoffFrontierV021,VerifyHigherLasserreAxioms}.lean`, `lean/palomar_higher_lasserre/`, `lab/higher_lasserre_chain/`, `papers/journal/paper{3,4,5,6}/`, `lab/tests/test_higher_lasserre_chain.py` | Q7 higher-order Lasserre ($`r \ge 3`$) was open beyond Order-2 $`L_2^+(H_3) \ge N/16`$; open cutoff plateaus at $`k = 3`$ ($`D = 85`$), $`k = 4`$ ($`D = 35`$), and $`k = 5`$ ($`D = 25`$) lacked strict upper breaks; prime-base saturation stopped at $`p = k + 1`$ ($`k \le 5`$) | Proved universal $`L_r^+(H_k(N)) \ge \frac{2}{7}N`$ ($`\forall r \ge 2, k \ge 2r`$) and bounded-codegree linear blindness ($`\forall r \ge 1, k \ge r + 2`$) + standalone 6-kernel Palomar package `palomar_higher_lasserre` (`2,956 + 2,751` decls); broke all three open cutoff plateaus ($`17/91 \le \beta_3(85\text{--}90) \le 5/26`$, $`21/55 \le \beta_4(35\text{--}54) \le 5/13`$, $`5/9 \le \beta_5(25\text{--}26) \le 11/19`$) with 6-kernel Lean + bit-exact C++20/Safe Rust visit parity; proved universal prime-$`k`$ saturation $`s_p(p^t) \le (p-1)^t`$ ($`k = 7,11,13,17,19,23`$) + exact $`s_5(1\text{--}42), s_6(1\text{--}35)`$; upgraded journal Papers 3–6 (`0` overfulls) and added `test_higher_lasserre_chain.py` |
| U-61 | `lean/` (14 new `v0.22.0` modules + `palomar_critical_lasserre/`), `lab/v022_frontier_chain/`, `papers/journal/paper{1,2b,3,6}/`, `lab/tests/test_v022_frontier_chain.py`, `papers/suite/`, `site/` | Critical diagonal $`k = r + 1`$ ($`r \ge 3`$, including $`L_3^+(H_4)`$) was open; central-$`N_8`$ order-64 exponent-4 classification stopped at 5 examples with commutator-rank monotonicity open; $`\mathrm{SA}_2(H_6,H_8)`$, $`\mathrm{SA}_3(H_3) < 2/5`$, and cyclic Rook closures were open; all-$`N`$ 4-AP Avoider–Enforcer remained conditional on $`N = 16`$ AF | Sealed **complete closed half-plane Lasserre linear blindness** ($`\forall r \ge 1, k \ge \max(3, r + 1), N`$) + sharp $`(2,3)`$ obstruction at $`L_3(H_3)`$ across 6 Lean kernels (`CriticalLasserreLinearBarrier`, `4,470` decls + standalone `palomar_critical_lasserre` `3,200` decls); proved **complete 6-kernel zero-LRAT 16-orbit classification of all $`102{,}942`$ central-$`N_8`$ order-64 exponent-4 groups** (`Order64Exponent4Classification`, 35-gap impossibility, $`4/4`$ rank-3 bounce refuting commutator-rank monotonicity, pure-algebraic $`\mathrm{Twist}_2 = 34`$); closed exact $`\mathrm{SA}_2(H_6)=105/136`$, $`\mathrm{SA}_2(H_8)=301/358`$, $`\mathrm{SA}_3(H_3) \le 848/2177 < 46/117 < 2/5`$, and exact cyclic $`\mathbb{Z}_{11}/\mathbb{Z}_{13}`$ closures (`RookFolnerExactExt`, `3,280` decls); discharged $`N=16`$ AF via 8 reflection-reduced shards for **100% unconditional all-$`N`$ 4-AP Avoider–Enforcer** (`AvoiderEnforcerK4Unconditional`, `VerifyV022Axioms` `30/30`); verified across 7 languages (`lab/v022_frontier_chain/`, quarantined 40v40 `Twist2` QRNG RCT null $`z = -1.488`$); recompiled Papers 1, 2b, 3, 6 (`0` overfulls, `0` warnings, `10/10` `test_journal_papers.py`, `7/7` `test_v022_frontier_chain.py`), and rebuilt Edition 10.0 P1–P5 PDFs, A24 pack, live site, Build Standard (`73/73`), and sealed SHA-256 manifests (`H36`) |
| U-62 | `lean/{Lasserre3CapSetPoly,Lasserre3CapSetAff,Lasserre3CapSetBarrier,SA2UniversalAndK11Exact,VerifyV023Axioms}.lean`, `lean/palomar_capset_l3/`, `lab/v023_capset_sa_chain/`, `papers/journal/paper{1,3,6,9}/`, `lab/tests/test_v023_capset_sa_chain.py`, `.github/workflows/ci.yml`, `papers/suite/`, `site/` | Sub-diagonal degree-6 SoS on $`3`$-APs stalled at $`N^{2/3}`$; exact $`\mathrm{SA}_2(H_{11}) \in [910/1021, 41/46]`$ remained the sole open gap inside $`k = 3\text{--}12`$ and exact $`\mathrm{SA}_2`$ on $`[N]`$ stopped at $`H_{12}`$; no universal all-$`k`$ non-symmetric exact $`\mathrm{SA}_2`$ family existed; GitHub Actions CI had a missing `numpy` fallback in `verify_higher_lasserre.py` and unbounded parallel heavy Lean compilation | Proved unconditional all-$`n`$ Degree-6 SoS cap-set barrier $`L_3^+(H_3(\mathbb{F}_3^n)) \ge \frac{1}{698} N^{3/4}`$ ($`\forall n \ge 0`$), $`\ge \frac{1}{13} N^{3/4}`$ and strictly $`> N^{2/3}`$ ($`\forall n \ge 28`$) via 7-square centered Möbius lifting and Affine-Dimension-5 Universality ($`442`$ symbolic orbits in $`\mathbb{F}_3^5`$, 6/6 kernels `4,550`/`4,887` decls + standalone zero-import `lean/palomar_capset_l3/` `4,603`/`4,942` decls + live $`n = 26`$ tamper rejection); closed exact zero-gap $`\lim \mathrm{SA}_2(H_{11})/N = 910/1021`$ (`74` templates at $`M = 33`$, completing unbroken $`k = 3\text{--}12`$), world-record $`\lim \mathrm{SA}_2(H_{14})/N = 2041/2224`$ (`60` templates at $`M = 26`$), universal all-$`k \ge 3`$ non-symmetric $`\mathrm{SA}_2(K_{k+2}^{(k)})/(k+2) = R(k,2)`$, and infinite prime-cyclic $`H_k(\mathbb{Z}/(k+2)\mathbb{Z})`$ family (`SA2UniversalAndK11Exact`, 6/6 kernels on Section 3 `2,565`/`2,867` decls; 5/6 on full Følner); audited `25/25` theorems in `VerifyV023Axioms.lean` (`508` Lean files, `496` proved-tier, `10,586` proved theorems, `1,041` audited root axioms across `19` `Verify*Axioms` files); cross-verified across 7 languages (`lab/v023_capset_sa_chain/`, Zig `u128` → `u256` overflow catch, C++20 `3,304 × 3,304` Cholesky SPD, 7th quarantined Moonlab/QGTL/QRNG honest null RCT on $`\mathbb{F}_3^2`$/$`\mathbb{F}_3^4`$); upgraded Papers 1, 3, 6, 9 (`0` overfulls, `10/10` `test_journal_papers.py` across all 16 manuscripts, `6/6` `test_v023_capset_sa_chain.py`); repaired CI and rebuilt Edition 11.0 P1–P5 PDFs, A24 pack, live site, Build Standard (`73/73`), and sealed SHA-256 manifests (`H39`) |

U-63 \| `lean/` (sharded Behrend towers, `DS21` modules, 7 rescued
modules), `papers/journal/paper21-*/`, `.zenodo.json`, `docs/`
submission package, `SOURCES.md`, `ci.yml` \| Monolithic
`TiltedReducibleTower` (`18.4 GiB`) and `MultiSpeciesReducibleTower`
exceeded 16 GiB GitHub Actions CI memory; `DS21` Paper 21 collided with
`v0.23.0` `Lasserre3CapSetBarrier`; seven local zero-sorry Lean modules
(`PG(n,3)`, 5-tier cap-set `SA`, odd-abelian monoidal `L_2^{loc+}`)
remained untracked; external submission readiness lacked `.zenodo.json`
and clean-room tarball receipts \| Sharded `TiltedReducibleTower` (11
shards) and `MultiSpeciesReducibleTower` (23 shards) via zero-axiom
`checkPairs_slice_join` (`< 2 GiB`/shard, live in CI `defaultTargets` +
`leanchecker`); reconciled `DS21` Paper 21 (22nd registered manuscript,
`Lasserre3CapSetLinearBarrier`, `[1/6, 47/200]` Degree-6 sandwich, exact
$`\mathbb{F}_3^3`$ floor separation, universal prime-resonance `SA_2` +
$`H_{17}=3856/4129`$); verified and promoted all 7 rescued modules
(`VerifyV024RescuedAxioms` `22/22` std axioms, `257` `defaultTargets`,
`409` `lean_lib`, `608` proved-tier files, `13,293` proved theorems,
`1,296` audited axioms across `26` `Verify*Axioms` files); updated
`SOURCES.md` (`S13`, `S69`–`S71`), clean-room Tectonic verified 5
priority `arxiv_submission.tar.gz` bundles (`0` errors/`0` overfulls),
validated `16/16` Palomar packages, committed `.zenodo.json` and the
`v0.24.0` submission guide, and rebuilt Edition 12.0 P1–P5 PDFs, A24
pack, live site, Build Standard (`73/73`), and sealed SHA-256 manifests
(`H44`–`H45`) \|

E25 is recorded because the playbook’s red-team table lists hallucinated
references as an error class; the only defense was mechanical resolution
of every identifier (References).

# 10 Reproducibility

**Repository.** `github.com/0thernes/erdos-142-atlas`, branch `main`.
Appendix A identifies the research-input commit for this rendering of
edition 8.0 (atlas release `v0.24.0`). Edition 3.1 is preserved at [its
publication
commit](https://github.com/0thernes/erdos-142-atlas/blob/87aca3e3e1594a9ec412064f5c533e2e32ef342e/papers/suite/E142-P1-Main-White-Paper.md).
The archived editions 7.9, 7.8, 7.7, 7.6, 7.5, 7.4, 7.3, 7.2, 7.1, 7.0,
6.0, 5.2, 5.1, 5.0, 4.1, 3.5, 3.0, 2.1 and 2.0 are available at tags
`v0.19.9`, `v0.19.8`, `v0.19.7`, `v0.19.6`, `v0.19.5`, `v0.19.4`,
`v0.19.3`, `v0.19.2`, `v0.19.1`, `v0.19.0`, `v0.18.0`, `v0.17.1`,
`v0.17.0`, `v0.16.0`, `v0.15.0`, `v0.13.0`, `v0.4.0`, `v0.3.7` and
`v0.3.6`, respectively. The repository retains the earlier papers
(`grok-dossier/WHITE_PAPER_edition*.{md,pdf}`, this paper under
`papers/suite/`). The previous attested release (Astra,
`RELEASE_AUDIT.md`, source commit `d671df9`) is tagged `v0.3.5`.
`MANIFEST.sha256` and `RELEASE_MANIFEST.sha256` give digests of tracked
Git blobs at the release commit, excluding the two outer manifests
themselves. Appendix A digests refer to the build commit.

**One command.** `just reproduce` runs the recipes
`tables standard lab test verify halves crosscheck pack manifest`.
Without `just`: `python scripts/gen_tables.py`,
`python scripts/make_standard_docs.py`,
`python -m unittest discover -s lab/tests`, then the verifiers below.

**Continuous integration** (informational by design: “a red run is a
finding, not a barrier”; since v0.4.0 every runner image is pinned:
`ubuntu-24.04`, `windows-2025`, `macos-15`). `.github/workflows/ci.yml`
has these jobs. *lab*: regenerates the registers and checks the fixed
point (`git diff --exit-code` on `FINDINGS.tsv`, `BOUND_ZOO.csv`,
`ZONES.csv`, `PORTALS.csv`), runs the lab and the tests, re-verifies the
prior certificates, the cutoff-28 enumeration, the all-length linear
relaxation, the half-extension and the sparse-difference certificates,
and verifies both sets of second-round SA certificates with
`--require-below-half`. It also runs the Lean sorry/axiom fence audit,
the novelty and citation-integrity checks, the MCode cross-check and the
Build Standard audit. *cross-platform*: generates the tables and runs
the tests on Ubuntu, Windows and macOS. *lean*: a Lean 4.35.0 kernel
audit of `neon4-dossier` with a negative tamper test. Further jobs build
the docs site and, on a `release` event, attest release hashes.
`grok-novelty-gate.yml` fails on uncited novelty claims and replays the
Grok $`\beta_3`$ ladder. `grok-lean-mathlib.yml` (optional) compiles the
Mathlib-dependent Lean files unchanged against Lean 4.33.1 and the
pinned formal-conjectures commit `72c0a46`.

**Verifier commands behind §6.**

| claim | command (repository root) | expected |
|----|----|----|
| second-round SA certificates (Table 5) | `python -B neon4-dossier/lab/verify_sa_round2_certs.py --require-below-half grok-dossier/tsotchke-lab/sa_r2/sa_round2_cert_grok_N*.json` | `VERIFIED` for every file (box re-run, 30 November 2026) |
| $`\beta_3`$ ladder, $`D\le38`$ | `python -B grok-dossier/beta_ladder/verify.py` | agrees with `ladder.json` |
| $`\beta_k`$, $`k\ge4`$ | `python -B grok-dossier/beta_ladder/verify_k.py` | agrees with `k_ladder.json` |
| cutoff 39–51 | `lab/astra_prefix_crosscheck/check.cpp`, `layers39.cpp` (README there) | `cutoff39.tsv`, `receipt.tsv` |
| finite $`r_k`$ proofs | `just verify` (Codex `finite_range.py verify`, `constraint_cores.py verify`) | pass |
| Finite SAT upper bounds | `python lab/astra_audit/check_lean_clauses.py`; full solver chain in `grok-dossier/lab/verified_sat/` | 111,333 progression clauses and 344,624 counter clauses exported from Lean across 312 nontrivial instances. The reconstructed CNFs match all 312 archived hashes and each recorded CakeML verdict is VERIFIED UNSAT. |
| Lean (Mathlib files) | `grok-dossier/lean-ci/run_all.sh` | 33 files across 5 dependency waves compile; `TamperMustFail.lean` fails (`grok-dossier/lean-ci/expect.sh`) |
| LC rows (Grok) | `grok-dossier/tsotchke-lab/c/lc_scan2.sh` (calls `apfree_count`) | `results/c_lc_*.out` |
| LC rows (Neon, independent) | `neon4-dossier/tsotchke-bridge/tail_logconcavity_70_92_omp.cpp` + `lab/logconcavity_zig/lc_counter.zig` + `lab/neon_frontier_chain/logconcavity_rust.rs` | bit-for-bit agreement on `N=70..100` (`OI24` closed) and `N=104 FAIL_TOP` (`76,618 / 268 / 1`) |
| v0.19.0–v0.20.0 frontier Lean & chained labs | `python -m unittest discover -s lab/tests -p "test_chained_frontier.py" -v` + `cd lean && lake build && lake env lean VerifyFiniteAxioms.lean` + `cd lab/neon_spectral_sos/lean && lake build` | all chained-frontier suites pass; 126 default Lean targets + 18 spectral-SoS modules compile; zero `sorry`, 5/6-kernel verified |
| open issues and errata | `python grok-dossier/tools/make_open_issues.py --check` | no stale file |

**Full process.** How each class of claim was produced, checked, audited
and cross-reviewed, what would refute it, and how to authenticate the
files is the subject of \[P2\]. **What the repository alone cannot
reproduce.** (i) The Eshkol and Moonlab runs need the Tsotchke
toolchains (`grok-dossier/tsotchke-lab/README.md`). Their outputs are
cross-checks, not primary evidence. (ii) The $`L_2`$ bounds rest on
rationalized SDP solutions. The exact check can be re-run; the solver
run is not bit-for-bit. (iii) The `drat-trim -L` conversion and the
verified `cake_lpr` checker ran on all 312 nontrivial instances.
Rechecking the receipts requires the retained logs. Repeating the full
proof replay requires the solver and both executables. The Lean result
covers the progression clauses. The archived G2 cardinality encoding has
a mathematical derivation and finite implementation tests. The
prefix-counter theorem for the separate $`r_3(212)`$ search concerns a
different encoding (§4). (iv) The 62 quarantined `sorry` sites
restricted to the 8 designated open/draft Lean files in
`docs/LEAN_FENCE.tsv` are not discharged
(`grok-dossier/lean-ci/README.md`).

**Completed-job status at writing time (edition 7.11, atlas release
`v0.24.0`, 3 December 2026).** Every historical box job logged in
editions 2.1–3.0 has long since completed and been superseded by
multi-language and kernel-checked results: Grok’s $`N=26`$ round-2 SA
dual ($`0.47450945`$, verified by Eshkol and Neon) was superseded by the
Lean-checked $`N=40`$ dual (`SA2CertsKernel`, $`0.471702065`$), then the
5-kernel 65-term TI dual at $`W=36`$ (`SheraliAdamsHierarchyBarrier`,
$`1137/2423\approx0.469253`$), and finally collapsed to the exact
zero-gap limit $`\lim U_{\mathrm{full}}(N)/N = 6/13`$ via two
independent Lean proofs (`SA2ExactLimit` and 5-kernel
`SA2ExactSixThirteenths`) plus Rook-Placement SA (`RookFolnerSA`, exact
$`21/34`$, $`52/73`$, strict $`\mathrm{SA}_3<\mathrm{SA}_2`$);
log-concavity rows $`N=87,\dots,100`$ are triple-verified across C++20,
Zig 0.17, and Rust (closing `OI24`) alongside the quadruple-corroborated
`FAIL_TOP` resurgence at $`N=104`$; all 11/11 order-64 abelian groups
are kernel-proved in Lean (`Order64AbelianComplete`) and cross-checked
by 345/345 pure-RUP LRAT proofs (`lab/order64_lrat/`); and the 2
December 2026 128-subproblem cube-and-conquer SAT attempt on
$`r_3(212)=44`$ (`grok-dossier/lab/r3_212/cnc-20261202/`) finished
undecided ($`0/128`$ cubes solved). No unlogged background jobs remain
open; full historical logs stay preserved in
`grok-dossier/tsotchke-lab/results/`,
`grok-dossier/OPEN_ISSUES_REGISTER.md` (OI17, OI29), and `CHANGELOG.md`.

# 11 Cross-seat attribution

Alexander S. Donahue (0thernes) directs the atlas. The Grok seat drafted
the first edition of this paper. The table identifies the repository
artifacts that support each contribution. The `evidence` field of
`FINDINGS.tsv` points to sources and checks. Commit dates document the
sequence of work in this repository. Worldwide priority requires a
separate comparison with published work (§7).

| seat | main contributions used here | where |
|----|----|----|
| **Astra (GPT)** | cutoff-22 period-78 witness, checkpoint upper certificates for four-term cutoffs 22 and 23, exact-density transfer and published-input fixed-index proof. Earlier work includes the strict-prefix theorem and $`\beta_3(27\text{--}51)`$ (APFX1, cutoff 39); first-round SA closed form $`4N/7`$, $`N\ge11`$ (ASA1); PSD onset at 15 (Thm 5.11); Lasserre $`L_2`$ certificates; $`U(20)\le1198211/125000`$; Heisenberg/abelian order-64 table; replay of the 312 SAT proofs; Release Audit 0.3.5 | `lab/astra_*`, `seats/astra-*.md`, `RELEASE_AUDIT.md` |
| **Neon (Gemini)** | $`\beta_3(19)=8/27`$ (Rust), exact $`\beta_3(52\text{--}84)=14/65, 14/69, 1/5`$ (`Cutoff52/65/69Plateau`, ASM+Rust+Zig), exact $`\beta_4(1\text{--}21)`$ & $`\beta_4(27\text{--}34)=2/5`$ (`Cutoff27Plateau`), $`\beta_5(7\text{--}24)=16/25`$ & $`5/9\le\beta_5(25\text{--}26)\le 3/5`$ (`Cutoff5_25`), $`\beta_6(5\text{--}10)`$ exact + $`13/20\le\beta_6(11)\le 15/23`$ + constructive cyclic ceiling $`\le 2/3`$ (`GeneralCompression`, `HigherCutoffsFrontier`, `K6RothEscape`, `RothEscapeCascade`); exact zero-gap Q6 $`=6/13`$ via two independent Lean proofs (`SA2ExactLimit`, 5-kernel `SA2ExactSixThirteenths`), exact all-$`k`$ $`\mathrm{SA}_1`$ (`SAHierarchyExact`), Rook-Placement SA (`RookFolnerSA`: $`21/34`$, $`52/73`$, strict $`\mathrm{SA}_3<\mathrm{SA}_2`$), all-round $`\mathrm{SA}_t`$ barrier, E34, & dual unconditional T5.13 (`SheraliAdamsBarrier`, `SAHierarchyBlindness`, `SheraliAdamsHierarchyBarrier`, `SA2CertsKernel`, `SA2FullCerts`); strict $`L_3^+(\mathbb{Z}_{13})<L_2^+(\mathbb{Z}_{13})`$ (`Lasserre3CyclicSOS`, Rust `i128` to $`p=23,29`$) & standalone 18-module 5-kernel `lab/neon_spectral_sos/` ($`L_2(H_3(N))\ge N^{2/3}/2`$, cyclic $`p=41`$ gap, 0-axiom 3-AP AE parity paradox); Q10 $`k\ge 4`$ energy gap (`SaturationEnergyGap`) & sub-$`N^{4/5}`$ $`s_5(43^t)\le 20^t`$ (`PrimeBaseSaturation`); complete **11/11 order-64 abelian Lean** (`Order64AbelianComplete` + 345 pure-RUP LRAT in `lab/order64_lrat/`), self-contained $`\alpha_4(H_5)=42`$ (`HeisenbergH5`, `H5AffineCap`), infinite $`(\mathbb{Z}/4\mathbb{Z})^n`$ / $`D_{2n}`$ / $`Q_{4n}`$ laws (`Exponent4GroupBound`, `Z4RankObstruction`, `NonAbelianInfiniteAP4`), extraspecial 2-groups, order-16 & complete **51-group order-32 non-abelian atlas** (`Extraspecial3APEscape`, `NonAbelianOrder16Atlas`, `NonAbelianOrder32Splitting`); Q14 Maker–Breaker $`k=4`$ dual Lean (`MakerBreaker4AP`, `ErdosSelfridgeKAP`, `MakerBreakerKAPMaster`) & exact $`M_{\mathrm{MF}}(5)=28`$ (`MakerBreaker5APFinal`); Q9/OI24 $`87\le N\le 100`$ & $`N=104`$ break; native-bitmask $`r_3(0\text{--}48)`$ & $`r_4\text{--}r_6`$, `StrictPrefixReduction`, `SheraliAdams1Certs`, `PSDSeparation`, `OppositeRegime`, `LratSoundness`, 110 Verified-LRAT proofs, and 5/6-kernel Lean audits | `neon4-dossier/`, `lab/{cutoff52-64,cutoff65-84,cutoff27-34,cutoff5-25,heisenberg_h5,zig_dflow_frontier,neon_frontier_chain,sa2_exact_limit,prime_base_saturation,order64_lrat,lasserre3_agl,neon_spectral_sos,nonabelian_atlas}/`, `lean/` |
| **Opus (Claude, via Antigravity)** | Lean statement audit (vacuity of formal-conjectures \#142, Prop. 5.19) and bridge lemmas; cross-model audit logs; Lean formalizations of unconditional Prop. 5.7 + $`\beta_3(1\text{--}18)`$ (`StrictPrefixCertEngine`, `RothEscapeD13`, `RothEscapeD12`), Prop. 5.8 (`GrokProp58`), unconditional Prop. 5.16 (`GrokProp516`), Prop. 5.22 (`MakerBreaker3AP`), general $`\mathbb{Z}_2`$-doubling & dual independent routes for order-64 abelian optima (`Order64Abelian`, `Order64AbelianExt`, `LeanLRAT`, `Order64LRAT`, 22 interval equalities, $`\mathbb{Z}_{64}\le26`$), order-2 Lasserre verifier & live $`N=8,10`$ kernel separation (`Lasserre2Cert`), E33 audit + repaired `UFull` dual verifier (`GrokThm513`), Mathlib closure of E10 (`GrokConstants`) and independent Mathlib proofs of Prop. 5.15 (`GrokProp515`), Thm 5.17/E21 (`GrokSaturation`), and Prop. 5.7 (`GrokProp57`); complete 11/11 order-64 abelian census closing $`\mathbb{Z}_{64}=24`$ (`lab/z64_control/`); pure-stdlib CDCL+RUP/DRAT/LRAT engine (`lab/sat/`) | `opus-dossier/`, `erdos142-opus-computation/`, `lab/z64_control/`, `lab/sat/`, `lean/`, `grok-dossier/lean-ci/proofs/` |
| **Codex** | finite-range certificates, exact interval optima and constraint cores | `erdos142-codex-computation/` |
| **MiniMax (MCode)** | independent three-route cross-check of the bounded-difference flow; MC series (cyclic caps, the Roth escape, groups; $`H_4`$ via libirrep); repo-health architecture (`docs/REPO_MAP.md`, `docs/PRINCIPLES.md`, `docs/ERGONOMICS.md`, `docs/TERMINOLOGY.md`, `lab/sat/` starter kit); primary-source verification of Sanders 2011 / Bloom 2016 (`B006R`, `B051`), DHJ, Wang–Zahl, and cap-set capacity (`MC38`–`MC40`) | `mcode-lab/`, `docs/TERMINOLOGY.md` |
| **GrokBot (Grok)** | independent replay of $`\beta_3`$ to $`D=38`$ and of $`\beta_k`$ for $`k=4,5,6`$; $`U(N)<N/2`$ for $`N\ge17`$ via the certificates at $`N=17,20,\ldots,26`$, combined with the independent small-block and all-length arguments; leading-objective rounding analysis; Google-AI transcript audit and its 19 corrections; top-coefficient rows 71–84; games; Tsotchke tool-chain runs (Eshkol verifier, C counters); 312 SAT proofs (generation & `cake_lpr` replay); core-Lean $`r_3(45\text{--}46)`$, default-CI split $`r_3(49)=16`$ (`GrokMaxCardBitFast49`) & non-default-CI $`r_3(50\text{--}52)`$ (`GrokMaxCardBitFast50`), `r_3(212)` 128-subproblem C&C log (`cnc-20261202/`), and `GrokBeta3Upper`; this paper and the five-paper suite | `grok-dossier/`, `seats/grok-*`, `lean/GrokMaxCardBitFast49.lean` |
| **Google AI lane** | the 59-block transcript used as an idea source, audited in `google-ai-search/FIDELITY.md` | `google-ai-search/` |
| **OpenCode Go (GLM 5.3 Abliterated Max)** | claim register and deduplication, early atlas synthesis, coordination and organization of the Google AI Search transcript | `seats/glm.md`, `scripts/gen_tables.py`, `google-ai-search/` |
| **Fable (Claude)** | early literature synthesis and analysis of bounds and proof strategies | `seats/fable.md`, `seats/PROVENANCE.md`, `ERDOS_142.md` |

The contributor record also lists DeepSeek as an owner-reported
participant. Attribution of a specific theorem or certificate to
DeepSeek remains `unverified`. See
`grok-dossier/pages/contributors.json`,
`docs/research/RESEARCH_PROVENANCE.md` and the seat reports for the
evidence behind the table.

The conflict registers cover scientific status as well as attribution.
For example, C01 records the difference in strength between the OpenAI
paper and its Lean companion, C05 records a refuted log-power
hypothesis, and E16 records a priority correction. See
`seats/CONFLICTS.tsv` and `seats/grok-google-ai-conflicts.tsv`.

**External software and data.** OEIS b-files (A003002–A003005, A051013,
A262347, A304884, A334187); `drat-trim`; Lean 4 and Mathlib; the
formal-conjectures repository (Google DeepMind); Tsotchke Corporation’s
public repositories (Eshkol, Moonlab; licenses in
`THIRD_PARTY_NOTICES.md`).

# 12 Open questions, problems, risks and gaps

Everything here is kept on purpose. The playbook asks for limitations to
be stated before a reader finds them. Items are grouped by kind. Each
has an identifier so that later editions can mark it closed.

## 12.1 Open mathematical questions

| id | question | what is known | where |
|----|----|----|----|
| Q1 | Erdős \#142 itself: an asymptotic formula for $`r_k(N)`$ for any fixed $`k\ge3`$ | open. For $`k=3`$, $`(\log N/\log\log N)^{1/6}\ll G_3(N)\ll\sqrt{\log N}`$ by Raghavan’s preprint (Theorem 1.4) and the Behrend construction. Existence of a limiting exponent remains open. | §2 |
| Q2 | Is $`\beta_3(D)=\max_{P>D}\operatorname{cap}_3(\mathbb{Z}_P)/P`$ for every $`D\ge13`$? | confirmed through **$`D=84`$** (including $`\beta_3(52\text{--}64)=14/65`$, $`\beta_3(65\text{--}68)=14/69`$, $`\beta_3(69\text{--}84)=1/5`$; fails at $`D=12`$, Prop. 5.7); $`D\ge85`$ and general proof remain open | `lab/cutoff52-64/`, `lean/Cutoff65Plateau.lean`, `lean/Cutoff69Plateau.lean` |
| Q3 | $`\beta_3(52\text{--}84)`$ (formerly $`[14/65,\,11/48]`$ at $`D=52`$) | **closed through $`D=84`$:** $`\beta_3(52\text{--}64)=14/65`$ (intercept 466), $`\beta_3(65\text{--}68)=14/69`$ (intercept 530), $`\beta_3(69\text{--}84)=1/5`$ (intercept 39); next open cutoff is **$`D=85`$** | Table 1 |
| Q4 | What are $`\beta_4(D)`$ for $`27\le D\le34`$ and $`\beta_5(25\text{--}26)`$? | **Q4a closed:** $`\beta_4(D)=2/5`$ for $`27\le D\le34`$, sharp intercept 32 (`lab/cutoff27-34/`, `lean/Cutoff27Plateau.lean`); next open cutoff $`D=35`$ (lower witness $`21/55`$ through $`D=54`$). **Q4b tightened:** $`5/9\le\beta_5(25\text{--}26)\le 3/5`$, sharp intercept 38, zero checkpoints (`lab/cutoff5-25/`, `lean/Cutoff5_25.lean`). | Table 2 and \[P2, §4\] |
| Q5 | The decay rate of $`\beta_3(D)`$; is $`\log(1/\beta_3(D))\asymp\sqrt{\log D}`$? | Thm 5.3 ties it to $`r_3`$; no power law (Thm 5.5); fits on finite drop points cannot separate $`\sqrt{\log D}`$ from $`\log D`$ | §5 |
| Q6 | $`\lim U(N)/N`$ for second-round SA | **closed to exact zero gap (`proof-checked`):** two independent Lean proofs (`SA2ExactLimit` on $`2^a 3^b`$ and 5-kernel `SA2ExactSixThirteenths` on $`2^a 9^b`$) prove $`\lim_{N\to\infty} U_{\mathrm{full}}(N)/N = 6/13`$ unconditionally; `SAHierarchyExact` proves exact all-$`k`$ $`\mathrm{SA}_1`$, and `RookFolnerSA` proves exact $`\mathrm{SA}_2(H_4)/N\to 21/34`$, $`\mathrm{SA}_2(H_5)/N\to 52/73`$, and strict $`8/21\le\mathrm{SA}_3(H_3)/N\le 8/19<6/13`$ | Thm 5.13 |
| Q7 | Does any fixed level of SA or Lasserre give $`o(N)`$ on $`H_3(N)`$? | **Sherali–Adams half settled (`proof-checked`) + $`L_2\ge N^{2/3}/2`$ proved:** `SheraliAdamsBarrier` / `SheraliAdamsHierarchyBarrier` / `RookFolnerSA` prove $`\mathrm{SA}_t(H_k(N))=\Omega_{k,t}(N)`$ for all $`k\ge 3, t\ge 1`$; standalone 18-module 5-kernel `lab/neon_spectral_sos/` proves $`L_2(H_3(N))\ge N^{2/3}/2`$ ($`\forall N\ge1000`$); whether fixed-level $`L_t(H_3(N))`$ stays $`\Omega(N)`$ or reaches $`o(N)`$ remains open | §5 |
| Q8 | $`L_2(n)`$ for $`n\ge18`$; strict $`L_3^+`$ versus $`L_2^+`$; rational $`L_2(17)=8`$ | numerical equality $`9\le n\le17`$; interval $`L_2(H_3(N))/N<0.400`$ ($`N=28,29`$), cyclic $`L_2(\mathbb{Z}_p)=\operatorname{cap}_3(\mathbb{Z}_p)`$ ($`p\le37`$), first prime gap at $`p=41`$ (`lab/neon_spectral_sos/`), and strict $`L_3^+(\mathbb{Z}_{13})<L_2^+(\mathbb{Z}_{13})`$ (`Lasserre3CyclicSOS`, Rust to $`p=23,29`$); rational $`L_2(17)=8`$ and exact $`L_2(18)`$ remain open | Prop. 5.14 |
| Q9 | Does top-coefficient log-concavity fail for infinitely many $`N`$? Is the whole sequence $`T(N,\cdot)`$ log-concave away from the top? | failures at 58, 59, 63, 64, 65, 74 and newly at the jump $`N=104`$ ($`r_3(104)=28`$, $`268^2=71{,}824<76{,}618`$, $`\rho=0.9374`$, dual Rust+Zig); passes across $`75\le N\le100`$ (triple-verified through 100, closing OI24) | Table 6 |
| Q10 | $`\lim s_3(N)/\sqrt{N}`$, if it exists; the order of $`s_4(N)`$ and $`s_5(N)`$ | $`\Theta(\sqrt{N})`$ for $`k=3`$; base-5 sandwich for $`k=4`$; `PrimeBaseSaturation.k_ge_4_uniform_energy_lower` proves the universal $`k`$-independent barrier $`(N-\lvert A\rvert)^2\le 16\lvert A\rvert\max(E_{1,1}, E_{2,1})`$ (sharpening `SaturationEnergyGap`’s $`k^2`$), `prime_k_plus_one_saturation` proves $`s_k((k+1)^t)\le(k-1)^t`$ whenever $`k+1`$ is prime, and `PrimeBaseSaturation` proves sub-$`N^{4/5}`$ $`s_5(43^t)\le 20^t\approx N^{0.796483}`$; exact limit and orders remain open | Thm 5.17 |
| Q11 | $`r_3(N)/r_4(N)\to0`$? | Published estimates yield one unidentified $`j\le4096`$ with zero liminf on the strength of a quantitative upper-density bound. The index $`j=3`$ and convergence along all lengths remain open. | Prop. 5.8, Cor. 5.9 |
| Q12 | $`r_3(212)\in\{43,44\}`$ | Ergezer’s hard pocket; the split bound $`\min_a r_3(a)+r_3(212-a)=44`$ cannot decide it; a 43-site model is verified (`model-replay.json`), while the earlier 4 h SAT run and the 2 December 2026 128-subproblem cube-and-conquer run (0/128 cubes solved on target 44, `grok-dossier/lab/r3_212/cnc-20261202/`) remain undecided | (Ergezer 2026) |
| Q13 | 4-AP-free sets in $`H_m`$ ($`m>4`$), higher $`(\mathbb{Z}/4\mathbb{Z})^n`$, & non-abelian groups | **all 11/11 order-64 abelian optima closed in Lean** (`Order64AbelianComplete` + 345 pure-RUP LRAT proofs + independent `Order64_Z8xZ8_LRAT`) and **5-group Order-64 Commutator Rigidity Staircase** (`Order64CommutatorStaircase`: $`H_4=32`$, $`\mathrm{Twist}_2=34`$, plus $`Q_8\times Q_8=28`$), infinite $`(\mathbb{Z}/4\mathbb{Z})^n`$ dichotomy if and only if $`n\le3`$ (`Z4RankObstruction`, $`120\le\alpha_4((\mathbb{Z}/4\mathbb{Z})^4)\le135`$), **$`m=5`$ closed self-contained** ($`\alpha_4(H_5)=42`$), extraspecial 2-groups + order-16 atlas, infinite $`D_{2n}/Q_{4n}`$ 4-AP laws (`NonAbelianInfiniteAP4`), and **complete 51-group order-32 non-abelian atlas** ($`Q_{32}=8<9`$, `NonAbelianOrder32Splitting`); $`H_7`$ and exact $`\alpha_4((\mathbb{Z}/4\mathbb{Z})^4)`$ remain open | Prop. 5.21 |
| Q14 | Maker–Breaker thresholds for $`k\ge5`$ | $`k=3`$ (`5/10`) and $`k=4`$ (`13/17`, dual Lean `MakerBreaker4AP`/`MakerBreakerKAPMaster`) exact; **$`k=5`$ Maker-first closed:** $`M_{\mathrm{MF}}(5)=28`$ exact (`MakerBreaker5APFinal` for $`N\ge28`$ + dual C++20/Rust for $`N\le27`$); $`31\le M_{\mathrm{BF}}(5)\le36`$; standard-axiom 3-AP AE parity paradox proved (`lab/neon_spectral_sos/`); $`k\ge6`$ open | Prop. 5.22, Table 8 |
| Q15 | A non-vacuous formal statement of \#142 accepted upstream | patch drafted (`neon4-dossier/upstream-proposal/`), not merged; it still uses `sorry` | Prop. 5.19–5.20 |

## 12.2 Problems with the methods

- **P1. Finite data cannot touch the asymptotics.** Every exact value
  here concerns bounded $`N`$, bounded $`D`$ or a relaxation. Thm 5.5
  shows why curve fitting cannot decide the asymptotic form. The paper’s
  results are context for \#142, not progress on it.
- **P2. Relaxations are weak by design.** First-round SA stops at
  $`4N/7`$, the PSD lift at $`N/2`$, second-round SA at **exactly
  $`6N/13`$** (two independent Lean proofs `SA2ExactLimit` +
  `SA2ExactSixThirteenths`), and round-3 SA lies in $`[8/21, 8/19]`$
  (`RookFolnerSA`), while $`L_2(H_3(N))\ge N^{2/3}/2`$
  (`lab/neon_spectral_sos/`) and $`r_3(N)/N\to0`$. Gaps of this size are
  expected (Q7).
- **P3. The strict-prefix method’s state count grows quickly.**
  Compressed-checkpoint induction closed $`\beta_3(52\text{--}84)`$
  ($`14/65, 14/69, 1/5`$), $`\beta_4(27\text{--}34)=2/5`$, and
  $`\beta_6(7\text{--}10)`$; the next cutoffs ($`D=85`$ for $`k=3`$,
  $`D=35`$ for $`k=4`$, narrowing $`[5/9,3/5]`$ for $`k=5`$, and
  $`D=11`$ for $`k=6`$) remain open because of search cost, not a known
  obstruction.
- **P4. Memory.** $`L_2(18)`$ needed more than 11.4 GB and failed on the
  shared box.

## 12.3 Errors, bugs and holes (open at this edition)

- **B1.** Residual errata handed off to external/archived seat files
  (`grok-dossier/errata_status.tsv`: 28 fixed including E33 and E34, 5
  handed off, 1 not fixable); every correction is recorded in §8 and
  \[P5, §3\].
- **B2.** The source audit at this volume’s build revision counts 62
  explicit `sorry` sites in 8 designated open or draft files, including
  archived copies. It counts 0 such sites across 608 files in its proved
  tier. That tier contains 13,293 theorem and lemma declarations. A
  source count and a kernel replay answer different questions.
  Proposition 5.20 identifies the shared open assumption in the patched
  problem statement. Two of the eight quarantined Mathlib-draft `sorry`s
  (step (A3) of `FV142BridgeA` and `three_noPowerLaw`) now have
  kernel-checked, sorry-free replacements in Grok-owned files, handed to
  the owner and not yet applied (GR204), so the in-file count is
  unchanged.
- **B3.** *Closed at v0.5.0.* All 312 nontrivial SAT proofs were
  converted to LRAT by `drat-trim` and accepted by `cake_lpr`, the
  CakeML checker verified in HOL4 (GR206;
  `grok-dossier/lab/verified_sat/`). Lean proves both the progression
  and cardinality semantics (§4). The remaining encoding obligation is a
  general proof that first-use numbering, serialization and parsing
  preserve the clauses’ interpretation. The separate prefix-counter
  result for $`r_3(212)`$ is described in §4.
- **B4.** *Closed at v0.4.0 (expanded to 73/73 at v0.15.0–v0.20.0).* The
  Build Standard v1.2.0 audit passes **73/73 (100%)** applicable items
  with no partial and no failure (`docs/BUILD_STANDARD_COMPLIANCE.md`,
  `docs/BUILD_STANDARD_AUDIT.json`, `docs/CHECKLIST_AUDIT.md`,
  `docs/PLAYBOOK_V13_COMPLIANCE.md`, `docs/GROK_COMPLIANCE_REPORT.md`),
  including `B29`–`B31` statistical significance, effect-size, and
  Holm–Bonferroni multiple-comparison controls via the pre-registered
  4-arm QRNG ablation (`lab/qrng_ablation/`, `AG07`).
- **B5.** Tracked build artifacts under `.lake/` and large binaries
  (`Erdos-142-research-packet.zip`, `Erdos-142-research.pdf`) are in the
  tree and the manifest. Removing them would change digests other seats
  cite, so they are documented, not deleted.
- **B6.** CI is informational. A red run on `main` (E17) went unnoticed
  until this edition’s replica run.

## 12.4 Risks

- **K1. Common-mode AI error.** AI seats wrote every generator, verifier
  and proof script here. Two seats agreeing is weaker evidence than two
  humans agreeing, because models share training data and habits. No
  human mathematician has checked any argument in this paper. The only
  independent checks are the Lean kernel and exact rational arithmetic.
- **K2. False novelty.** Six priority claims were wrong before this
  edition (E01–E05, E16). Each time a public table already held the
  data. The base rate says some “new as far as we can tell” items in §7
  are known. MathSciNet and zbMATH were not searched.
- **K3. Unrefereed inputs.** Raghavan’s $`1/6`$ exponent, Bloom–Sisask’s
  $`1/9`$, Ergezer’s $`r_3(212)`$ and the Elsholtz–Roth lower-bound
  constant ($`<2.17035`$ in natural logarithms) are preprints. The
  thresholds $`m\ge65`$ and $`m\ge513`$ use the first two; no statement
  of this paper depends on the Elsholtz–Roth constant. Published bounds
  suffice for $`m\ge4097`$ and the corresponding fixed adjacent index
  $`j\le4096`$ in Corollary 5.9.
- **K4. Social sources.** The Bloom post is an X post. It is cited only
  for a public remark, not as mathematics.
- **K5. Single implementations.** LC rows 87–100 and the new failure at
  $`N=104`$ now have multi-implementation verification (C++20, Zig
  0.17.1, and Rust 1.94.1; closing OI24); the $`D=18`$ value from the
  lab pipeline stays from one implementation, while all eleven order-64
  abelian controls now have multi-route verification (Lean
  `Order64Abelian.lean`, independent RUP proofs, and/or orthogonal C++20
  parity splits; `lab/z64_control/`).
- **K6. Shared-repository hazards.** Seats edit shared generated files,
  and an edit to a seat table without regeneration breaks CI (E17).
  Overwrites are prevented only by protocol.
- **K7. Timestamp drift.** Commits up to v0.3.7 are in US Pacific time;
  the owner now works in Asia/Manila (UTC+8), and v0.4.0 text uses
  Manila time; one changelog heading reads “2026-12-01 (Manila)”.
  Ordering by date across seats is unreliable, so ordering uses commit
  hashes.

## 12.5 Dilemmas and conflicts

- **D1. Which white paper is canonical?** *Decided at v0.4.0 by the
  owner:* this paper (P1 of the series in `papers/suite/`) is the main
  white paper. The seat papers (Astra’s
  `white-paper/ERDOS_142_ATLAS.md`, Neon’s `neon4-dossier/paper/`,
  MCode’s `mcode-lab/WHITE_PAPER_Erdos142.md`, the Opus research
  dossier) stay as seat papers with their own errata; where a number
  differs, the register and `docs/ERRATA.md` decide.
- **D2. Priority wording.** “First in the repository” and “first in the
  literature” were conflated repeatedly. This paper uses only the four
  classes of §7.
- **D3. Authorship.** AI systems cannot be authors under COPE and arXiv
  policy. The human maintainer takes responsibility for publishing but
  has not verified the mathematics. Submitting anywhere needs a human
  reader first.
- **D4. Contacting authors.** A courtesy note to R. Raghavan about the
  use of the preprint was drafted and deliberately **not** sent.
- **D5. Repository size against reproducibility.** Keeping every log
  keeps evidence but bloats the tree; `just clean` was made
  non-destructive for evidence.
- Seat conflicts are listed in `seats/CONFLICTS.tsv` (53 rows) and
  `seats/grok-google-ai-conflicts.tsv` (whose six rows duplicate
  CP25–CP30). At v0.4.0 every one has a recorded decision or handoff
  (`grok-dossier/resolutions.tsv`; \[P5, §4\]).

## 12.6 Blind spots and gaps

- **G1.** Literature in languages other than English, theses and
  conference abstracts were not searched.
- **G2.** Multidimensional analogs (corners), polynomial progressions
  and the finite-field (cap-set) analog are mentioned but not studied.
- **G3.** For $`k\ge5`$, unrestricted $`r_k(N)`$ and bounded-difference
  cutoffs $`\beta_k(D)`$ remain finite-only with no asymptotic upper
  bound beyond Leng–Sah–Sawhney (Leng, Sah, and Sawhney 2024), although
  Editions 6.0–7.0 add all-$`N`$ theorems for $`\mathrm{SA}_1(H_k(N))`$,
  $`\mathrm{SA}_2(H_5(N))/N\to 52/73`$, infinite sub-$`N^{4/5}`$
  saturation $`s_5(43^t)\le 20^t`$, general $`k`$-AP Erdős–Selfridge and
  Avoider–Enforcer parity monotonicity, and the all-period cyclic
  ceiling $`\sup_{P\ge 8}\operatorname{cap}_6(\mathbb{Z}_P)/P\le 2/3`$.
- **G4.** The Behrend-type construction optimization (variational
  constant, digit weights) is numerical exploration with no theorem.
- **G5.** While fixed-level **linear $`\Omega(N)`$ Lasserre/SDP**
  blindness is now proved unconditionally for Order~$`2`$ on $`H_3(N)`$
  (`Lasserre2LinearBarrier.lean`, $`L_2^+(H_3(N)) \ge N/16`$; rational
  $`N/10`$ in `lab/q7_linear_l2/`) and across *all* orders $`r \ge 1`$
  for $`k \ge r + 2`$ (`HigherOrderLasserreBarrier.lean`, 6 Lean
  kernels + standalone Palomar package `lean/palomar_higher_lasserre/`:
  $`L_r^+(H_k(N)) \ge \frac{2}{7} N`$ for $`r \ge 2, k \ge 2r`$;
  bounded-pair-codegree linear blindness $`\forall r \ge 1, k \ge r+2`$,
  including Degree-6 SoS on $`H_5`$ and Degree-8 SoS on $`H_6`$; exact
  $`\Theta(N)`$ row-degree sharpness at $`k = r+1`$), the sub-boundary
  regime $`r \ge 3`$ with $`3 \le k \le r+1`$ (starting at
  $`L_3(H_3(N))`$ and $`L_3(H_4(N))`$) remains open.
- **G6.** The pre-registered 4-arm QRNG ablation (`lab/qrng_ablation/`,
  protocol `NEON4-QRNG-RCT-2026-12-01` archived in the standalone
  dossier repository `0thernes/erdos-142-frontier-dossier`, `AG07`, 240
  held-out runs, Mann–Whitney U with Holm–Bonferroni correction, honest
  null $`p_{\text{holm}}\ge 0.198`$) and the companion 40-versus-40
  cyclic $`\mathbb{Z}/55\mathbb{Z}`$ RCT
  (`lab/higher_lasserre_chain/moonlab_qgtl_qrng_receipt.txt`, Welch
  $`z = +1.169`$, honest null) satisfy Build Standard `B29`–`B32` (note:
  the root `PREREGISTRATION.md` in this repository registers the
  separate D-flow $`\beta_3(D)`$ falsification protocol); however, the
  primary mathematical pattern Q2 (stated at $`D\le38`$ and still
  consistent through **$`D=84`$**) was not pre-registered before
  $`D\le38`$ and remains open for $`D\ge85`$ (where
  $`17/91 \le \beta_3(85\text{--}90) \le 5/26 < 1/5`$ strictly breaks
  the $`1/5`$ plateau).
- **G7.** The Google-AI items in GR116 (Klein-bottle sequence, swap
  graph, bounded-gap sets, smooth-number and digit-reversal variants,
  golden-ratio near-progressions) remain untested.

## 12.7 Contemplations

The data suggest a sober reading. The atlas’s exact computations are
reliable and now well checked. They show how far finite methods and
fixed-level relaxations reach, and that is not far. Real progress on
\#142 for $`k=3`$ has come from analytic density-increment and
almost-periodicity arguments (Kelley–Meka, Bloom–Sisask, Raghavan), none
of which a finite computation models. The most promising “computational”
direction is negative: proving that every bounded-level relaxation stays
linear in $`N`$ (Q7). That result would tell future AI-assisted efforts
where not to look.

# 13 Limitations and threats to validity

1.  **Scope.** No result here proves or disproves any asymptotic
    statement about $`r_k(N)`$. The paper’s theorems concern finite
    ranges, a bounded-difference model, standard relaxations, small
    groups and games.
2.  **Construct validity.** The bounded-difference density
    $`\beta_3(D)`$ is linked to $`r_3`$ only through the sandwich of Thm
    5.3. A ladder of exact $`\beta_3`$ values says nothing quantitative
    about $`r_3(N)/N`$ for $`N\gg D`$.
3.  **Internal validity.** The certificates are exact, but the code that
    checks them is AI-written (K1). Kernel-checked statements are only
    as faithful as their formal statements. Opus and Neon found the
    \#142 formal statement vacuous (Prop. 5.19), which shows the risk is
    real.
4.  **External validity.** Patterns seen in finite data (Q2, Q9) are
    observations, labeled N or “observed”, never conjectures with
    evidence weight.
5.  **Novelty.** See K2 and §7. Treat every “new as far as we can tell”
    as provisional.
6.  **Selection.** This paper reports every exact value the atlas
    certified, not a chosen subset. Refuted leads (a nonvanishing
    rounding penalty in the leading Behrend objective, the twin-set
    loophole, the false Maker–Breaker threshold) are reported too.

# 14 Statements

**AI-contribution statement.** This paper and almost all the code,
certificates and proofs it reports were produced by AI systems working
as “seats” in the repository (§10). The paper was drafted by the Grok
seat on 30 November 2026 (US Pacific), revised as editions 3.0–3.2 on 1
December 2026, and updated through edition 8.0 (v0.24.0) on 3 December
2026 (US Pacific) across the multi-seat collaboration. It was assembled
from the repository’s registers and files; every number was traced to a
file named in the text, and every reference identifier was resolved
mechanically against Crossref or arXiv (References). Lean statements
were checked across six independent Lean 4 kernel runs (`lean`,
`leanchecker`, `leanchecker-paranoid`, `con-leche`, `con-ron`,
`nanoda_bin`), exact certificates by exact rational or integer
arithmetic across independent languages (Rust, Go, Zig, C++20, Python,
Eshkol), and SAT proofs by `drat-trim`, `cake_lpr`, Lean LRAT verifiers
(`LeanLRAT.lean`, `LratSoundness.lean`, Binary-Totalizer
`Order64CommutatorStaircase.lean`), 345 pure-RUP LRAT proofs
(`lab/order64_lrat/`), 30 `s_4` CaDiCaL LRAT proofs, and differentially
cross-checked pure-stdlib verifiers (`lab/sat/verify_rup.py`,
`lab/sat/drup.py`, `lab/sat/lrat.py`). **No human mathematician has
checked any argument in this paper.** No AI system is listed as an
author.

**Human contributions (CRediT).** Alexander S. Donahue (0thernes; ORCID
0009-0006-8168-9648, independent researcher): Conceptualization (choice
of problem and research directions); Project administration; Resources
(repository, compute, the Google AI transcript); Supervision (directing
the seats). He did not perform Validation or Formal analysis of the
mathematics, and this statement does not claim he did.

**Competing interests.** None. No funding, no employer, no commercial
entity.

**Data and code availability.** The source revision printed in Appendix
A identifies the data and code for this rendering in
`github.com/0thernes/erdos-142-atlas`. The repository uses the Apache
License 2.0 (`LICENSE`, `NOTICE`, `REUSE.toml`; the owner relicensed the
repository from MIT/CC-BY-4.0 at v0.4.0, and earlier tags keep their
terms). Third-party data and code keep their licenses (`NOTICE`,
`THIRD_PARTY_NOTICES.md`). OEIS data are CC BY-SA 4.0.

**Prompts and logs.** The seats’ working logs are in `seats/`,
`opus-dossier/cross_model_audit/logs/`,
`grok-dossier/tsotchke-lab/results/` and the commit history. No archival
DOI or Software Heritage identifier has been minted yet (open item; see
`docs/PLAYBOOK_V13_COMPLIANCE.md` and `docs/GROK_COMPLIANCE_REPORT.md`).

**Tone.** This paper does not claim to solve or advance Erdős \#142.
Where it says “new”, it means one of the four classes of §7.

**How to cite.** Use `CITATION.cff`. To cite a specific claim, give the
register identifier (for example, GR171) and the tag.

**Corrections.** Report an error by opening an issue (the repository has
a `question` issue form for this). Errata are kept in §8 of each
edition, in `docs/ERRATA.md` (versioned, generated) and in the register
(`class = error`), and are never deleted. Every open item, with its
owner and next step, is in `grok-dossier/OPEN_ISSUES_REGISTER.md`.

**Figure and table conventions.** Every table has a numbered caption
that states its source files and how many independent implementations
stand behind each row. Exact values are printed as fractions or
integers; decimals are rounded to the stated number of places and, for
upper bounds, rounded upward (E24). Large integers carry thousands
separators. A row computed by only one implementation is marked. The
paper has no figures (the companion P4 carries the maps and charts):
every quantity it reports is a finite exact value or a certified bound,
and is printed in a table that can be checked line by line against the
cited file.

**References style.** Numbered (BibTeX, `plainnat` through `natbib`) in
the PDF, typeset from the generated LaTeX source `papers/suite/tex/`;
author–date (Chicago, pandoc citeproc) in the Markdown rendering. Every
entry was resolved mechanically (DOI through Crossref, arXiv identifier
through its abstract page) on 30 November 2026, except the Elsholtz–Roth
preprint, whose arXiv abstract page and Theorem 1.2 were read on 1
December 2026 through a web-extraction service because arXiv was not
directly reachable from the build host; preprints are labeled as such in
the text and are never described as refereed (E26). OEIS sequences and
register rows are cited inline by identifier.

## 14.1 Finite Lean checks

`lean/FiniteFrontier.lean` kernel-checks the finite witnesses behind the
cutoff-27 and cutoff-39 constructions: `period28_free_27`,
`period28_fails_28`, `period52_free_51`, `period52_fails_52`, the counts
`period28_ones = 8` and `period52_ones = 12`, and the density identities
`8·7 = 2·28` and `12·13 = 3·52`. It also checks four small
opposite-regime values (`r_4_7 = 5`, `r_4_6 = 5`, `r_4_8 = 6`,
`r_5_9 = 8`) by exhaustive bitmask search.

The proofs are `decide`; `lean/VerifyFiniteAxioms.lean` prints the
`#print axioms` receipt. The finite theorems depend on `propext` only
(the two count theorems on no axiom), with no `sorryAx` and no
`Classical.choice`. The module is finite: it does not prove the upper
inequality $`13 f_{39}(n) \le 3n + 85`$, and it says nothing asymptotic
about `r_k(N)`.

# References

Every DOI below was resolved against the Crossref REST API and every
arXiv identifier against its arXiv abstract page on 30 November 2026
(`papers/suite/tools/refs_verified.json`, copied from
`grok-dossier/white-paper-build/`). Titles, authors, venues, volumes and
pages are copied from those records. OEIS sequences are cited by
A-number in the text (oeis.org, accessed 29–30 November 2026). The
erdosproblems.com page for \#142 was accessed on 30 November 2026.

<div id="refs" class="references csl-bib-body hanging-indent"
entry-spacing="0">

<div id="ref-behrend1946" class="csl-entry">

Behrend, F. A. 1946. “On Sets of Integers Which Contain No Three Terms
in Arithmetical Progression.” *Proceedings of the National Academy of
Sciences* 32 (12): 331–32. <https://doi.org/10.1073/pnas.32.12.331>.

</div>

<div id="ref-bloom2016" class="csl-entry">

Bloom, Thomas F. 2016. “A Quantitative Improvement for Roth’s Theorem on
Arithmetic Progressions.” *Journal of the London Mathematical Society*
93: 643–63. <https://doi.org/10.1112/jlms/jdw010>.

</div>

<div id="ref-bloomsisask2020" class="csl-entry">

Bloom, Thomas F., and Olof Sisask. 2020. “Breaking the Logarithmic
Barrier in Roth’s Theorem on Arithmetic Progressions.”
<https://arxiv.org/abs/2007.03528>.

</div>

<div id="ref-bloomsisask2023b" class="csl-entry">

———. 2023a. “An Improvement to the Kelley–Meka Bounds on Three-Term
Arithmetic Progressions.”

</div>

<div id="ref-bloomsisask2023a" class="csl-entry">

———. 2023b. “The Kelley–Meka Bounds for Sets Free of Three-Term
Arithmetic Progressions.” *Essential Number Theory* 2: 15–44.
<https://doi.org/10.2140/ent.2023.2.15>.

</div>

<div id="ref-burervandenbussche2006" class="csl-entry">

Burer, Samuel, and Dieter Vandenbussche. 2006. “Solving Lift-and-Project
Relaxations of Binary Integer Programs.” *SIAM Journal on Optimization*
16: 726–50. <https://doi.org/10.1137/040609574>.

</div>

<div id="ref-csajboknagy2025" class="csl-entry">

Csajbók, Bence, and Zoltán Lóránt Nagy. 2025. “Complete 3-Term
Arithmetic Progression Free Sets of Small Size in Vector Spaces and
Other Abelian Groups.” *Journal of Combinatorial Theory, Series A* 215:
106061. <https://doi.org/10.1016/j.jcta.2025.106061>.

</div>

<div id="ref-ehps2024" class="csl-entry">

Elsholtz, Christian, Zach Hunter, Laura Proske, and Lisa Sauermann.
2024. “Improving Behrend’s Construction: Sets Without Arithmetic
Progressions in Integers and over Finite Fields.”

</div>

<div id="ref-elsholtzroth2026" class="csl-entry">

Elsholtz, Christian, and Arnd Roth. 2026. “A Tower of Reducible Sets and
New Lower Bounds for Three-Term Progression-Free Sets in
$`\mathbb{F}_p^n`$ and in the Integers.”

</div>

<div id="ref-ergezer2026" class="csl-entry">

Ergezer, Mehmet. 2026. “Witness-Split + Window-Cardinality Refinement
for $`r_3(N)`$: Architecture, Empirical Results, and a Structural Hard
Pocket.”

</div>

<div id="ref-firsching2026" class="csl-entry">

Firsching, Moritz, Paul Lezeau, Salvatore Mercuri, et al. 2026. “Formal
Conjectures: An Open and Evolving Benchmark for Verified Discovery in
Mathematics.”

</div>

<div id="ref-greentao2017" class="csl-entry">

Green, Ben, and Terence Tao. 2017. “New Bounds for Szemerédi’s Theorem,
III: A Polylogarithmic Bound for $`r_4(N)`$.” *Mathematika* 63:
944–1040. <https://doi.org/10.1112/S0025579317000316>.

</div>

<div id="ref-kelleymeka2023" class="csl-entry">

Kelley, Zander, and Raghu Meka. 2023. “Strong Bounds for
3-Progressions.” In *2023 IEEE 64th Annual Symposium on Foundations of
Computer Science (FOCS)*, 933–73.
<https://doi.org/10.1109/FOCS57990.2023.00059>.

</div>

<div id="ref-lasserre2001" class="csl-entry">

Lasserre, Jean B. 2001. “Global Optimization with Polynomials and the
Problem of Moments.” *SIAM Journal on Optimization* 11: 796–817.
<https://doi.org/10.1137/S1052623400366802>.

</div>

<div id="ref-lengsahsawhney2024" class="csl-entry">

Leng, James, Ashwin Sah, and Mehtaab Sawhney. 2024. “Improved Bounds for
Szemerédi’s Theorem.”

</div>

<div id="ref-obryant2011" class="csl-entry">

O’Bryant, Kevin. 2011. “Sets of Integers That Do Not Contain Long
Arithmetic Progressions.” *The Electronic Journal of Combinatorics* 18.
<https://doi.org/10.37236/546>.

</div>

<div id="ref-raffzeilberger2009" class="csl-entry">

Raff, Paul, and Doron Zeilberger. 2009. “Finite Analogs of Szemerédi’s
Theorem.”

</div>

<div id="ref-raghavan2026" class="csl-entry">

Raghavan, Rushil. 2026. “Improved Bounds for 3-Progressions.”

</div>

<div id="ref-rankin1961" class="csl-entry">

Rankin, R. A. 1961. “Sets of Integers Containing Not More Than a Given
Number of Terms in Arithmetical Progression.” *Proceedings of the Royal
Society of Edinburgh. Section A* 65: 332–44.
<https://doi.org/10.1017/S0080454100017726>.

</div>

<div id="ref-roth1953" class="csl-entry">

Roth, K. F. 1953. “On Certain Sets of Integers.” *Journal of the London
Mathematical Society* s1-28: 104–9.
<https://doi.org/10.1112/jlms/s1-28.1.104>.

</div>

<div id="ref-salemspencer1942" class="csl-entry">

Salem, R., and D. C. Spencer. 1942. “On Sets of Integers Which Contain
No Three Terms in Arithmetical Progression.” *Proceedings of the
National Academy of Sciences* 28 (12): 561–63.
<https://doi.org/10.1073/pnas.28.12.561>.

</div>

<div id="ref-sanders2011" class="csl-entry">

Sanders, Tom. 2011. “On Roth’s Theorem on Progressions.” *Annals of
Mathematics* 174: 619–36.
<https://doi.org/10.4007/annals.2011.174.1.20>.

</div>

<div id="ref-sheraliadams1990" class="csl-entry">

Sherali, Hanif D., and Warren P. Adams. 1990. “A Hierarchy of
Relaxations Between the Continuous and Convex Hull Representations for
Zero-One Programming Problems.” *SIAM Journal on Discrete Mathematics*
3: 411–30. <https://doi.org/10.1137/0403036>.

</div>

<div id="ref-szemeredi1975" class="csl-entry">

Szemerédi, E. 1975. “On Sets of Integers Containing $`k`$ Elements in
Arithmetic Progression.” *Acta Arithmetica* 27: 199–245.
<https://doi.org/10.4064/aa-27-1-199-245>.

</div>

</div>

# Appendix A. Artifact digests

These SHA-256 values identify Git blob bytes at source commit
`1cff550431a9232aa400c4fa75fb1f9cbbd16e93`. The source commit identifies
the input artifacts for this rendering.

**Table 5 (Grok certificates).**

- `grok-dossier/tsotchke-lab/sa_r2/sa_round2_cert_grok_N17.json`  
  `013f4ab5f57e82a12f470085f78fd52d0fee7e3c3374b547cc55a55321425c56`
- `grok-dossier/tsotchke-lab/sa_r2/sa_round2_cert_grok_N20.json`  
  `caddcef46bf89d1a64f236f926764d6d3af5c64b91439b5fdd4ebb83c5f4e99d`
- `grok-dossier/tsotchke-lab/sa_r2/sa_round2_cert_grok_N21.json`  
  `9a305ed5dbff536c53a38e21fa5f89e5aa52ed67c2a675f0886e1141c7b591eb`
- `grok-dossier/tsotchke-lab/sa_r2/sa_round2_cert_grok_N22.json`  
  `256c2e99c5a54545e64b2d8a6bf63afc1cdaac9dbdd7a45c34256670d774e623`
- `grok-dossier/tsotchke-lab/sa_r2/sa_round2_cert_grok_N23.json`  
  `ac9415ad8090ea76145d9ec59e32071b24a856ed93ec8fb8ac282e606cc96693`
- `grok-dossier/tsotchke-lab/sa_r2/sa_round2_cert_grok_N24.json`  
  `1b4525deaa7156c32aa624ae43b53ecdc9f290d19fb067c9d20881a8d809e6c7`
- `grok-dossier/tsotchke-lab/sa_r2/sa_round2_cert_grok_N25.json`  
  `b8796ad8e0029c1bc2b2d5d5275f8e0b90f817a96efd202d1ce01e80fe2cf2b7`
- `grok-dossier/tsotchke-lab/sa_r2/sa_round2_cert_grok_N26.json`  
  `6009b6ba5759e569d45181253dcae8c5c6302bc27bcf1e06266415f643b31188`

**Table 5 verifier.**

- `neon4-dossier/lab/verify_sa_round2_certs.py`  
  `9c0614d94c410afaae5cd3f78fd1d8793ca8378ac0dca560d9e0ba4ff8b4b282`

**Tables 1-2 (beta ladders).**

- `grok-dossier/beta_ladder/ladder.json`  
  `b51f740d10218a8cd5d734bc49dae55e7b457021ed861ca2bc8c188359f4697a`
- `grok-dossier/beta_ladder/k_ladder.json`  
  `26b37ccb54df04c54227842073ab17fae8f73880e7065eea08f28fccb88ce3fb`

**Table 6 (top coefficients).**

- `papers/suite/data/lc_table.json`  
  `14de5e3657e104b48ee2a24042567ba0c51f292b65eededd9e32b95c5f3707f1`
- `grok-dossier/tsotchke-lab/results/c_lc_a.out`  
  `ad5e600f3dfecec5a63e23425a852200d03153221413328d3b25d5cfafaa922b`
- `grok-dossier/tsotchke-lab/results/c_lc_b.out`  
  `24dbb02bf9ff92e90c6ba72e4ff06a8bd415cf00645d8b93e112c0cf92e7fc67`
- `grok-dossier/tsotchke-lab/results/c_lc_rerun_65_86.out`  
  `451514cc24d2cb27eb5ac2e4c2a2a095c98cb6034647ff0fb587ae5e7b66f270`
- `neon4-dossier/tsotchke-bridge/results/tail_logconcavity_70_92_omp.csv`  
  `6dfff11721b86db4a622d99745108f145b3f06b9820fd31b9c6b38348c628244`

**References.**

- `papers/suite/tools/refs_verified.json`  
  `6f73d0c0aac4285ea56a31db9d81b0c94ef6ef706090085a5bcf28beab45364f`
- `papers/suite/common/refs.bib`  
  `65b5b84bad4c0dcf9c1364135a959a39d009ca443f4a933cb780ecb2128cea6b`

**Build environment.** `pandoc 3.6.4`, `Tectonic 0.17.0`,
`Graphviz dot 16.1.2 (20261121.0218)`, `Python 3.12.10`. Rebuild with
`python papers/suite/build.py`.
