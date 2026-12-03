# Mathematical agenda

## The open questions

The fifteen questions of [P1, §11] are restated here with an assessment of what an answer would change and a first step. "Impact" is a judgement, not a measurement.

| tier | id | question | impact of an answer | first step |
|---|---|---|---|---|
| A | Q1 | an asymptotic formula for $r_k(N)$, any fixed $k\ge3$ | solves #142 | out of reach of every method in the atlas; follow the density-increment literature [@kelleymeka2023; @bloomsisask2023b; @raghavan2026] |
| A | Q11 | $r_3(N)/r_4(N)\to0$? | answers Erdős’s ratio question for $k=3$ | Identify a specific index. Published inputs give a positive upper-density set of small ratios for some $3\le j\le4096$. [P1, Cor. 5.9] |
| A | Q7 | does a fixed level of Sherali–Adams or Lasserre give $o(N)$ on $H_3(N)$? | a "no" (integrality gap) would show that bounded-level relaxations cannot reach #142 | **Sherali–Adams half settled (`proof-checked`) + $L_2\ge N^{2/3}/2$ proved:** `SheraliAdamsBarrier`, `SheraliAdamsHierarchyBarrier`, & `RookFolnerSA` prove $\mathrm{SA}_t(H_k(N))=\Omega_{k,t}(N)$ ($\forall k\ge3, t\ge1$); standalone 18-module 5-kernel `lab/neon_spectral_sos/` proves $L_2(H_3(N))\ge N^{2/3}/2$ ($\forall N\ge1000$); whether fixed-level $L_t(H_3(N))$ stays $\Omega(N)$ or drops to $o(N)$ remains open |
| B | Q5 | decay rate of $\beta_3(D)$ | ties the bounded-difference model to $r_3$ quantitatively | prove a two-sided bound sharper than [P1, Thm 5.5] |
| B | Q6 | $\lim U(N)/N$ for round-2 Sherali–Adams | quantifies the strongest relaxation computed | **CLOSED (`proof-checked`, v0.17.0–v0.18.0):** two independent Lean proofs (`SA2ExactLimit` + 5-kernel `SA2ExactSixThirteenths`) prove $\lim U_{\mathrm{full}}(N)/N = 6/13$; `SAHierarchyExact` proves all-$k$ $\mathrm{SA}_1$; `RookFolnerSA` proves exact $\mathrm{SA}_2(H_4)\to 21/34$, $\mathrm{SA}_2(H_5)\to 52/73$, and strict $8/21\le\mathrm{SA}_3(H_3)/N\le 8/19<6/13$ |
| B | Q2 | is $\beta_3(D)=\max_{P>D}\operatorname{cap}_3(\mathbb Z_P)/P$ for $D\ge13$? | would reduce the ladder to cyclic caps | confirmed through **$D=84$** by exact $\beta_3(52\text{--}64)=14/65$, $\beta_3(65\text{--}68)=14/69$, $\beta_3(69\text{--}84)=1/5$ (`lean/Cutoff52Plateau.lean`, `lean/Cutoff65Plateau.lean`, `lean/Cutoff69Plateau.lean`); general proof and $D\ge85$ remain open |
| B | Q9 | infinitely many failures of top-coefficient log-concavity? | structural fact about AP-free families | **extended through $N=100$ (triple-verified C++/Zig/Rust, closing OI24) plus new quadruple-corroborated failure at jump $N=104$** ($r_3(104)=28$, $268^2=71{,}824<76{,}618$, $\rho=0.9374$); next: jump points $N\ge111$ |
| B | Q15 | a non-vacuous formal statement of #142 accepted upstream | makes the problem formally well posed | revise the patch in `neon4-dossier/upstream-proposal/` |
| C | Q3, Q4 | $\beta_3(52\text{--}84)$, $\beta_4(27\text{--}34)$, $\beta_5(25\text{--}26)$, and $\beta_6(7\text{--}11)$ | bounded-difference densities | **Q3 (through $D=84$), Q4a, and $k=6$ through $D=10$ closed (`computer-assisted` + 5/6-kernel Lean):** $\beta_3(52\text{--}64)=14/65$, $\beta_3(65\text{--}68)=14/69$, $\beta_3(69\text{--}84)=1/5$ (`Cutoff52/65/69Plateau`), $\beta_4(27\text{--}34)=2/5$ (`Cutoff27Plateau`), and $\beta_6(7\text{--}10)=28/41, 277/412, 75/112, 17/26$ + constructive all-period cyclic ceiling $\le 2/3$ (`RothEscapeCascade`, `HigherCutoffsFrontier`); **Q4b tightened:** $5/9\le\beta_5(25\text{--}26)\le 3/5$ (`Cutoff5_25`), and $13/20\le\beta_6(11)\le 15/23$. Next open cutoffs: **$D=85$ ($k=3$)**, $D=35$ ($k=4$), narrowing $[5/9,3/5]$ ($k=5$), and $D=11$ ($k=6$). |
| C | Q8 | $L_2(n)$ ($n\ge18$); $L_3^+$ vs $L_2^+$; rational $L_2(17)=8$ | finite SoS values | strict $L_3^+(\mathbb Z_{13})<L_2^+(\mathbb Z_{13})$ proved (`Lasserre3CyclicSOS`, Rust to $p=23,29$); interval $L_2<0.400$ ($N=28,29$) & cyclic $p=41$ gap proved (`lab/neon_spectral_sos/`); next: rational $L_2(17)=8$ and $L_2(18)$ |
| C | Q10 | $\lim s_3(N)/\sqrt N$; order of $s_4(N)$ and $s_5(N)$ | saturation constant | `SaturationEnergyGap` proves $(N-|A|)^2\le k^2|A|\max(E_{1,1}, E_{2,1})$ separating $k\ge 4$ from $\sqrt N$; 5-kernel `PrimeBaseSaturation` proves $s_k((k+1)^t)\le(k-1)^t$ and sub-$N^{4/5}$ $s_5(43^t)\le 20^t$; next: extend exact tables and sharpen $s_4$ |
| C | Q12 | $r_3(212)\in\{43,44\}$ | one exact value | Ergezer's hard pocket [@ergezer2026]; 43-site model verified (`model-replay.json`), Dec 2 128-cube C&C run undecided (0/128 cubes solved, `grok-dossier/lab/r3_212/cnc-20261202/`) |
| C | Q13, Q14 | Heisenberg $H_m$ ($m>4$), non-abelian & $(\mathbb Z/4)^n$; Maker–Breaker $k\ge5$ | small structures | **Q13 at $m=5$ & all 11/11 order-64 abelian groups closed in Lean:** $\alpha_4(H_5)=42$ (`HeisenbergH5`/`H5AffineCap`), all 11/11 order-64 abelian groups (`Order64AbelianComplete` + 345 pure-RUP LRAT in `lab/order64_lrat/`), infinite $(\mathbb Z/4)^n$ / $D_{2n}$ / $Q_{4n}$ laws, and **51-group order-32 non-abelian atlas** ($Q_{32}=8<9$, `NonAbelianOrder32Splitting`). **Q14:** $k=3,4$ dual Lean + exact $M_{\mathrm{MF}}(5)=28$ (`MakerBreaker5APFinal` + dual C++20/Rust), $31\le M_{\mathrm{BF}}(5)\le37$, and 0-axiom 3-AP AE parity paradox (`lab/neon_spectral_sos/`). Next: exact $\alpha_4((\mathbb Z/4)^4)$, $H_7$, exact $M_{\mathrm{BF}}(5)$, and $k\ge6$ |

Table: Open mathematical questions, ranked within three tiers. Q-numbers follow [P1].

## Problems with the methods

The atlas's methods have four structural limits ([P1, §11]): finite data cannot decide an asymptotic (P1); relaxations are weak by design (P2); the strict-prefix state count grows fast (P3); and the shared machine limits memory (P4). The agenda above respects them: tier A questions are not computational, and the computational questions of tiers B and C are useful as context, not as progress on Q1.

## Blind spots of the literature search

The novelty search did not cover MathSciNet, zbMATH, non-English literature, theses or conference abstracts (G1). Multidimensional analogues, polynomial progressions and the finite-field analogue are mentioned but not studied (G2). For $k\ge5$ the atlas has finite values only (G3).
