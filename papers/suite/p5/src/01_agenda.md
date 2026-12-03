# Mathematical agenda

## The open questions

The fifteen questions of [P1, §11] are restated here with an assessment of what an answer would change and a first step. "Impact" is a judgement, not a measurement.

| tier | id | question | impact of an answer | first step |
|---|---|---|---|---|
| A | Q1 | an asymptotic formula for $r_k(N)$, any fixed $k\ge3$ | solves #142 | out of reach of every method in the atlas; follow the density-increment literature [@kelleymeka2023; @bloomsisask2023b; @raghavan2026] |
| A | Q11 | $r_3(N)/r_4(N)\to0$? | answers Erdős’s ratio question for $k=3$ | Identify a specific index. Published inputs give a positive upper-density set of small ratios for some $3\le j\le4096$. [P1, Cor. 5.9] |
| A | Q7 | does a fixed level of Sherali–Adams or Lasserre give $o(N)$ on $H_3(N)$? | a "no" (integrality gap) would show that bounded-level relaxations cannot reach #142 | **Sherali–Adams half settled (`proof-checked`):** `lean/SheraliAdamsBarrier.lean` proves $\mathrm{SA}_t(H_3(N))\ge\frac{2(t+1)}{t^2+3t+3}N$ for every $t\ge1$ (strictly beating $2/(t+3)$) and $\mathrm{SA}_1(H_k(N))\ge\frac{(k-1)^2}{k^2-k+1}N$ for all $k\ge3$, while 5-kernel `lean/SheraliAdamsHierarchyBarrier.lean` proves $\mathrm{SA}_t^{\mathrm{full}}(H_k(N))\ge\frac{k-1}{t+k}N$ for all $k\ge3,t\ge1,N\ge1$; the **Lasserre/SDP** fixed-level question remains open |
| B | Q5 | decay rate of $\beta_3(D)$ | ties the bounded-difference model to $r_3$ quantitatively | prove a two-sided bound sharper than [P1, Thm 5.5] |
| B | Q6 | $\lim U(N)/N$ for round-2 Sherali–Adams | quantifies the strongest relaxation computed | **CLOSED (`proof-checked`, v0.17.0):** `lean/SA2ExactLimit.lean` proves $\lim_{N\to\infty} U_{\mathrm{full}}(N)/N = 6/13$ unconditionally (collapsing $[6/13, 1137/2423]$ to zero gap), paired with exact all-$k$ $\mathrm{SA}_1$ in `lean/SAHierarchyExact.lean` |
| B | Q2 | is $\beta_3(D)=\max_{P>D}\operatorname{cap}_3(\mathbb Z_P)/P$ for $D\ge13$? | would reduce the ladder to cyclic caps | confirmed through **$D=84$** by exact $\beta_3(52\text{--}64)=14/65$, $\beta_3(65\text{--}68)=14/69$, $\beta_3(69\text{--}84)=1/5$ (`lean/Cutoff52Plateau.lean`, `lean/Cutoff65Plateau.lean`, `lean/Cutoff69Plateau.lean`); general proof and $D\ge85$ remain open |
| B | Q9 | infinitely many failures of top-coefficient log-concavity? | structural fact about AP-free families | **extended through $N=100$ (triple-verified C++/Zig/Rust, closing OI24) plus new quadruple-corroborated failure at jump $N=104$** ($r_3(104)=28$, $268^2=71{,}824<76{,}618$, $\rho=0.9374$); next: jump points $N\ge111$ |
| B | Q15 | a non-vacuous formal statement of #142 accepted upstream | makes the problem formally well posed | revise the patch in `neon4-dossier/upstream-proposal/` |
| C | Q3, Q4 | $\beta_3(52\text{--}84)$, $\beta_4(27\text{--}34)$, $\beta_5(25\text{--}26)$, and $\beta_6(7\text{--}11)$ | bounded-difference densities | **Q3 (through $D=84$), Q4a, and $k=6$ through $D=10$ closed (`computer-assisted` + 5/6-kernel Lean):** $\beta_3(52\text{--}64)=14/65$, $\beta_3(65\text{--}68)=14/69$, $\beta_3(69\text{--}84)=1/5$ (`Cutoff52/65/69Plateau`), $\beta_4(27\text{--}34)=2/5$ (`Cutoff27Plateau`), and $\beta_6(7\text{--}10)=28/41, 277/412, 75/112, 17/26$ + constructive all-period cyclic ceiling $\le 2/3$ (`RothEscapeCascade`, `HigherCutoffsFrontier`); **Q4b tightened:** $5/9\le\beta_5(25\text{--}26)\le 3/5$ (`Cutoff5_25`), and $13/20\le\beta_6(11)\le 15/23$. Next open cutoffs: **$D=85$ ($k=3$)**, $D=35$ ($k=4$), narrowing $[5/9,3/5]$ ($k=5$), and $D=11$ ($k=6$). |
| C | Q8 | $L_2(n)$ for $n\ge18$; rational $L_2(17)=8$ | finite values | memory-bounded SDP on a larger machine |
| C | Q10 | $\lim s_3(N)/\sqrt N$; order of $s_4(N)$ | saturation constant | `lean/SaturationEnergyGap.lean` proves $(N-|A|)^2\le k^2|A|\max(E_{1,1}, E_{2,1})$ separating $k\ge 4$ from $\sqrt N$; next: extend exact table past $n=65$ and sharpen $s_4$ |
| C | Q12 | $r_3(212)\in\{43,44\}$ | one exact value | Ergezer's hard pocket [@ergezer2026]; 43-site model verified (`model-replay.json`), Dec 2 128-cube C&C run undecided (0/128 cubes solved, `grok-dossier/lab/r3_212/cnc-20261202/`) |
| C | Q13, Q14 | Heisenberg groups $H_m$, $m>4$; $(\mathbb Z/4)^n$ ($n\ge4$); Maker–Breaker $k\ge5$ | small structures | **Q13 at $m=5$ closed self-contained:** $\alpha_4(H_5)=m_3(\mathrm{AG}(3,5))=42$ (`lean/HeisenbergH5.lean`, `lean/H5AffineCap.lean`, `lab/heisenberg_h5/`, `lab/neon_frontier_chain/`); all 11 order-64 abelian controls (`lab/z64_control/`, 8/11 in Lean incl. `Exponent4GroupBound` + infinite $(\mathbb Z/4)^n$ dichotomy `Z4RankObstruction`, order-256 $120\le\alpha_4((\mathbb Z/4)^4)\le135$) and Maker–Breaker 3-AP/4-AP (`MakerBreaker3AP.lean`, `MakerBreaker4AP.lean`) complete. **Q14 Maker-first at $k=5$ closed:** $M_{\mathrm{MF}}(5)=28$ exact (`lean/MakerBreaker5APFinal.lean` proves $N\ge28$; dual C++20/Rust proves $N\le27$) and $31\le M_{\mathrm{BF}}(5)\le37$ (dual C++20/Rust). Next: exact $\alpha_4((\mathbb Z/4)^4)$, $H_7$, exact $M_{\mathrm{BF}}(5)$, and $k\ge6$ |

Table: Open mathematical questions, ranked within three tiers. Q-numbers follow [P1].

## Problems with the methods

The atlas's methods have four structural limits ([P1, §11]): finite data cannot decide an asymptotic (P1); relaxations are weak by design (P2); the strict-prefix state count grows fast (P3); and the shared machine limits memory (P4). The agenda above respects them: tier A questions are not computational, and the computational questions of tiers B and C are useful as context, not as progress on Q1.

## Blind spots of the literature search

The novelty search did not cover MathSciNet, zbMATH, non-English literature, theses or conference abstracts (G1). Multidimensional analogues, polynomial progressions and the finite-field analogue are mentioned but not studied (G2). For $k\ge5$ the atlas has finite values only (G3).
