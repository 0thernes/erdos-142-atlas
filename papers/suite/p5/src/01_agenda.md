# Mathematical agenda

## The open questions

The fifteen questions of [P1, §11] are restated here with an assessment of what an answer would change and a first step. "Impact" is a judgement, not a measurement.

| tier | id | question | impact of an answer | first step |
|---|---|---|---|---|
| A | Q1 | an asymptotic formula for $r_k(N)$, any fixed $k\ge3$ | solves #142 | out of reach of every method in the atlas; follow the density-increment literature [@kelleymeka2023; @bloomsisask2023b; @raghavan2026] |
| A | Q11 | $r_3(N)/r_4(N)\to0$? | answers Erdős’s ratio question for $k=3$ | Identify a specific index. Published inputs give a positive upper-density set of small ratios for some $3\le j\le4096$. [P1, Cor. 5.9] |
| A | Q7 | does a fixed level of Sherali–Adams or Lasserre give $o(N)$ on $H_3(N)$? | a "no" (integrality gap) would show that bounded-level relaxations cannot reach #142 | construct a feasible moment sequence of value $cN$ at every $N$ for round 2 (the data say $c<0.475$) |
| B | Q5 | decay rate of $\beta_3(D)$ | ties the bounded-difference model to $r_3$ quantitatively | prove a two-sided bound sharper than [P1, Thm 5.5] |
| B | Q6 | $\lim U(N)/N$ for round-2 Sherali–Adams | quantifies the strongest relaxation computed | a positive lower bound via an explicit dual-feasible family |
| B | Q2 | is $\beta_3(D)=\max_{P>D}\operatorname{cap}_3(\mathbb Z_P)/P$ for $D\ge13$? | would reduce the ladder to cyclic caps | test at $D=52$ (Q3); look for a proof via periodic optima |
| B | Q9 | infinitely many failures of top-coefficient log-concavity? | structural fact about AP-free families | extend Table 6 beyond $N=92$ with two counters |
| B | Q15 | a non-vacuous formal statement of #142 accepted upstream | makes the problem formally well posed | revise the patch in `neon4-dossier/upstream-proposal/` |
| C | Q3, Q4 | $\beta_3(52)\in[14/65,11/48]$, $\beta_4(D)\in[2/5,11/27]$ for $27\le D\le34$, and $\beta_5(25)\in[5/9,5/8]$ | bounded-difference densities | A four-term witness beating $2/5$ needs period at least 82. Attaining $11/27$ requires a multiple of 27 of size at least 108. An upper certificate below $11/27$ would narrow the interval. |
| C | Q8 | $L_2(n)$ for $n\ge18$; rational $L_2(17)=8$ | finite values | memory-bounded SDP on a larger machine |
| C | Q10 | $\lim s_3(N)/\sqrt N$; order of $s_4(N)$ | saturation constant | extend the exact table past $n=65$ |
| C | Q12 | $r_3(212)\in\{43,44\}$ | one exact value | Ergezer's hard pocket [@ergezer2026] |
| C | Q13, Q14 | Heisenberg groups $H_m$, $m>4$; Maker–Breaker $k\ge5$ | small structures | $\mathbb Z_{64}=24$ and all 11 order-64 abelian controls are now complete (`lab/z64_control/`, `lean/Order64Abelian.lean`) and Maker–Breaker 3-AP is kernel-proved for all $N$ (`lean/MakerBreaker3AP.lean`); next: pin $H_5\in[42,44]$ and extend Maker–Breaker to $k\ge5$ |

Table: Open mathematical questions, ranked within three tiers. Q-numbers follow [P1].

## Problems with the methods

The atlas's methods have four structural limits ([P1, §11]): finite data cannot decide an asymptotic (P1); relaxations are weak by design (P2); the strict-prefix state count grows fast (P3); and the shared machine limits memory (P4). The agenda above respects them: tier A questions are not computational, and the computational questions of tiers B and C are useful as context, not as progress on Q1.

## Blind spots of the literature search

The novelty search did not cover MathSciNet, zbMATH, non-English literature, theses or conference abstracts (G1). Multidimensional analogues, polynomial progressions and the finite-field analogue are mentioned but not studied (G2). For $k\ge5$ the atlas has finite values only (G3).
