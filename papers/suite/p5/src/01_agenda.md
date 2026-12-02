# Mathematical agenda

## The open questions

The fifteen questions of [P1, §11] are restated here with an assessment of what an answer would change and a first step. "Impact" is a judgement, not a measurement.

| tier | id | question | impact of an answer | first step |
|---|---|---|---|---|
| A | Q1 | an asymptotic formula for $r_k(N)$, any fixed $k\ge3$ | solves #142 | out of reach of every method in the atlas; follow the density-increment literature [@kelleymeka2023; @bloomsisask2023b; @raghavan2026] |
| A | Q11 | $r_3(N)/r_4(N)\to0$? | answers Erdős’s ratio question for $k=3$ | Identify a specific index. Published inputs give a positive upper-density set of small ratios for some $3\le j\le4096$. [P1, Cor. 5.9] |
| A | Q7 | does a fixed level of Sherali–Adams or Lasserre give $o(N)$ on $H_3(N)$? | a "no" (integrality gap) would show that bounded-level relaxations cannot reach #142 | **Sherali–Adams half settled (`proof-checked`):** `lean/SheraliAdamsBarrier.lean` proves $\mathrm{SA}_t(H_3(N))\ge\frac{2(t+1)}{t^2+3t+3}N$ for every $t\ge1$ (strictly beating $2/(t+3)$) and $\mathrm{SA}_1(H_k(N))\ge\frac{(k-1)^2}{k^2-k+1}N$ for all $k\ge3$; the **Lasserre/SDP** fixed-level question remains open |
| B | Q5 | decay rate of $\beta_3(D)$ | ties the bounded-difference model to $r_3$ quantitatively | prove a two-sided bound sharper than [P1, Thm 5.5] |
| B | Q6 | $\lim U(N)/N$ for round-2 Sherali–Adams | quantifies the strongest relaxation computed | narrowed to $[6/13,\,123372457/260000000]$ (width under $0.013$) via kernel-checked `SheraliAdamsBarrier.sa2_full_six_thirteenths` ($U_{\text{full}}(N)\ge 6N/13$) and $N=26$ dual |
| B | Q2 | is $\beta_3(D)=\max_{P>D}\operatorname{cap}_3(\mathbb Z_P)/P$ for $D\ge13$? | would reduce the ladder to cyclic caps | confirmed through $D=64$ by exact $\beta_3(52\text{--}64)=14/65$ (`lab/cutoff52-64/`, `lean/Cutoff52Plateau.lean`); general proof and $D\ge65$ remain open |
| B | Q9 | infinitely many failures of top-coefficient log-concavity? | structural fact about AP-free families | extend Table 6 beyond $N=92$ with two counters |
| B | Q15 | a non-vacuous formal statement of #142 accepted upstream | makes the problem formally well posed | revise the patch in `neon4-dossier/upstream-proposal/` |
| C | Q3, Q4 | $\beta_3(52\text{--}64)$, $\beta_4(27\text{--}34)$, and $\beta_5(25\text{--}26)$ | bounded-difference densities | **Q3 and Q4a closed (`computer-assisted` + 5-kernel Lean):** $\beta_3(52\text{--}64)=14/65$ (sharp intercept 466; `lab/cutoff52-64/`, `lean/Cutoff52Plateau.lean`), $\beta_4(27\text{--}34)=2/5$ (sharp intercept 32; `lab/cutoff27-34/`, `lean/Cutoff27Plateau.lean`); **Q4b tightened:** $5/9\le\beta_5(25\text{--}26)\le 3/5$ (sharp intercept 38, zero checkpoints; `lab/cutoff5-25/`, `lean/Cutoff5_25.lean`). Next open cutoffs: $D=65$ ($k=3$), $D=35$ ($k=4$), and narrowing $[5/9,3/5]$ ($k=5$). |
| C | Q8 | $L_2(n)$ for $n\ge18$; rational $L_2(17)=8$ | finite values | memory-bounded SDP on a larger machine |
| C | Q10 | $\lim s_3(N)/\sqrt N$; order of $s_4(N)$ | saturation constant | extend the exact table past $n=65$ |
| C | Q12 | $r_3(212)\in\{43,44\}$ | one exact value | Ergezer's hard pocket [@ergezer2026]; 2 Dec 128-cube `march_cu` farm ended undecided (`0/128` cubes decided; `cake_lpr`-verified cube cover; `grok-dossier/lab/r3_212/cnc-20261202/`) |
| C | Q13, Q14 | Heisenberg groups $H_m$, $m>4$; Maker–Breaker $k\ge5$ | small structures | **Q13 at $m=5$ closed self-contained:** $\alpha_4(H_5)=m_3(\mathrm{AG}(3,5))=42$ (`lean/HeisenbergH5.lean` 155-plane $+606>0$ double counting + 128.98B-node Rust 10-plane and dual Rust/Go 11-plane exhaustion in `lab/heisenberg_h5/`); all 11 order-64 abelian controls (`lab/z64_control/`) and Maker–Breaker 3-AP (`lean/MakerBreaker3AP.lean`) complete; next: $H_7$ and Maker–Breaker $k\ge5$ |

Table: Open mathematical questions, ranked within three tiers. Q-numbers follow [P1].

## Problems with the methods

The atlas's methods have four structural limits ([P1, §11]): finite data cannot decide an asymptotic (P1); relaxations are weak by design (P2); the strict-prefix state count grows fast (P3); and the shared machine limits memory (P4). The agenda above respects them: tier A questions are not computational, and the computational questions of tiers B and C are useful as context, not as progress on Q1.

## Blind spots of the literature search

The novelty search did not cover MathSciNet, zbMATH, non-English literature, theses or conference abstracts (G1). Multidimensional analogues, polynomial progressions and the finite-field analogue are mentioned but not studied (G2). For $k\ge5$ the atlas has finite values only (G3).
