# Falsifiability

Every headline claim of [P1] is stated so that a finite observation would refute it. Table 5 says which observation, and how to look for it. A refutation should be reported as an issue; it becomes a register row with class `error`, and the claim's status becomes `refuted` (it is never deleted).

Table 5: What would refute each claim of the [P1] claims ledger. Numbers follow the ledger.

| # | claim (short) | tag | refuted by | how to test |
|---|---|---|---|---|
| 1 | #142 is open | R | a published asymptotic formula or order of magnitude for some $k\ge3$ | registry, arXiv |
| 2 | $\beta_3(D)=8/27$, $19\le D\le26$ | C | a legal periodic word of density $>8/27$ at some $D\le26$, or a failing certificate step | run a solver; re-run Neon's verifier |
| 3 | exact $\beta_3$, $27\le D\le64$ (closing $52\text{--}64$ at $14/65$, sharp intercept 466) | K + C | a witness above the stated value, an invalid checkpoint, or a legal word exceeding $M_D$ | `verify.py`; Astra C++ checks; `lab/cutoff52-64/` (Rust+Go) + `lean/Cutoff52Plateau.lean` |
| 4 | exact $\beta_4(D)$ through $D=34$ ($2/5$ at $27\text{--}34$, sharp intercept 32), $5/9\le\beta_5(25\text{--}26)\le 3/5$, and exact $\beta_6(5\text{--}10)$ plus $\beta_6(11)\in[13/20,15/23]$ | K + C | a forbidden progression in a maximizing word, an invalid checkpoint, or an admissible word exceeding the certified score cap ($236, 166, 32, 38$) | [Cutoff 27–34](https://github.com/0thernes/erdos-142-atlas/blob/{{commit}}/lab/cutoff27-34/README.md) · [Cutoff 5-term 25–26](https://github.com/0thernes/erdos-142-atlas/blob/{{commit}}/lab/cutoff5-25/README.md) · [Six-term frontier](https://github.com/0thernes/erdos-142-atlas/blob/{{commit}}/lab/zig_dflow_frontier/README.md) |
| 5 | sandwich | P + K | any $D$, $n$, $m$ violating either inequality | it holds at all 64 tabulated three-term cutoffs; a counterexample would be a computation |
| 6 | finite certificate inequality, exact at 29 values | P + C | an $n$ with $r_3(n)>\lfloor(pn+M_D)/q\rfloor$ | compare with OEIS A003002 |
| 7 | no power law | P | a proof that $\beta_3(D)\asymp D^{-\alpha}$ | — (follows from published bounds) |
| 8 | $r_3/r_m\to0$ for $m\ge65$ | P (conditional) | an error in Raghavan's Theorem 1.4 removes $m\ge65$ (then $m\ge513$, $m\ge4097$ remain) | follow the cited bounds |
| 9 | $\mathrm{SA}_1(N)=4N/7$, $N\ge11$ | C + K | a feasible point of value $>4N/7$, or a failing dual | Astra's checker; LP solve |
| 10 | first PSD separation at $N=15$ | C | an exact PSD solution equal to the LP at $N=15$, or a separation at $N\le14$ | `lab/astra_psd_onset/` |
| 11 | $U(N)<N/2$ iff $N\ge17$; $6/13\le\lim U(N)/N\le 0.47450945$; all-round $\mathrm{SA}_t(H_3(N))\ge\frac{2(t+1)}{t^2+3t+3}N$ | K + C + P | a certificate that fails exact re-verification, or a Lean kernel error on `SheraliAdamsBarrier` / `SAHierarchyBlindness` | `verify_sa_round2_certs.py`; 5-kernel Lean audit |
| 12 | $L_2(17)<17/2$ | C | the rational matrix fails exact PSD check | `lab/astra_lasserre2/check.py` |
| 13 | ripple identity | P | an algebra error in the two-line identity | read it |
| 14 | $s_3(N)=\Theta(\sqrt N)$, Lean | K | the Lean build fails, or an extra axiom appears | CI Lean job |
| 15 | library bridge; tautology | K | as for 14 | CI Lean job |
| 16 | log-concavity fails exactly at $N\in\{58,59,63,64,65,74\}$, $N\le92$ | C | a third counter disagreeing on any row | count with any independent program |
| 17 | $H_4=32$, 11/11 abelian order-64 (8/11 in Lean), infinite $(\mathbb Z/4)^n$ dichotomy, and $\alpha_4(H_5)=m_3(\mathrm{AG}(3,5))=42$ | K + C | a 4-AP-free set of size 33 in $H_4$ or 43 in $H_5/\mathrm{AG}(3,5)$, or a Lean kernel error on `Exponent4GroupBound`/`Z4RankObstruction`/`HeisenbergH5` | `lab/z64_control/`, `lab/heisenberg_h5/`, 5-kernel Lean audit |
| 18 | Maker–Breaker thresholds 5 and 10 | C | a winning Breaker strategy at $N=5$ (Maker first) or $N=10$ (Maker second) | game-tree search |

Novelty statements are falsifiable too: a single earlier publication of a value marked "new as far as we can tell" refutes the novelty (not the value). This has happened six times (E01–E05, E16).
