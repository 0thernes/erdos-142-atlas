# Falsifiability

Every headline claim of [P1] is stated so that a finite observation would refute it. Table 5 says which observation, and how to look for it. A refutation should be reported as an issue; it becomes a register row with class `error`, and the claim's status becomes `refuted` (it is never deleted).

Table 5: What would refute each claim of the [P1] claims ledger. Numbers follow the ledger.

| # | claim (short) | tag | refuted by | how to test |
|---|---|---|---|---|
| 1 | #142 is open | R | a published asymptotic formula or order of magnitude for some $k\ge3$ | registry, arXiv |
| 2 | $\beta_3(D)=8/27$, $19\le D\le26$ | C | a legal periodic word of density $>8/27$ at some $D\le26$, or a failing certificate step | run a solver; re-run Neon's verifier |
| 3 | exact $\beta_3$, $27\le D\le51$; $D=52$ interval | C | a witness above the stated value, or a history set exceeding $M_D$ | `verify.py`; Astra's C++ checks |
| 4 | exact $\beta_4(D)$ through $D=26$ | C | a forbidden progression in a maximizing word, an invalid checkpoint, or an admissible word exceeding the certified score cap 236 at cutoff 22 or 166 at cutoff 23 | [Cutoff-22 upper certificate](https://github.com/0thernes/erdos-142-atlas/blob/{{commit}}/lab/cutoff22-future/README.md) · [Cutoff-23 certificate and plateau proof](https://github.com/0thernes/erdos-142-atlas/blob/{{commit}}/lab/cutoff23-26/README.md) |
| 5 | sandwich | P | any $D$, $n$, $m$ violating either inequality | it holds at all 51 tabulated cutoffs; a counterexample would be a computation |
| 6 | finite certificate inequality, exact at 29 values | P + C | an $n$ with $r_3(n)>\lfloor(pn+M_D)/q\rfloor$ | compare with OEIS A003002 |
| 7 | no power law | P | a proof that $\beta_3(D)\asymp D^{-\alpha}$ | — (follows from published bounds) |
| 8 | $r_3/r_m\to0$ for $m\ge65$ | P (conditional) | an error in Raghavan's Theorem 1.4 removes $m\ge65$ (then $m\ge513$, $m\ge4097$ remain) | follow the cited bounds |
| 9 | $\mathrm{SA}_1(N)=4N/7$, $N\ge11$ | C + K | a feasible point of value $>4N/7$, or a failing dual | Astra's checker; LP solve |
| 10 | first PSD separation at $N=15$ | C | an exact PSD solution equal to the LP at $N=15$, or a separation at $N\le14$ | `lab/astra_psd_onset/` |
| 11 | $U(N)<N/2$ for $N\ge17$; limit $\le0.47450945$ | C + P | a certificate that fails exact re-verification, or a feasible point with $U(N)\ge N/2$ at some $N\ge17$ | `verify_sa_round2_certs.py`; an exact LP solve |
| 12 | $L_2(17)<17/2$ | C | the rational matrix fails exact PSD check | `lab/astra_lasserre2/check.py` |
| 13 | ripple identity | P | an algebra error in the two-line identity | read it |
| 14 | $s_3(N)=\Theta(\sqrt N)$, Lean | K | the Lean build fails, or an extra axiom appears | CI Lean job |
| 15 | library bridge; tautology | K | as for 14 | CI Lean job |
| 16 | log-concavity fails exactly at $N\in\{58,59,63,64,65,74\}$, $N\le92$ | C | a third counter disagreeing on any row | count with any independent program |
| 17 | $H_4$ value 32 and abelian controls | C | a 4-AP-free set of size 33 in $H_4$, or a better abelian set | exhaustive search; MILP |
| 18 | Maker–Breaker thresholds 5 and 10 | C | a winning Breaker strategy at $N=5$ (Maker first) or $N=10$ (Maker second) | game-tree search |

Novelty statements are falsifiable too: a single earlier publication of a value marked "new as far as we can tell" refutes the novelty (not the value). This has happened six times (E01–E05, E16).
