# Mathematical and computational limits

Erdős #142 asks for an explicit asymptotic equivalent for the largest size $r_k(N)$ of a $k$-term progression-free subset of an $N$-site interval, at each fixed $k\ge3$. The problem remains open. The atlas records several different extremal quantities. Their hypotheses determine which comparisons are valid. [Problem statement](https://www.erdosproblems.com/142) · [Notation](docs/NOTATION.md)

| Quantity | Established in the cited sources | Outstanding question |
|---|---|---|
| Unrestricted $r_3(N)$ | The exact table reaches $r_3(211)=43$, and $43\le r_3(212)\le44$. For large $N$ the atlas gives an interval for the lower and upper limiting defect exponents. | Determine $r_3(212)$ or give a ratio-one asymptotic formula. [Atlas](ATLAS.md) |
| Bounded-difference density $\beta_k(D)$ | The consecutive exact cutoff tables reach **84** for triples ($\beta_3(52\text{--}64)=14/65$, $\beta_3(65\text{--}68)=14/69$, $\beta_3(69\text{--}84)=1/5$), **34** for four terms ($\beta_4(27\text{--}34)=2/5$), **24** for five terms ($5/9\le\beta_5(25\text{--}26)\le 3/5$), and **10** for six terms ($13/20\le\beta_6(11)\le 15/23$), supplying **118 additional exact entries** beyond Raff–Zeilberger 2009. | Close the next open cutoffs ($D=85$ for $k=3$, $D=35$ for $k=4$, narrowing $[5/9,3/5]$ for $k=5$, $D=11$ for $k=6$). Finite cutoff values alone cannot select an asymptotic exponent. [Certificates and constructions](papers/suite/FRONTIER-ADDENDUM.md) |
| Cyclic triple capacities | MCode obtained 52 numeric optima among periods 3 through 60. Six entries in that range and its separate entry at period 177 are null. An independent density argument gives a uniform bound for periods at least 13. | Individual capacities can remain unknown even when a uniform density bound is proved. [Register MCB05](BOUND_ZOO.csv) · [Proof scope](FORMALIZATION.md) |
| Minimum size of a maximal $k$-progression-free set | For $k\ge4$, size $s$ obeys $N\le s^2$, with $N\le s(s-1)+1$ for odd $s$. | Determine the asymptotic order of the minimum for four terms. Its objective differs from the maximum defining $r_k(N)$. [Proof and finite census](lab/saturation_endpoints/README.md) |

## Verifying a claim

The label `proof-checked` applies to the stated Lean declaration and its hypotheses. A computational upper bound may have a separate certificate checker. A periodic witness proves a lower bound once its legality is checked through wraparound. The formal conjecture still contains its declared admission. Published estimates and their proof status are indexed individually. [Formalization](FORMALIZATION.md) · [Claim register](CLAIMS.md)

The source inventory identifies the parser used on each file. Hashes establish byte identity. The publication tests check that chapters, formulas, evidence links and exhibits survive export. Timings in the solver report are specific to the recorded machine, inputs and benchmark procedure. Worldwide priority and outside reproduction require separate evidence. [Source audit](AUDIT_REVIEW.md) · [Edition checks](docs/research/EDITION_CHECKS.md) · [Graph benchmark](lab/mcode_graph_replay.md)
