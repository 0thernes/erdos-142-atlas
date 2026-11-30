# Methods

What each method gives, what it costs, and what it cannot do. The method zoo behind `BOUND_ZOO.csv`.

| Method | Gives | Cost | Cannot |
|---|---|---|---|
| Density increment (Roth) | qualitative `o(N)`; quantitative log bounds | high | sharp exponent |
| Almost periodicity (Croot–Sisask) | `1+c` log barrier; 1/9 | medium | quasipolynomial gap |
| Sifting (Kelley–Meka) | 1/12; polynomial density dependence | high | general k without inverse theorem |
| Raghavan iteration | 1/6 (log N/log log N) | high | remove log log loss (Kıral claims) |
| Higher-order Fourier / inverse theorems | LSS `(log log N)^{c_k}` | very high | explicit constants; effective N |
| Polynomial method / slice rank | cap set `2.756^n` | low | integers (carries) |
| Partition rank | k=4 finite fields | medium | integers |
| Hypergraph containers | independence bounds | medium | sharp constants |
| Flag algebras | Turán-type densities | medium | AP-specific structure |
| Hypergraph removal | qualitative Szemerédi | high | quantitative |
| Ergodic theory | qualitative; structure | high | rates |
| Entropy decrement | qualitative | medium | rates |
| Fourier / Bohr sets | density increment | high | sharp exponent |
| Quadratic forms / sphere | Behrend lower bound | low | upper bound |
| Convex geometry / Brunn–Minkowski | Behrend optimality (proposed) | medium | carry/parity |
| Coding theory / Delsarte LP | upper bounds (proposed) | medium | AP-specific scheme |
| LP/SDP / Lasserre | integrality gap (proposed) | medium | level-1 is linear |
| Renormalisation group | critical exponent (proposed) | medium | rigour |
| Finite-size scaling | exponent fitting | low | asymptotic data |
| SAT/ILP/CP | exact values; hard pocket | high | asymptotic |
| DRAT/LRAT | certificates | medium | mathematical insight |
| Lean/Coq | formal verification | very high | discovery |
| AI proof search | conjectures; proof sketches | medium | trust |
| Monte Carlo / genetic search | constructions | low | proof |
| Comparative asymptotics | transfer heuristics | low | theorems |
| Belief elicitation | calibrated priors | low | truth |

## The three flows

- **N-flow:** density increment; state = density; step = Bohr set; fixed point = method exponent.
- **D-flow:** bounded differences; state = finite history; step = max-plus cycle mean; fixed point = β_k(D).
- **k-flow:** construction family; state = dimension; step = Rankin/EHPS; fixed point = staircase.

## The four targets

Exponent → constant → multiplicative → relative. A method that reaches one has not reached the next.

## The two bridges

- **Scale comparison:** `δ(L_D)/β_k(D) → 1` off a log-density-zero set; slow variation of either gives the other.
- **Entropy bridge:** `log I_k(N) = Θ(r_k(N))`; sharp on a log-density-one set; all-N open.

## The two no-gos

- **Countermodel:** monotonicity + subadditivity + almost multiplicativity + accurate deficit do not force an asymptotic.
- **Naive LP:** the level-1 relaxation is linear; the integrality gap is the whole problem.
