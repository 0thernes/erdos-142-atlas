# Glossary

- **`r_k(N)`** — the largest size of `A ⊆ {1,…,N}` with no nonconstant `k`-term AP.
- **AP** — arithmetic progression `a, a+d, …, a+(k−1)d` with `d>0`.
- **Nonconstant / non-trivial** — `d>0` (Lean) vs `d≠0` (informal); agree for `A ⊆ [N]`.
- **`δ(N)`** — `r_k(N)/N`.
- **`G_k(N)`** — the defect `log(N/r_k(N))`; `r_k = N e^{-G}`.
- **`β_k(D)`** — the limiting density with forbidden differences `1..D`; rational, periodic.
- **`L_D`** — `(k−1)D+1`, the length that fits a difference-`D` progression.
- **Scale-change cost** — `δ(L_D)/β_k(D)`; between 1 and `1+D/L_D < k/(k−1)`.
- **N-flow** — the density-increment renormalisation in `N`.
- **D-flow** — the bounded-difference renormalisation in `D`.
- **k-flow** — the construction staircase in `k`.
- **O-C1** — the Digital Exponent Conjecture: `r_k = N exp(−(c_k+o(1))(log N)^{1/⌈log₂ k⌉})`.
- **D1** — `log(1/β_k(D)) = (c_k+o(1))(log D)^{1/⌈log₂ k⌉}`.
- **D2** — slow variation: `β(⌊cD⌋)/β(D) → 1`.
- **Staircase** — the exponent `1/⌈log₂ k⌉` jumping at powers of 2.
- **Adjoint** — `r_k(N) ≥ K ⇔ S_k(K) ≤ N`; `S_k` is the minimal span.
- **Hard pocket** — `r_3(212) ∈ {43,44}`; the exact-value frontier.
- **56/177** — `β_3(12)`; 177-periodic, unique cycle, 96,847 states.
- **54/202** — 54 of 256 subsets of `{1..8}` force 4/9; 202 admit higher.
- **Minimal sufficient family** — a set of forbidden steps that forces the target density; 13 at 4/9.
- **Maximal insufficient family** — a set that still admits higher density; 19 at 4/9.
- **Saturated set** — every outside point completes a `k`-AP; smallest is `~√N`.
- **Hitting set** — `τ = N − r`; the minimum deletions.
- **Entropy bridge** — `log_2 I_k(N)` vs `r_k(N)`; `I_k` counts all AP-free subsets.
- **Salem–Spencer model** — the self-similar 0/1 ternary set; two counting limits.
- **Countermodel** — the `Φ/U` sequence with monotonicity, subadditivity, almost multiplicativity, and sporadic losses.
- **Formula class** — the set of allowed `F_k`; the gauge fixing for #142.
- **Gauge** — asymptotic equivalence `r ~ F`; the trivial fill `F=r`.
- **Vacuity** — `answer := r` makes the Lean theorem `IsEquivalent.refl`.
- **Defect window** — `1/6 ≤ liminf log G_3/loglog N ≤ limsup ≤ 1/2`.
- **T1–T5** — the five candidate truths: Behrend-optimal, log-power, intermediate, no-limit, ill-posed.
- **Four targets** — exponent, constant, multiplicative, relative.
- **VOI** — value of information; the ranking of programs.
- **Corecursive dedupe** — the fixed point of the claim graph; `dedupe(dedupe(C)) = dedupe(C)`.

## Additions (MCode seat, 2026-11-30)

- **`f_{k,D}(n)`** — finite-interval analogue: largest size of a subset of `[n]` with no `k`-term AP of difference at most `D`; `beta_k(D) = lim f_{k,D}(n)/n`.
- **`cap_3(Z_p)`** — the Roth function of the cyclic group: the largest subset of `Z_p` containing no 3-term progression at all. Computed exactly for 59 periods by the MCode seat.
- **Roth escape** — a cutoff whose extremizer is locally but not globally progression-free. `D = 12` is the only one found for `k = 3`, `D <= 16`: its extremizer has 56 residues in `Z_177` and contains a step-13 triple.
- **Tight cycle** — the cycle in the constraint graph on which the potential certificate is exactly tight; it carries the extremal periodic word.
- **Potential certificate** — an integer-valued function `h` on the constraint graph with `h[v] >= h[u] + q*bit(v) - p` on every edge; summing around a cycle bounds the density by `p/q`.
- **Commutation** — the proposed formulation of #142 as the commutation of the three flows. A metaphor, not a theorem (FINDINGS GR54).
- **O'Bryant `r_{k,D}`** — no `k`-term *polynomial* progression of degree at most `D`. **Not** the same object as `beta_k(D)`; the two coincide only at `D = 1` (FINDINGS MC09).
- **Seat** — one model lane with a charter, a report and a claim table. The merge is by claim graph, not by text merge.
- **Tier** — `verified`, `computer-assisted`, `proof-checked`, `reported`, `derived`, `conjecture`, `speculation`, `paper-only`, `unverified`.
- **Class** — one of the ten finding classes: bug, error, issue, problem, concern, dilemma, conflict, gap, hole, blindspot.
