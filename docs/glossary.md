# Glossary

- **`r_k(N)`** — the largest size of `A ⊆ {1,…,N}` with no nonconstant `k`-term AP.
- **AP** — arithmetic progression `a, a+d, …, a+(k−1)d` with `d>0`.
- **Nonconstant / non-trivial** — `d>0` (Lean) vs `d≠0` (informal); agree for `A ⊆ [N]`.
- **`δ(N)`** — `r_k(N)/N`.
- **`G_k(N)`** — the defect `log(N/r_k(N))`; `r_k = N e^{-G}`.
- **`β_k(D)`** — the limiting density with forbidden differences `1..D`; rational, periodic.
- **`L_D`** — `(k−1)D+1`, the length that fits a difference-`D` progression.
- **Scale-change cost** — `δ(L_D)/β_k(D)`; between 1 and `1+D/L_D < k/(k−1)`.
- **N-flow** — the density-increment renormalization in `N`.
- **D-flow** — the bounded-difference renormalization in `D`.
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
- **Saturated set** — every outside point completes a `k`-AP; `s_3(N) = Θ(√N)` for triples, whereas `s_k(N)/√N → ∞` for every `k ≥ 4` (`SaturationEnergyGap.lean`), with `s_5(43^t) ≤ 20^t ≈ N^{0.796483}` (`PrimeBaseSaturation.lean`).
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
- **Roth escape** — a cutoff whose extremizer is locally but not globally progression-free. At `k = 3`, `D = 12` is the only escape found through `D ≤ 84`: its extremizer has 56 residues in `ℤ/177ℤ` and contains a step-13 triple. Higher-`k` escapes occur at `k = 4` (`D = 11, 12, 13`) and `k = 6` (`D = 5, 7, 8, 9`, separated by the constructive all-period cyclic ceiling `≤ 2/3`).
- **Tight cycle** — the cycle in the constraint graph on which the potential certificate is exactly tight; it carries the extremal periodic word.
- **Potential certificate** — an integer-valued function `h` on the constraint graph with `h[v] ≥ h[u] + q·bit(v) − p` on every edge; summing around a cycle bounds the density by `p/q`.
- **Commutation** — the proposed formulation of #142 as the commutation of the three flows. A metaphor, not a theorem (FINDINGS GR54).
- **O'Bryant `r_{k,D}`** — no `k`-term *polynomial* progression of degree at most `D`. **Not** the same object as `β_k(D)`; the two coincide only at `D = 1` (FINDINGS MC09).
- **Seat** — one model lane with a charter, a report and a claim table. The merge is by claim graph, not by text merge.
- **Tier** — `verified`, `computer-assisted`, `proof-checked`, `reported`, `derived`, `conjecture`, `speculation`, `paper-only`, `unverified`.
- **Class** — one of the ten finding classes: bug, error, issue, problem, concern, dilemma, conflict, gap, hole, blindspot.

## Additions (v0.17.0–v0.20.0, Editions 6.0–8.0)

- **Rook-Placement SA / Følner dual** — non-overlapping affine progression coverings on multiplicative grids (e.g. `2^a 3^b` and `2^a 9^b`) proving exact `lim U_full(N)/N = 6/13`, `lim SA_2(H_4)/N = 21/34`, `lim SA_2(H_5)/N = 52/73`, and `8/21 ≤ SA_3(H_3)/N ≤ 8/19 < 6/13` (`SA2ExactLimit.lean`, `SA2ExactSixThirteenths.lean`, `RookFolnerSA.lean`).
- **Lasserre / Boolean SoS hierarchy (`L_t`, `L_t^+`)** — degree-`2t` positive-semidefinite moment relaxation on `H_3(N)` or cyclic groups `ℤ/pℤ`. Proved strictly separated at level 3 vs level 2 on `ℤ_13` (`Lasserre3CyclicSOS.lean`) and unconditionally bounded below by `N^{2/3}/2` for all `N ≥ 1000` at level 2 (`lab/neon_spectral_sos/`).
- **Avoider–Enforcer (`AE`)** — the misère dual of Maker–Breaker in which Avoider tries to avoid completing a `k`-AP while Enforcer tries to force one; exhibits universal all-`N,k` Step-2 parity monotonicity, constructive `+1`-Shift Duality, complete all-`N` `k = 3` parity flip (`4:Av, 5:Enf, 6:Av, 7:Enf`), and quadruple `k = 4` parity oscillation (`10–15` AF / `11–16` EF; `AvoiderEnforcerOscillation.lean`).
- **Order-64 Commutator Rigidity Staircase** — unconfounded five-group hierarchy of order 64 isolating a pure commutator-rank drop at identical order spectrum `(1,7,56,0)` and 448 unordered 4-APs (`α_4(ℤ_4^3) = α_4(H_4^{(2)}) = α_4(ℤ_2 × Q_8 × ℤ_4) = 36 > α_4(Twist2) = 34 > α_4(H_4) = 32`, plus central-square decoupling control `α_4(Q_8 × Q_8) = 28`; `Order64CommutatorStaircase.lean`).
- **Finite-group capacity (`α_k(G)`)** — largest subset cardinality of a finite group `G` containing no `k` distinct elements in right progression `{a, ag, …, ag^{k−1}}`; kept distinct from interval density `α_k(N) = r_k(N)/N`.
- **Binary-Totalizer Lean LRAT** — pure-RUP unsatisfiability certificates using a compact binary-totalizer cardinality encoding replayed inside Lean 4's kernel (e.g., 112,319-step proof of `α_4(H_4) = 32` in `Order64CommutatorStaircase.lean` and `Order64_Z8xZ8_LRAT.lean`).
- **Saturation separation & Behrend log-base convention** — the `k`-AP saturation number `s_k(N)` satisfies the universal `√(3/2)` barrier and uniform constant-16 energy bound (`SaturationEnergyGap.lean`, `PrimeBaseSaturation.lean`, `SaturationK4Exact.lean`); Behrend-type exponents convert between natural logarithm (`c_e = 2√(2 ln 2) ≈ 2.354820`) and base-2 logarithm (`c_2 = c_e / √(ln 2) = 2√2 ≈ 2.828427`) — never confuse the two bases (`papers/suite/tools/check_constants.py`).
