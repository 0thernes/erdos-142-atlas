# Hypotheses — Erdős #142

Every hypothesis has: statement, evidence, falsification, status, label. Status is open unless stated. The five candidate truths T1–T5 are the macro-hypotheses; O-C1, D1/D2, E1, S1, N1/N2 are the local ones.

---

## T1 — Behrend-optimal (the folklore)

**Statement.** For every k≥3, `r_k(N) = N exp(−(c_k+o(1))(log N)^{1/⌈log₂ k⌉})`; for k=3, exponent 1/2; `c_3 ≤ 2√ln(250/73)` under the leading-constant hypothesis. [Replayed construction](seats/astra-constant-replay.md) *Update 2026-12-01:* the Elsholtz–Roth preprint arXiv:2611.40206v1 (reported, not replayed) gives `c_3 ≤ C√ln 2 < 2.17035` (BOUND_ZOO ERB01).
**Evidence.** Behrend 1946; Elkin 2008; EHPS 2024; 555tery 2026; Elsholtz–Roth 2026 (reported); Kalai 2024: "common belief is 1/2"; the k-flow constructions have exactly this staircase.
**Falsification.** A construction with exponent < 1/2 for k=3; an upper bound with exponent > 1/2; a proof that the constant is 0.
**Status.** Open. **Label.** Conjecture (ours for the general staircase; folklore for k=3).

## T2 — Log-power

**Statement.** `r_k(N) = N/(log N)^{θ_k+o(1)}` with `θ_k>0`; for k=3, θ≈1.
**Historical evidence.** The 2009 poll included this possibility. For triples, Raghavan’s defect lower bound grows faster than every fixed multiple of `log log N`. [Theorem 1.4](https://arxiv.org/html/2603.27045v3)
**Falsification for triples.** T2 requires `G_3(N)=(θ_3+o(1))log log N`, contradicting Theorem 1.4.
**Status for the displayed universal statement and its `k=3` instance.** `refuted`. **Label.** `derived`. Historical poll provenance is retained.

## T3 — Intermediate

**Statement.** `r_k(N) = N exp(−(c+o(1))(log N)^α)` with `0<α<1/2`; the truth is between Behrend and log-power.
**Evidence.** The method's exponent has moved 1/12 → 1/9 → 1/6; the method may converge to an intermediate fixed point.
**Falsification for triples.** Either a proof of exponent 1/2 or a proof that the exponent limit fails would refute T3. A construction at exponent 1/2 is compatible with T3. Raghavan already rules out `α<1/6`.
**Status.** Open. **Label.** Conjecture.

## T4 — No limit

**Statement.** There is no function `F` in the formula class with `r_k(N)/F(N)→1`; the ratio oscillates; at most a subsequence formula holds.
**Evidence.** jleng01's question; the Salem–Spencer counting model has limit-point set the interval `[1, 2^{log₃ 2}] = [1, 1.5486]` (liminf 1, limsup 1.5486; the values 1 and 1.2915 are two points, not the whole set; Grok G5); the countermodel has sporadic losses; the bounds allow it.
**Falsification.** A proof of a relative formula in the agreed class. Even vanishing doubling loss alone would leave the formula unspecified.
**Status.** Open. **Label.** Hypothesis (underrated).

## T5 — Which formula class?

**Statement.** Any formal search for an explicit equivalent needs a noncircular convention. [Roadmap 28, §5](lab/angle28/Doubling.pdf) proposes a restricted benchmark for the log deficit using finite rational combinations of sublinear powers of log length and the iterated logarithm.
**Evidence.** `erdos_142.answer := sorry`; `answer := r` makes the theorem `IsEquivalent.refl`; no published formula class; "explicit" undefined.
**Falsification.** A published formula class with a non-trivial theorem.
**Status.** Open (partially fixed by `Opus142Vacuity.lean`). **Label.** Verified formal fact + conceptual claim.

---

## Q1 — The quantifier order (diagonal limits)

**Statement.** The density `a(k,N)=r_k(N)/N` does not have a commuting double limit: `lim_k lim_N a = 0` (Szemerédi at fixed k) while `lim_N lim_k a = 1` (for `k>N` the whole interval qualifies). Moreover, there is a single nondecreasing schedule `k(N)→∞` with `k(N)=o(log N)` whose subsequential density limit set is all of `[0,1]`.
**Evidence.** ADL1–ADL3 in `seats/astra-diagonal-limits.md`; finite check `lab/astra_audit/check_diagonal.py`; Brown–Freedman 1989 for the growing-length comparison (no priority claimed). The digit-deletion bound `r_k(N) ≥ ceil(N(1−1/p)^m)` is elementary and finite.
**Consequences.** (i) "The three flows commute" is a fixed-k statement, not a bare density statement. (ii) The order of limits is part of the problem specification. (iii) A formula depending on growing k is an additional theorem.
**Status.** Derived (the two iterated limits and the schedule). **Label.** Derived; finite check computer-assisted.

---

## Q2 — The Fekete obstruction

**Statement.** Fekete's subadditivity lemma gives the limit of `r_k(N)/N` when the sequence is subadditive, but it cannot guarantee the existence of the constant in `exp(−c√log N)` at the scale where the Behrend constant lives. The existence of the constant a formula would have to name is itself unproven.
**Evidence.** `erdosproblemaday.com/day/142-white-whale` (26 Jul 2026), independent Opus 5 derivation reported there; the near-subadditivity argument from Fable 5.
**Independent check.** [Roadmap 28, §4](lab/angle28/Doubling.pdf) gives a separate concave profile with full doubling and density tending to zero. Its normalized deficit has subsequential limits 5/600 and 7/600. The original P8 model already has a leading constant. **Label.** paper-only.

## Q3 — The opposite regime (`N` bounded in terms of `k`)

**Statement.** For `N` bounded in terms of `k`, `r_k(N)` has exact formulas, but they fracture into arithmetic casework (mod 2, mod 6, …) rather than staying smooth.
**Evidence.** White-whale page; two independent models. The exact regime is not progress on #142, but it is a cautionary data point.
**Status.** Derived side-result; label reported. **First experiment.** Compute exact `r_k(N)` for `N ≤ 20`, `k ≥ N`; classify the casework.

**Theorem (derived 2026-11-30; boundary corrected 2026-12-01).** For `1 ≤ N ≤ 2k`: `r_k(N)=N` for `N<k`; `r_k(N)=N−1` for `k≤N≤2k−2` (`2k−N` maximizers); `N−1` for `N=2k−1` with `k` odd (1 maximizer); `N−2` for `N=2k−1` with `k=2m` (`3m(m+1)/2` maximizers); `N−2` for `N=2k` (`⌈k/2⌉²` maximizers). The earlier one-deletion claim `k≥⌈(N+1)/2⌉ ⇒ N−1` is false at the boundary: at `N=7,k=4`, the step-one intervals share site 4, but `1,3,5,7` misses it, so two deletions are needed. The checker covers 2,544 pairs (`lab/astra_boundary/check.py`; ABDY1). **Label.** Derived + computer-assisted; counts priority unverified.

---

## O-C1 — The Digital Exponent Conjecture (our synthesis)

**Statement.** For every k≥3, `r_k(N) = N exp(−(c_k+o(1))(log N)^{1/⌈log₂ k⌉})`, with `c_k>0`.
- At `k=3` the conjectured exponent is 1/2 and the checked construction gives `c_3 ≤ 2√ln(250/73)` if this constant exists; the Elsholtz–Roth preprint (reported) gives `c_3 < 2.17035`.
- k=4: 1/2; k=5..8: 1/3; k=9..16: 1/4; a devil's staircase.
- The exponent is the binary information content of k; the constant is a sphere-packing constant.
**Evidence.** Rankin/O'Bryant/Hunter lower bounds; EHPS constant; the k-flow's dimension `⌈log₂ k⌉`.
**Falsification.** A construction with exponent < 1/⌈log₂ k⌉; an upper bound with exponent > 1/⌈log₂ k⌉ that is tight; a k=3 construction with exponent below 1/2. (A smaller natural-log constant at exponent 1/2, such as 555tery's 2.219010 or Elsholtz–Roth's < 2.17035, does not falsify O-C1; it moves `c_3`.)
**Status.** Open. **Label.** Conjecture (ours).

## D1 — Bounded-difference decay

**Statement.** For every fixed k≥3, `log(1/β_k(D)) = (c_k+o(1))(log D)^{1/⌈log₂ k⌉}`.
**Evidence.** The D-flow table for k=3 now reaches **D=84** (`β_3` decays from `2/3` down to `1/5`, with exact cutoffs `D=52..64: 14/65`, `D=65..68: 14/69`, `D=69..84: 1/5` and 118 additional exact entries across `k=3..6` beyond Raff–Zeilberger 2009); the period grows, yet finite drop fits still cannot separate candidate exponents.
**Falsification.** A fit at larger D with a different exponent; a proof that `β` has a different shape; a persistent plateau.
**Status.** Open. **Label.** Conjecture (ours).

## D2 — Slow variation

**Statement.** `β_k(⌊cD⌋)/β_k(D) → 1` for every fixed c>0 (or the same for `δ`).
**Evidence.** The scale comparison theorem; the sandwich; the log-density-one result; the finite-range table is too short to test.
**Falsification.** A persistent dip: `β(2D)/β(D) ≤ 1−ε` along an infinite sequence.
**Status.** Open. **Label.** Conjecture (ours). If D1+D2 hold, the scale comparison gives O-C1.

## E1 — Entropy bridge

**Statement.** `log_2 I_k(N) = (1+o(1)) r_k(N)` for all N (or all large N).
**Evidence.** Morris–Ortega–Rué: Θ all N; ratio 1+o(1) on an infinite sequence for k≥5; Pollard–Codex: ratio 1 on a log-density-one set. Tianchi Yang, arXiv 2611.39808v1 Thm 5.2 (reported; an outlined application, not a full proof): `a_k(n) = 2^{(1+o(1)) r_k(n)}` for every fixed k≥3 along a set of logarithmic density one chosen independently of k (BOUND_ZOO YAB01). The finite ratio `log₂ I_3/r_3 ∈ [1.60,1.78]` at N=20..32 (B045) is far from 1; the asymptotic statements do not predict the finite range.
**Falsification.** A sequence of N with `log I/r` bounded away from 1; a counting lower bound that separates.
**Status.** Open at the sharp all-N level. **Label.** Conjecture (ours for the sharp all-N; the Θ is verified).

## S1 — Saturation scale

**Statement.** The smallest saturated `k`-AP-free subset of `[N]` has size `N^{1/2+o(1)}` for k=3.
**Evidence.** The lower bound `s ≥ c√N`; the ternary construction `N^{log_3 2}≈N^{0.631}`; the greedy output.
**Falsification.** A saturated set of size `N^{1/2−ε}`; a proof of a larger lower bound.
**Status.** Open. **Label.** Conjecture (ours).

## N1 — No-limit model

**Statement.** There is an adjacent self-similar counting function with limit-point set the interval [1, 1.5486] and no constant; this is a model for the failure of an asymptotic formula.
**Evidence.** Salem–Spencer: `count(N)/N^α` has limit-point set the interval `[1, 2^{log₃2}] = [1, 1.5486]`; the values `1` (at `N=3^t`) and `1.2915` (at `N=2·3^t`) are two of its points; `α=log_3 2`.
**Falsification.** A proof that the AP extremal function is slowly varying despite the model.
**Status.** Verified model; not a theorem about `r_k`. **Label.** Computer-assisted.

## N2 — Countermodel (no-go)

**Statement.** The Atlas laws for a single sequence permit persistent doubling losses with an accurate square-root leading deficit. This rules out an inference to relative formulas with vanishing doubling loss.
**Evidence.** [P8.cluster_iff and P8.no_relative](lab/angle28/Dips.lean) at a = b = 1/100, γ = 1/2. Intermediate overlaps with a ramp yield intermediate losses.
**Open transfer.** [A one-sided condition on three scales](lab/angle28/RampCriterion.lean) characterizes full doubling under uniform block growth. Proving it for actual extremizers would bypass this example.
**Status.** Abstract sequence only. **Label.** proof-checked.

---

## The four targets (discipline)

| Target | Statement | What it fixes |
|---|---|---|
| T-exponent | `log G_k/log log N → θ_k` | the power of log N |
| T-constant | `G_k/(log N)^{θ_k} → c_k` | the leading constant |
| T-multiplicative | `G_k = c_k(log N)^{θ_k} + O(1)` | bounded multiplicative error against the displayed model |
| T-relative | `r_k = (1+o(1))F_k` | #142 |

A proof of T-exponent with θ=1/6 is not a proof of #142. A proof of T-relative with `F=N exp(−c(log N)^{1/2})` is.

## What would change our mind

| Observation | Effect |
|---|---|
| 555tery’s construction gives `2√ln(250/73)` | improved upper limit on the possible leading deficit coefficient |
| Elsholtz–Roth (reported, 2026-12-01) give `C√ln 2 < 2.17035` | improves that limit again; replay or refereeing would upgrade the label |
| β_3(D) decay exponent < 1/2 | T1 exponent refuted at `k=3`. Raghavan excludes T2. |
| persistent dip in β(2D)/β(D) | D2 false; T4 gains |
| all-N entropy ratio | E1 bridge; new route |
| no-limit theorem | T5; problem ill-posed |
| formal proof of 1/2 | T1 true; method's 1/6 is not truth |
| verified Kıral claim | 1/6 sharpened; window tightens |
| further construction coefficient below `2√ln(250/73)` | improves the coefficient again (met by Elsholtz–Roth, reported; the open signpost is now below 2.17035) |
| accepted `3≤k` fix | formal statement meaningful |
| human-readable OpenAI proof | k≥4 upper bound trusted |
