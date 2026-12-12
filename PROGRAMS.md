# Programs — Erdős #142

Fifteen programs. Each has a question, a first experiment, a success criterion, a failure mode, a cost (S/M/L), and a value-of-information (VOI: H/M/L). The ordering is by VOI, not by ease.

---

## P1 — The D-flow decay (VOI H, cost M)

**Question.** Does `log(1/β_k(D))` grow like `(log D)^{1/⌈log₂ k⌉}`?
**Finite experiment (updated v0.20.0).** Exact values now reach cutoff **84** for triples ($\beta_3(52\text{--}64)=14/65$, $\beta_3(65\text{--}68)=14/69$, $\beta_3(69\text{--}84)=1/5$; `Cutoff52Plateau.lean`, `Cutoff65Plateau.lean`, `Cutoff69Plateau.lean`), **34** for 4-APs ($\beta_4(27\text{--}34)=2/5$), **24** for 5-APs ($5/9\le\beta_5(25\text{--}26)\le 3/5$), and **10** for 6-APs ($13/20\le\beta_6(11)\le 15/23$; **117 additional exact entries** beyond Raff–Zeilberger 2009). The recorded fits compare candidate powers on an initial segment; repeated values on a plateau contribute no independent evidence for an asymptotic exponent. [Exact ladder and fits](lab/BETA_DECAY.md) · [Frontier addendum](papers/suite/FRONTIER-ADDENDUM.md)
**Success criterion.** An eventual estimate with quantified error would distinguish candidate exponents. Finite residuals measure agreement only on the fitted cutoffs.
**Failure.** The table grows too fast (state explosion) or the fit is unstable; record the obstruction.
**Dependencies.** `erdos142-codex-computation/finite_range.py`; a faster max-plus/cycle-mean implementation; memory.
**Connection to #142.** The scale comparison relates the cutoff density to interval density on typical scales. A leading estimate for the logarithmic defect can still leave a multiplicative error in the extremal size. [Comparison and exceptional scales](SCALE_COMPARISON.md)

## P2 — Slow variation (VOI H, cost L)

**Experiment completed for triples.** The cutoff-doubling table has 42 exact ratios and three certified intervals. At 26 the ratio falls to 189/260. At 43 it drops by between 1/30 and 2/35. The dilation criterion and uniform bound on the number of large drops leave the possibility of isolated drops at unbounded cutoffs open. [Rational data](lab/BETA_DECAY.md) · [Proofs](seats/astra-cutoff-doubling.md)

**Question.** Is `β_k(⌊cD⌋)/β_k(D) → 1`?
**Test.** Compare the ratios at exact cutoffs and bound the remaining ratios with certified endpoints. An isolated dip can refute monotonicity of this ratio sequence. To refute convergence to 1 requires dips bounded away from 1 along an unbounded subsequence.
**Success criterion.** Prove convergence or exhibit such a subsequence.
**Failure.** The table is too short; the question stays open.
**Dependencies.** P1.
**What D2 would prove.** Fix $k\ge3$ and let $D_n=\lfloor(n-1)/(k-1)\rfloor$. Slow variation would give $r_k(n)/n\sim\beta_k(D_n)$ along all lengths. Using this transfer for #142 still requires an explicit asymptotic equivalent for the cutoff density. [Pointwise transfer](SCALE_COMPARISON.md)

## P3 — Exceptional cutoffs (VOI H, cost M)

**Question.** Can the log-density-zero exceptional set be controlled pointwise?
**First experiment.** Enumerate the bad D at small scale (`δ(L_D)/β(D) > 1+ε`); model their distribution; test whether they are isolated or form intervals.
**Success.** A structural description; a proof strategy.
**Failure.** The bad set is fractal; the pointwise control needs a new idea.
**Dependencies.** P1, P2.
**Why.** The scale comparison permits exceptions; #142 needs every scale.

## P4 — The entropy bridge (VOI H, cost M)

**Question.** Is `log_2 I_k(N) = (1+o(1)) r_k(N)` for all N?
**First experiment.** Compute `I_3(N)` for N≤30 by exact enumeration; fit `log I/r`; test the all-N ratio; compare to the log-density-one claim.
**Success.** A stable ratio with a proved error; or a separating N.
**Failure.** The ratio oscillates; the all-N statement is false.
**Dependencies.** Exact enumeration (2^30 too large; use DP/BDD); the counting literature.
**Why.** The counting function is an alternative order parameter; a sharp bridge would give a new route.

## P5 — The local-maxima game (VOI M, cost M)

**Question.** How large is the commitment cost `r_k(2m) − max_A T(A)`?
**First experiment.** Extend the exhaustive half-extension table beyond the 50 cases; classify the obstructions; test the ternary Cantor pattern.
**Success.** A structural theorem; a lower bound on the cost.
**Failure.** The cost is irregular; the classification is ad hoc.
**Dependencies.** `half_extension.py`, `verify_halves.py`.
**Why.** Non-optimal substructure is a structural obstruction to recursive search and proof strategies.

## P6 — The saturation dual (VOI M, cost L)

**Proof-checked for every interval length.** Let an inclusion-maximal set avoiding progressions of length $k\ge4$ have $s$ sites in an interval of length $N$. Then $N\le s^2$, and odd $s$ satisfies $N\le s(s-1)+1$. In particular, for $N\ge22$ the set has at least six sites. The order of growth of the minimum four-term size remains open here. [Proof, parity argument and independent enumeration](lab/saturation_endpoints/README.md)

**Exact sizes for triples.** Two exhaustive programs agree on every size and multiplicity of an inclusion-maximal set for each interval of length 1 through 40. Within this range, every size between the minimum and the maximum occurs. [Full table and reproduction](lab/tsotchke_fit/saturation.md)

**Question.** What is the smallest saturated `k`-AP-free subset of `[N]`?
**First experiment.** Compute the exact minimum for N≤100 by ILP/SAT; compare to `√N` and `N^{log_3 2}`.
**Success.** A clean exponent; a construction.
**Failure.** The minimum is irregular; the SAT instances are hard.
**Dependencies.** `lab/` ILP/SAT; the greedy/ternary constructions.
**Why.** The dual gives a new lower/upper bound and a diagnostic for greedy algorithms.

## P7 — LP/SDP hierarchy (VOI M, cost M)

**Question.** What is the integrality gap of the level-1/2/3 Lasserre relaxation?
**Status (v0.20.0).** **P5 Tier-B `Q6` is CLOSED with zero gap: $\lim_{N\to\infty} U_{\mathrm{full}}(N)/N = 6/13$** across two independent zero-Mathlib Lean 4.35.0 proofs (`SA2ExactLimit.lean` and 5-kernel `SA2ExactSixThirteenths.lean`), joined by exact all-$k$ $\lim\mathrm{SA}_1(H_k)/N = \frac{(k-1)^2}{k^2-k+1}$ (`SAHierarchyExact.lean`), the universal **Rook-Placement SA law** (`RookFolnerSA.lean`: $\lim\mathrm{SA}_2(H_4)/N=21/34$, $\lim\mathrm{SA}_2(H_5)/N=52/73$, $8/21\le\liminf\mathrm{SA}_3(H_3)/N\le\limsup\le 8/19 < 6/13$), all-round linear Sherali–Adams barriers, and dual unconditional Lean Theorem 5.13 (`SA2CertsKernel.lean`, `SA2FullCerts.lean`). On the SDP side, **Order-2 Lasserre linear blindness (`Q7` SDP half) is now CLOSED unconditionally in zero-Mathlib Lean 4.35.0: $L_2(H_3(N)) \ge L_2^+(H_3(N)) \ge N/16$ for every $N \in \mathbb{N}$** (`Lasserre2LinearBarrier.lean`, `VerifyLinearL2Axioms.lean`, `leanchecker` exit 0; sharpened to $L_2^+(H_3(N)) \ge N/10$ in `lab/q7_linear_l2/verify_q7_linear.py`), superseding the earlier $N^{2/3}/2$ Bernoulli barrier (`lab/neon_spectral_sos/`). Complementarily, `Lasserre3CyclicSOS.lean` proves the **first pure-kernel strict $L_3^+(\mathbb{Z}_{13}) < L_2^+(\mathbb{Z}_{13})$ separation** (Safe Rust extends to $p=23,29$), while `lab/neon_spectral_sos/` proves exact cyclic $L_2(\mathbb{Z}_p)=\operatorname{cap}_3(\mathbb{Z}_p)$ ($5\le p\le 37$), first prime gap at $p=41$ ($L_2(\mathbb{Z}_{41})\ge 10.293788 > 9$), and interval $L_2(H_3(N))<0.400$ at $N=28,29$. Higher-order fixed-level **Lasserre/SDP** scaling ($L_3(H_3(N))$ and beyond) remains open.
**First experiment.** Extend memory-bounded level-2/3 SDP beyond $N=17$ and construct feasible PSD moment matrices for fixed level $t\ge 2$; compare to `r_3(N)`.
**Success.** A new upper bound or a vanishing gap.
**Failure.** The hierarchy is too large; the gap stays large.
**Dependencies.** An SDP solver (cvxpy/MOSEK/SCS); small N.
**Why.** The naive LP is linear; the hierarchy is the natural convex relaxation.

## P8 — The countermodel (VOI M, cost L)

**Question.** Which proposed formulas can the `Φ/U` countermodel exclude?
**11 December 2026 · proof-checked.** [Angle 28](lab/angle28/README.md) proves the square-root instance and identifies the exact one-sided test under uniform growth. The remaining step is to prove or refute the local bound for actual extremizers.
**First experiment.** Formalize the construction; test monotonicity, subadditivity, almost multiplicativity, the leading deficit; identify the minimal extra property that rules it out.
**Success.** A no-go theorem for a class of proofs.
**Failure.** The countermodel is too artificial; the extra property is not known for `r_k`.
**Dependencies.** `RESEARCH_ROUTES.md`.
**Why.** It explains why the elementary properties are insufficient and what the missing ingredient is.

## P9 — Three-term upper bounds and higher lengths

**Status on 11 December 2026.** [Roadmap 24](lab/p9/README.md) records a finite counterexample to the unbalanced convolution in Raghavan v3, Theorem 4.9, and a paper-only repair using differences. The [draft](lab/p9/P9.pdf) tracks a candidate coefficient of $2^{-22}$ for $n\ge16$. S28 is retracted.

**Next checks.** Review the sampling, spectrum and variable-gain iteration independently. Formalize the passage from the numerical budgets to an actual progression count. For higher lengths, [test the width costs](lab/p9/HigherLengths.md) before drawing conclusions about exponents. Rankin rules out a blanket sixth-root saving for lengths at least 65.

## P10 — Formal fix (VOI H, cost L)

**Question.** Can the Formal Conjectures statement be made meaningful?
**First experiment.** Patch `3 ≤ k`, the nonzero condition, and a formula-class placeholder; submit; measure acceptance.
**Success.** An accepted fix; a meaningful formal statement.
**Failure.** The maintainers reject the formula-class convention; the template stays.
**Dependencies.** `Opus142Vacuity.lean`; the upstream repo.
**Why.** The current statement is a template; the fix is cheap and high-value.

## P11 — O-C1 staircase (VOI H, cost M)

**Question.** Do the construction constants follow the `1/⌈log₂ k⌉` staircase?
**Experiment.** [Executed for k=3..16](lab/p11_staircase/README.md) on explicit digit lower bounds with a separate finite control. Compare both per-k and common-per-step fits on held-out data. The construction inherits its staircase from the recursion.

**Status.** The five-term constant improves on O’Bryant’s benchmark. The four-term method meets a restricted obstruction. The true exponent remains open. A finite fit cannot falsify O-C1.

**Dependencies.** EHPS/Rankin/O'Bryant; large-N arithmetic.
**Why.** It is the k-flow counterpart of D1; together they give the three-flow picture.

## P12 — Constant search (VOI M, cost M)

**Question.** Can the EHPS constant 2.667 be lowered? *Update 2026-12-01:* yes. 555tery lowered it to 2√log₂(250/73) ≈ 2.665 (kernel-checked; natural 2.219010), and Elsholtz–Roth (arXiv:2611.40206v1, reported) to C < 2.60685 (natural < 2.17035) with a tower of reducible sets. The open question is now whether 2.60685 can be lowered, and whether any constant is optimal.
**First experiment.** Optimize the torus/digit construction over the building-block area; test the 7/24 inequality; search small perturbations.
**Success.** A constant < 2.667.
**Failure.** 2.667 is a local optimum; the search space is too large.
**Dependencies.** EHPS Propositions 2.1–2.2; a numerical optimizer.
**Why.** The constant is the k=3 amplitude; a lower constant is a concrete improvement.

## P13 — Belief market (VOI M, cost L)

**Question.** What are the calibrated priors over T1–T5 and the exponent?
**First experiment.** Replicate the 2009 poll with the four seats and 10 experts; score with Brier/log; plot calibration.
**Success.** A calibrated posterior; a track record.
**Failure.** The sample is too small; the beliefs are unstable.
**Dependencies.** `seats/`; a scoring sheet.
**Why.** The field's beliefs are folklore; a calibrated market makes them explicit and falsifiable.

## P14 — Dedupe (VOI H, cost M)

**Question.** Can the findings register (154 rows when this program was written; the live count is printed by `scripts/gen_tables.py`) be merged into a stable claim graph without losing conflicts?
**First experiment.** Implement the ten-pass dedupe on `FINDINGS.tsv`; classify cycles; produce the fixed point; test idempotence.
**Success.** A stable graph; a self-audit; no lost conflicts.
**Failure.** The graph has vicious cycles; the schema is insufficient.
**Dependencies.** `lab/dedupe.py` (to write); the claim schema.
**Why.** The multi-model collaboration needs a merge protocol; the finite-range lattice is the test case.

## P15 — Source spine (VOI H, cost L)

**Question.** Is the literature complete and dated?
**First experiment.** Harvest 100 sources; tier them; fetch dates; link status; quote the key claims.
**Success.** A living survey; a link checker.
**Failure.** Paywalls; dead links; the 2026 velocity outruns the survey.
**Dependencies.** Web access; `SOURCES.md`.
**Why.** Every other program depends on the sources; a stale source is a silent error.

---

## Portfolio

| Tier | Programs |
|---|---|
| Now (H VOI, low/medium cost) | P2, P10, P14, P15 |
| Next (H VOI, medium cost) | P1, P3, P4, P9, P11 |
| Later (M VOI) | P5, P6, P7, P8, P12, P13 |

The "meta-arm" studies the portfolio itself; the allocation is the fixed point of `results → allocation → results`.
