# Erdős #142 — The Joint Fixed Point
### Progression-free sets in intervals: asymptotic bounds, exact finite results and machine-checked proofs

**Author:** Alexander Stephen Donahue (0thernes) · Independent Researcher, Spokane, Washington · ORCID 0009-0006-8168-9648

**Version:** 0.29.0 · **Date:** 2026-12-26

**Research input revision:** `01115d29a8b13603bfa80ed0b2f6365016a4c672`

**Distribution:** Original atlas material is available under Apache-2.0. Sequence data from The Online Encyclopedia of Integer Sequences and adaptations retain CC BY-SA 4.0. [OEIS](https://oeis.org/) · [Source and third-party terms](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/NOTICE)

**Status:** Unrefereed working paper. Erdős #142 remains open.

**Contributions:** The owner directed the project. OpenCode Go, Astra, Fable/Opus, Neon, MiniMax and Grok contributed drafts, computations or reviews. Appendices S and U identify the evidence for individual contributions. Formal proofs, executable certificates and literature reports have separate evidence labels.

**CDXBLOCK** (`proof-checked`). The compressed-history block induction now handles arbitrary cutoffs. At cutoff 23 the initial and repeating checkpoint obligations imply the density 11/27 for every cutoff from 23 through 26. For each positive cutoff D the last pending-endpoint bit can affect legal extensions. The native readers discharge the two numerical checkpoint obligations. [Formal implications](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lean/Cutoff23Plateau.lean) · [Compression theorem](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/cutoff22-future/Compression.lean) · [Numerical certificates](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/cutoff23-26/README.md)

**CDXMODEL** (`computer-assisted`). At target zero the SAT encoder omitted its stated reflection constraint. The repaired encoder passes exhaustive small-model checks. Complete assignments for 43 sites pass all clauses of the production formulas at N=211 and N=212. Existence of a 44-site solution at length 212 remains open. [Full-assignment replay](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/grok-dossier/lab/r3_212/model-replay.json) · [Independent assignment checks](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/grok-dossier/lab/r3_212/check_model.py)

## Abstract

For fixed $k\ge 3$, let $r_k(N)$ be the largest size of a subset of $\{1,\ldots,N\}$ containing no nonconstant $k$-term arithmetic progression. Erdős asked for an explicit asymptotic formula for $r_k(N)$. This question remains open. The [Atlas formulation in Lean](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lean/Erdos142Patched.lean) restricts the candidate formulas to a fixed grammar and admits the general theorem. The three-term specialization depends on that admission.

Let $f_{k,D}(n)$ denote the corresponding maximum when we exclude only progressions of positive common difference at most $D$. The [tables of limiting densities](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/papers/suite/FRONTIER-ADDENDUM.md) $\beta_k(D)=\lim_{n\to\infty} f_{k,D}(n)/n$ reach $D=84,34,24,11$ for $k=3,4,5,6$, respectively. They supply **118 additional exact entries** beyond [Raff and Zeilberger’s printed table](https://arxiv.org/pdf/0907.2831#page=2). For example, $\beta_3(D)=1/5$ for [cutoffs 69 through 84](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lean/Cutoff69Plateau.lean). For six terms at cutoff 11, a [period-89 construction and a finite search](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/dflow17/README.md) give $\beta_6(11)=58/89$. Lean verifies the construction and reduces the upper bound $89f_{6,11}(n)\le58n+464$ to a finite computation.

For the three-term problem, let $U(N)$ be the optimum of the second-round linear Sherali–Adams relaxation with moments through degree three. Two Lean proofs establish $\lim_{N\to\infty} U(N)/N=6/13$ by averaging over [products of powers of two and three](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lean/SA2ExactLimit.lean) and [products of powers of two and nine](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lean/SA2ExactSixThirteenths.lean). This limit measures the strength of the relaxation.

Two other results depend on external computations. In the five-term Maker–Breaker game, the least board length at which Maker wins is [28 when Maker starts](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/neon_frontier_chain/README.md) and [32 when Breaker starts](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/v023_frontier_chain/receipts/mbf5_eq_32_strict_audit_receipt.txt). [Lean verifies a winning strategy for Maker](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lean/MakerBreaker5APFinal.lean) from length 28 when Maker starts. The lower bound uses a search at length 27. For the second threshold, [the formal argument](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/mb5_boundary/BreakerFirst.lean) assumes the outcomes of the searches at lengths 31 and 32.

In the Heisenberg group over the field of five elements, the maximum size of a set avoiding four-term right progressions with distinct terms is 42. [Lean verifies the witness](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lean/HeisenbergH5.lean) and proves the upper bound subject to [two search results](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/heisenberg_h5/README.md). Historical priority for the individual results remains unverified.

## Contents

- [Part I — The atlas](#atlas-part-i)
- [Appendix A — Hypotheses (T1–T5, O-C1, D1/D2, E1, S1, N1/N2)](#atlas-appendix-a)
- [Appendix B — Programs and value of information](#atlas-appendix-b)
- [Appendix C — Cross-model register and the state-space identity](#atlas-appendix-c)
- [Appendix D — Formalisation audit and the P10 Lean artifact](#atlas-appendix-d)
- [Appendix E — Myths and corrections](#atlas-appendix-e)
- [Appendix F — Corecursive deduplication](#atlas-appendix-f)
- [Appendix G — The self-model](#atlas-appendix-g)
- [Appendix H — Source spine](#atlas-appendix-h)
- [Appendix I — The Google AI search mine (fidelity, leads, cautions)](#atlas-appendix-i)
- [Appendix J — The Tsotchke stack: 27 repos and the #142 fit matrix](#atlas-appendix-j)
- [Appendix K — Exact values of β₃(D) through cutoff 84 and doubling ratios](#atlas-appendix-k)
- [Appendix L — Ratios of progression-free maxima at different lengths](#atlas-appendix-l)
- [Appendix M — Round-2 SA and the five-tier hierarchy](#atlas-appendix-m)
- [Appendix N — The opposite-regime boundary table](#atlas-appendix-n)
- [Appendix O — Complement triples at maximum sets](#atlas-appendix-o)
- [Appendix P — The new certificate, donor experiments and open questions](#atlas-appendix-p)
- [Appendix Q — Certified densities, coefficient tails and errata](#atlas-appendix-q)
- [Appendix R — Tsotchke repositories, execution and mathematical controls](#atlas-appendix-r)
- [Appendix S — Contributor evidence and reproducibility](#atlas-appendix-s)
- [Appendix T — Proof of the thirteen-cutoff plateau](#atlas-appendix-t)
- [Appendix U — Frontier results, primary benchmarks and contributor evidence](#atlas-appendix-u)
- [Appendix V — December 14–15, 2026 dated candidates and frontier closures](#atlas-appendix-v)

---

## Part I — The atlas

<a name="atlas-part-i"></a>

**26 December 2026 · Cyclic Lasserre gaps.** At orders 23 and 29, [closed Lean proofs](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/angle16_kernel/README.md) establish strict separation between positive levels three and two. The [paper](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/angle16_kernel/CyclicGaps.pdf) gives integer witnesses and corrects the rounding in earlier summaries. The largest progression-free sets have sizes 6 and 8. Level two exceeds those sizes, although its floor is exact. [A separate limitation](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/angle16_kernel/LocalLimit.lean) shows that consistent local laws on at most $M$ sites can allow expected size $n/M$. A square involving all sites rejects the example when $n>M$.

**26 December 2026 · Proof-checked upper bound in affine three-space.** A line-free set over a field of order 19 has at most **6,125** points in three dimensions. [Lean proof](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/ag3q_farkas_records/Order19.lean) · [Paper](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/ag3q_farkas_records/AG3QFarkasRecords.pdf) · [Reproduce the computation](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/ag3q_farkas_records/README.md). The proof verifies a previously computational bound. It leaves equality and the interval problem open.

**Three verification studies · 20 December 2026.** The [mixed threshold proof](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/prime_thresholds/allprime/README.md) covers every prime from five using native evaluation in four cases. The [cap-set calculation](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/capset_packing/README.md) checks a matrix root to 15 decimal places and identifies two packing hypotheses. The [three-term review](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/upper_comparison/README.md) compares four drafts and gives a failing test for the proposed 0.27 parameters. These results leave the integer asymptotic open.

**Five research questions · 17 December 2026.** [Proofs, papers and replay](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/five_fronts/README.md) · The single-count digit test admits density $38/63$ with three intervals. For two intervals the optimal uniform allowance is $+1$. The [formal five-term lower bound](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/five_fronts/concentration/SharpReal.lean) now has the factor $(\log_2 N)^{-1/3}$ with the previous exponential coefficient. The [three-term transfer draft](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/five_fronts/transfer/README.md) and [conditional upper-bound calculation](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/five_fronts/matching/README.md) leave the asymptotic gap open.

**All-$k$ uniform interval doubling & Cantor packing (`v0.27.0`) · proof-checked.** Six Palomar-isolated zero-Mathlib Lean 4.35.0 theorems (`lab/uniform_doubling_k/PalomarSolution.lean`, `leanchecker`-verified, strictly `[propext, Classical.choice, Quot.sound]`) establish exact integer binary-tree Cantor packing matching the universal doubling ceiling $2 - 1/\lceil k/2\rceil$ to the exact leading constant $2/k$ as $k \to \infty$, plus seven sharp all-$N$ dual-certified rational doubling bounds strictly surpassing $3/2$ for $k \ge 6, 7, 8, 9, 10, 12, 16$. [Paper](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/uniform_doubling_k/paper/Donahue_2026_all_k_uniform_doubling.pdf) · [README](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/uniform_doubling_k/README.md).

**All-$\beta$ planar notched-domain midpoint-potential obstruction (`v0.27.0`) · proof-checked.** Four Palomar-isolated Lean 4.37.0-rc1 + Mathlib theorems directly over $\mathbb{R} \times \mathbb{R}$ and 2D Lebesgue outer measure (`lab/planar_notch_obstruction/PalomarSolution.lean`, `leanchecker`-verified, strictly `[propext, Classical.choice, Quot.sound]`) prove full-domain impossibility, uniform-gap exponential blow-up, explicit finite dyadic grid witnesses, and the arbitrary-deletion exponential lower bound $K \ge \exp(\Omega_\beta(\delta^{-1/2}))$ across the entire continuous real interval $\beta \in (1/12, 1/8]$ (including both $\beta = 1/10$ and $\beta = 1/8$) with zero measurability assumption on $S$ or $f$. [Paper](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/planar_notch_obstruction/paper/Donahue_2026_planar_notch_obstruction.pdf) · [README](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/planar_notch_obstruction/README.md).

**Forensic TCB closure & vault triage (`v0.27.0`).** Eliminated `bv_decide` from `lab/torus7/Grid.lean` via a pure-kernel GMP proof; closed all five AG(3,5)/$H_5$ affine lemmas in `lab/h5_five/AffineRealization.lean`; pinned and replayed `lab/remark67`; restored four Zenodo DOIs (`10.5281/zenodo.25120419`, `25120443`, `25120511`, `25120734`, live HTTP 200 as of 2026-12-15 after earlier draft scrubbing); and rescued verified vault works `lab/endpoint_saturation_k45/`, `lab/joint_frontier_v3/`, and `lab/erdos142_sa_suite/` ([triage ledger](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/docs/UNMERGED_VAULT_TRIAGE.md)). Erdős #142 remains open; all preprints are unrefereed.

**Sharp density variation · proof-checked.** As $k\to\infty$, the worst relative loss at doubling over all interval lengths is asymptotic to $1/k$. [The revised paper](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/scale_limits/GrowthII.pdf) and [Lean proof](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/scale_limits/Sharp.lean) cover the prime number theorem input, real suprema and limits. The fixed-$k$ formula in Erdős #142 remains open. [Replay and dependencies](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/scale_limits/README.md) · [Audit of items 8–28](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/scale_growth/ROADMAP_08_28.md).
### Atlas v2: three renormalization flows, the defect exponent, and the 2026 correction

**Independent two-state checks.** The [symmetric-error replay](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/two_state_audit/README.md) and the [one-sided comparison](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/one_sided/README.md) together give [0.58050964981133, 0.580509669844] for the fixed operator under the written interpolation estimates. See the tighter [blockwise comparison](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/two_sided_tower/README.md), the [volume bounds](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/tower_envelope/README.md) and the [proof assumptions](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/two_state_audit/Enclosure.pdf).

**Sharp doubling for $k\ge4$ · proof-checked.** For every positive $n$, $2r_k(2n)\ge3r_k(n)$, with equality at $k=4,n=2$. This reduces [the proposed $5/4$ bound](https://github.com/0thernes/erdos-142-atlas/issues/7) to triples. For all $k\ge3$ a five-block construction gives a uniform positive gain at every fixed dilation above $55/34$. [Paper](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/five_blocks/Five.pdf) · [Lean proof](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/five_blocks/Lower.lean) · [Examples and replay](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/five_blocks/README.md).

**Prime-length progressions · computer-assisted · unrefereed.** The [paper](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/prime_thresholds/Grid.pdf) gives an argument for Maran, Reddy, Sharma and Tripathi’s Conjecture 4.2, $w_2(p;p+2)=p(p-1)+3$ for primes $p>3$. It combines a rigidity proof for $p\ge29$ with exhaustive checks through 23. [Lean components and independent SAT replay](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/prime_thresholds/README.md) · [Exact thresholds near primes](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/prime_thresholds/Thresholds.pdf) · [Local curvature and counterexamples](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/local_curvature/README.md). The fixed-length asymptotic question in Erdős #142 remains open.

**[Adjacent gaps and infinite prefixes](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/persistent_gap/README.md) · study 1.0.0 · proof-checked.** If the gap between the three-term and four-term maxima stays bounded along a subsequence, one infinite three-free set achieves a lower limit of at least half the running maximum. The [paper](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/persistent_gap/PersistentGap.pdf) and [Lean proof](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/persistent_gap/PersistentGap.lean) connect SP-35 and SP-46, prove the shortest universal buffer and give an all-length lower estimate for every $k>4096$. The [combined verification](https://github.com/0thernes/erdos-142-frontier-dossier/issues/1) discharges both analytic inputs for the existential result. The triple-versus-four gap and Erdős #142 remain open.

**One-sided interpolation · 12 December 2026 · computer-assisted.** [Exact integration at 4,227,201 nodes](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/one_sided/README.md) raises the certified rate for the fixed 555tery witness in Deldor14’s construction to 0.58050964981133. The [paper](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/one_sided/margin.pdf) bounds the interpolation allowance by 2. Under the geometric transfer the base-two coefficient is below 2.505367111909. [Lean](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/one_sided/Margin.lean) checks the scalar arithmetic. External review is pending and Erdős #142 remains open.

**Affine Behrend towers · 12 December 2026 · proof-checked.** A [uniform volume ceiling](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/affine_ceiling/README.md) of 1151/2000 holds across arbitrary depths and real affine cuts in the stated recurrence. The terminal score has a strict deficit even at equality. [Paper](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/affine_ceiling/paper.pdf) · [Lean statements](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/affine_ceiling/Ceiling.lean) · [Exact checks](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/affine_ceiling/checks.txt). Two-state displacement towers are outside this family. Erdős #142 remains open.

**Interval splits · 12 December 2026 · proof-checked.** For every $k\ge3$, the sum of the worst relative split losses over any block of dyadic scales lies between the logarithmic density drop $\Delta$ and $8+14\Delta$. [Lean also proves](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/dyadic_splits/Interval.lean) that the Angle 28 three-scale test at powers of two suffices for full doubling. The test itself and Erdős #142 remain open. [Preprint](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/dyadic_splits/paper.pdf) · [Proofs and replay](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/dyadic_splits/README.md) · [Audit of items 8–28](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/dyadic_splits/STATUS.md)

**17 December 2026 · Fixed-cardinality moments · proof-checked.** For fixed $k\ge3$, let $M_N(h)$ minimize $\sum_{x\in A}(2x+1)$ over progression-free $h$-sets in $[0,N)$. The [finite inequality and half-size criterion](https://github.com/0thernes/erdos-142-frontier-dossier/tree/ca65afda7535c1c9440fca720c8a6d1cc4879b2c/lab/half_triangle) give $r_k(n)M_N(h)\le nh^2$ for $n\le N$ and $1\le h\le r_k(n)$. At $h=\lceil r_k(2n)/2\rceil$, doubling is equivalent to $M_{2n}(h)\sim nh$. The [uniform extension](https://github.com/0thernes/erdos-142-frontier-dossier/tree/48bfac2acbdcc58f659a32b6af011b0de89f9b15/lab/interior_moments) proves the same doubling test in the form $r_k(n)M_n(h_n)\sim nh_n^2$ for every sequence with $1/C\le h_n/r_k(n)\le1-1/C$ eventually, for a fixed positive integer $C$. The fraction may oscillate. Under doubling, convergence is uniform up to full rank. Doubling remains open.

**12 December 2026 · Triangular weights · proof-checked.** A [finite inverse and six Lean modules](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/triangle_criterion/README.md) show that $r_k(2n)\sim2r_k(n)$ exactly when the optimum with weights $2n-1-2x$ is asymptotic to $n r_k(n)$. At $k=3,n=9$ every weighted optimizer has four points and every largest set has five. The [paper](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/triangle_criterion/paper.pdf) also gives an unconditional sum bound and a joint counting test. D2, E1 and Erdős #142 remain open.

**Repeated squaring · 12 December 2026 · proof-checked.** Sampling the normalized three-term logarithmic deficit at $N=2^{b2^j}$ retains at least 0.7507322285142 of its global limsup for each positive integer $b$. The exact factor is sharp for nonnegative nondecreasing subadditive sequences. The sign of the limsup and the asymptotic formula remain open. [Paper](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/dyadic_sampling/Sampling.pdf) · [Standalone Lean proof](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/dyadic_sampling/Sampling.lean) · [Replay](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/dyadic_sampling/README.md) · [Roadmap update](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/dyadic_sampling/roadmap-update.md)

**Arithmetic partitions · 12 December 2026.** A [Lean-checked theorem](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/partition_law/README.md) bounds how often extremal sets can concentrate on short arithmetic progressions. Each scale can use a different set and partition. The [paper](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/partition_law/paper.pdf) derives the average bound and explains why individual exceptional lengths remain possible. Erdős #142 remains open.
**Distribution for sublinear partitions · 12 December 2026 · derived.** For every $2\le H=o(k)$, the worst total variation and Pearson divergence of an extremizer across at most $H$ arithmetic progressions are each asymptotic to $1/k$. The [one-prime proof](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/prime_windows/README.md) extends the [earlier total variation range](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/uniform_variation/README.md) and controls very short cells. [Paper](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/prime_windows/PrimeWindows.pdf) · [Lean 4](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/prime_windows/PrimeWindows.lean) · [Exact checks](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/prime_windows/check.json)

**Proof-checked · gap.** For any prime $3\le p\le k$, the two distances are at most $1/(p-1)+H/(p-1)^2$ and $1/(p-1)+6H/(p-1)^2$, respectively. At interval length $k$, isolating the omitted point gives $1/k$ and $1/(k-1)$. The limits use the prime number theorem on paper. The fixed-length asymptotic problem remains open.

**Distribution across progressions · 12 December 2026.** Among all interval lengths, all extremizers and partitions into at most $H$ arithmetic progressions, the worst total variation between the two cell distributions is asymptotic to $1/k$ for $2\le H=o(k/\log k)$. The [finite bounds](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/uniform_variation/UniformVariation.lean) are proof-checked. The [paper](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/uniform_variation/variation.pdf) derives the limit as $k$ grows using the prime number theorem. [Tests and proof scope](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/uniform_variation/README.md).


**Owner:** Alex Donahue (0thernes) · **Agent:** OpenCode Go — GLM 5.3 Abliterated Max
**Interval growth · 12 December 2026 · proof-checked.** For every $k\ge3$, $137r_k(2N)\ge160r_k(N)$. A [second bound](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/interval_growth/paper.pdf) gives uniform positive relative growth at an explicit dilation just below the golden ratio. [Standalone Lean proof](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/interval_growth/IntervalGrowth.lean) · [Reproduction](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/interval_growth/README.md) · [Evidence and remaining work for angles 8–28](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/interval_growth/ROADMAP-08-28.md). The asymptotic formula remains open.

**Date:** 2026-11-29 · **Status:** working dossier, post-correction · **Prior work:** `ERDOS_142.md`, `FRONTIER.md`, `SCALE_COMPARISON.md`, `RESEARCH_ROUTES.md`, `erdos142-codex-computation/`, `opus-dossier/`, `REPORT FROM ABLITERATED GLM 5.3.txt`

> The prior dossier said the three-term frontier was 1/9. It is not. Raghavan's Mar 2026 (v1; v3 May 2026) theorem gives a lower bound on the deficit proportional to `(log N / log log N)^{1/6}`, so the exponent window is `[1/6, 1/2]`, not `[1/9, 1/2]`. The phrase "the shape is pinned down" is also too strong: the bounds allow the exponent limit not to exist. This atlas corrects both, and adds the third scale — the difference cutoff `D` — that the prior dossier did not have.

---

The modulus-five Heisenberg example leads to a problem about affine lines. A 2010 projective-cap theorem gave the interval 42–44; this atlas closes the exact value self-contained at **$\alpha_4(H_5)=m_3(\mathrm{AG}(3,5))=42$** (`lean/HeisenbergH5.lean` $+606>0$ and independent sharper `lean/H5AffineCap.lean` $+660>186$ 155-plane double counting + dual C++20/Rust/Go exhaustive pencil refutations). [Self-contained $H_5$ closure](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/heisenberg_h5/README.md) · [Independent $H_5$ verification](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/neon_frontier_chain/README.md) · [Prior projective analysis](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/astra_heisenberg/five.md)

**Angle 21 · Five-term progressions in the Heisenberg group · 11 December 2026.** The maximum is **70** in both H₅ and affine three-space over 𝔽₅. The [paper](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/h5_five/paper.pdf) rules out 54-point line blockers by a plane count and two exhaustive searches. [Code, Lean checks and results](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/h5_five/README.md) distinguish the computer-assisted upper bound from the kernel-checked witness and incidence arithmetic. This finite result leaves Erdős #142 open. The [December 17 encoding note](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/h5_five/Encoding.pdf) proves the five affine placements and residual clause semantics. The [input audit](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/h5_five/README.md#what-the-input-audit-establishes) matches all 13,795 recorded CNF hash prefixes. The LRAT streams are absent from the table.

## Progression saturation and dyadic losses

**12 December 2026 · Progression saturation and dyadic losses.** For every inclusion-maximal k-AP-free set of size m in an interval of length N, Lean proves **m ≥ N^(7/12) for k ≥ 20**, with further exponents 24/41 at k ≥ 44 and 41/70 at k ≥ 92. [The saturation paper](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/scale_windows/Slots.pdf) gives bounds starting at k = 12. The [finite inverse theorem](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/scale_windows/Product.lean) connects progression counts to losses of extremal density. Its [counting consequences](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/scale_windows/Windows.pdf) are paper arguments. The asymptotic formula for the maximum remains open. [Proofs and tests](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/scale_windows/README.md) · [21-item evidence audit](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/scale_windows/AUDIT.md)

The minimum size under inclusion-maximality and the maximum size answer different questions. At lengths k ≥ 12, 24 and 48 the minimum satisfies N + (q − 1)m ≤ q m^(1/p) with (q,p) equal to (4,7/12), (8,24/41) and (16,41/70), respectively. The [fixed-position proof](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/scale_windows/Thin.lean) excludes multiples of three during recursion. At k ≥ 14, 30 and 62, [two offsets](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/scale_windows/Two.lean) suffice at the corresponding exponent. At k ≥ 20, 44 and 92, [one offset](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/scale_windows/One.lean) removes the constant. These are the first three stages of infinite families.

For the maximum, [the inverse test](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/scale_windows/Inverse.lean) starts with a subset of an interval and an explicit upper bound on its number of progressions. The [scalar estimates](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/scale_windows/Curvature.lean) locate a large downward step of the dyadic log loss when a short block loses substantial density. The rate hypothesis for sharp counting is open. The [Lean reports](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/scale_windows/axioms.txt) cover this separate package.

## Density across scales · 12 December 2026

**Dyadic oscillation · 12 December 2026 · proof-checked.** The [paper](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/dyadic_regularity/paper.pdf) compares total shell oscillation with endpoint log loss and bounds all shorter lengths simultaneously off a sparse set of shells. [Lean proofs and checks](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/dyadic_regularity/README.md) · [21 roadmap targets](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/dyadic_regularity/ROADMAP.md). [Dossier v2.2.0 DOI](https://doi.org/10.5281/zenodo.25120448) · [Verified archive identifiers](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/docs/DYADIC_REGULARITY_CITATION.md). An asymptotic formula for Erdős #142 remains open.

## Behrend 4c update · 12 December 2026

**External two-state construction · reported.** [555tery’s updated package](https://github.com/0thernes/erdos-142-atlas/issues/6#issuecomment-7586066305) proposes a base-two coefficient below 2.5053671906. Our [independent check](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/behrend_issue6_exact/README.md) evaluates all 4,227,201 inequalities at the exact endpoints. The geometry and integer application remain under review. The one-variable product estimate below applies to a different family.

[Six-stage comparison and replay](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/behrend_4c/README.md) · [Manuscript](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/behrend_4c/paper.pdf) · [Transfer assumptions for Paper 15](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lean/BEHREND_TRANSFER_STATEMENT_FIDELITY.md)

**Signed Behrend kernels · proof-checked.** The [Lean companion](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/behrend_signed_radius/README.md) proves the sharp common weight 5/4 and the joint spectral radius 1/2 for the signed integral kernels. The [three-page note](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/behrend_signed_radius/radius.pdf) explains the operator norm and scope. Integer transfer remains open.

**Behrend depth limit · 12 December 2026.** The [common norm and finite search](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/behrend_depth_limit/README.md) bound the gain over the best depth-K rate by (125/84)(25/28)ᴷ in the specified continuous model. At K = 248 the loss is below 10⁻¹². The [proof and formal scope](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/behrend_depth_limit/joint.pdf) leave the optimized value and Erdős #142 open. [Roadmap evidence, items 8–28](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/behrend_depth_limit/LANES.md). [Zenodo 1.0.0](https://doi.org/10.5281/zenodo.25120437) · [All versions](https://doi.org/10.5281/zenodo.25120436) · [Software Heritage](https://archive.softwareheritage.org/swh:1:dir:5101d9a75e8ce2205771a68d7677f40cbfd284d8/).

[12 December 2026 · Reflection and doubling](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/docs/TOWER_COMPARISON.md). Rows CONE6A, CONE6B, DELD6, POK57 and POK61 distinguish the results of Strijker, Deldor14 and Pokulevskii (555tery). The [independent calculation](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/scripts/check_tw6.py) confirms the exact minimum across 4,227,201 nodal tests. The coefficient below 2.5053671906 uses a written geometric argument and a probabilistic transfer at fixed depth. These steps are outside the numerical replay.

Two integer checks give a growth rate of at least 0.5603029834 for the six-stage volume recurrence and at most 0.560302961 for Kawane’s specific v4 cuts (AS4CB1). The proposed application gives a base-two coefficient below 2.585685086003 (AS4CB2), pending review. The proof in Lean covers the continuous Green–Wolf transfer and selected arithmetic and geometric steps. An end-to-end coefficient theorem remains open. See S79 and S85–S86 for the related work by LaVerdi, Kawane and the outside replay team. The [five-stage certificate](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/behrend_depth5/README.md) from the parallel investigation gives λ = 0.5603029833. The [five-stage upper witness](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/behrend_depth5/COMPARISON.md) gives λ ≤ 0.560302983399, so the six-stage schedule beats these five-stage cuts by at least 10⁻¹² in growth rate. This compares fixed cuts only. The earlier conditional natural-log coefficient below 2.15549 belongs to Paper 15 (MS23B1). Erdős #142 remains open.

**Angle 14 · 20 December 2026.** The [six-ratio construction](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/sa3-angle14/paper.pdf) gave 952/2475 and refuted the proposed interval value 8/21. The [twelve-ratio study](https://github.com/0thernes/sa3-h3-world-record-lean4/tree/eeef7a6f1018506391b1ba456a9a6e2a16aaaaf5) raises the computer-assisted lower bound to **1616/4195** using a written reduction and an integer replay. The interval upper bound **7776/20165** uses the [finite certificate and limit argument](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/sa3-angle14/README.md). Their difference is **6736/16918435** (about 0.000398146). The exact relaxation limit and Erdős #142 remain open.

**[Roadmap 19 · Breaker-first five-term progressions](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/mb5_boundary/README.md).** The Atlas CP20F2 computation already gives the threshold **32**. On 31 cells, once Breaker opens at 16, the smallest set of possible second moves that preserves a win has size **three**. The set {13, 15, 17} works. The [strategy checker](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/mb5_boundary/check32.cpp) replays the 32-cell win and 31 counterstrategies ruling out all two-cell sets. The [defense search](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/mb5_boundary/check31.cpp) checks the three-cell rule. Lean checks the reductions conditional on the finite game outcomes. This computer-assisted result leaves the asymptotic problem open.

**Angle 16 · 11 December 2026.** The [interval proof and cyclic certificates](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/angle16/README.md) show that eight is the shortest interval with a strict gap between levels three and two. Lean proves the interval result. Exact executable checks establish positive-moment gaps at cyclic orders 23 and 29. The two closed cyclic kernel proofs remain open.

**Exact positivity order · proof-checked.** One signed functional respects every monomial bound and every identity of progression-free sets. It violates a localizing inequality and passes the square test exactly at orders below t + ⌈k/2⌉. The general construction now has a [Lean proof and replay](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/edge_moments/README.md) and a [three-page supplement](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/edge_moments/ExactOrder.pdf). The optimal cardinality comparison remains open.

**Sharp localizing degrees · 12 December 2026.** For a forbidden progression of length k, a test of degree t can require row degree t + ⌈k/2⌉. One consecutive progression realizes the full cost through an explicit range asymptotic to the maximum size of a progression-free set. [Paper and Lean proofs](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/edge_transfer/README.md) · [Audit of items 8–28](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/edge_transfer/Roadmap.md). The numerical asymptotic formula remains open.
**[A power residual for progression-free sets](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/power_residual/README.md) · proof-checked.** For fixed k ≥ 3 and d ≥ 0, put F(n) = log(n/rₖ(n)) + d log log n. The limit 12F(n) − 3F(n⁴) − 2F(n⁹) → L is equivalent to rₖ(n) ∼ n (log n)ᵈ exp(−C√(log n) − L/7) for some C ≥ 0. Convergence of the signed averages also suffices. A tail error of e in the first statement costs at most e/7 in log scale. The [Lean proof](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/power_residual/MeanCriterion.lean) starts with the finite interval definition. The [paper](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/power_residual/Residual.pdf) uses published estimates to exclude this shape for k ≥ 5. Convergence for k = 3, 4 and Erdős #142 remain open.

[Reflection-doubling comparison](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/docs/research/REFLECTION_COEFFICIENTS.md) · Strijker, Deldor14 and Pokulevskii report stronger base-two coefficients, including C < 2.5053671906. The rational conversion is checked independently. The external geometric and spectral claims retain reported status.

**[Recovering a logarithmic exponent from two power comparisons](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/order_criterion/README.md) · proof-checked.** The [new criterion](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/order_criterion/Order.pdf) tests a relative asymptotic with unknown exponent and leading coefficient. It uses the lengths n, n², n³, n⁴ and n⁹. For triples, the Kelley–Meka estimate reduces this family of formulas to [two signed mean limits](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/order_criterion/Corollary.lean). [Both limits](https://github.com/0thernes/erdos-142-frontier-dossier/issues/5) and Erdős #142 remain open. The [earlier criterion](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/power_residual/README.md) treats the square-root exponent separately.

**[Two-state certificate](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/behrend_issue6_exact/SHIFT.md) · computer-assisted.** Subtracting 28 from each entry of the published witness gives a certified operator rate above 0.58050965680760636. The geometric and probabilistic transfer requires a separate argument.

## 0. What changed on 2026-11-29

The [sparse-difference investigation](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/seats/astra-sparse-differences.md) gives a constant-factor equivalence with the unrestricted interval density and exact low-cardinality cases. The [two-step formulas](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/seats/astra-pair-formulas.md) cover every prime progression length. The [555tery replay](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/seats/astra-constant-replay.md) sharpens the recorded three-term construction coefficient to `2√ln(250/73)`. EHPS values below identify their historical construction.

1. **The frontier moved from 1/9 to 1/6.** Raghavan (arXiv 2603.27045v3, Theorem 1.4): `r_3(N) ≤ N exp(−c (log N/log log N)^{1/6})`. The 1/9 of Bloom–Sisask 2023 (an arXiv note, arXiv 2309.02353, with no journal record found; GR187) is superseded. Kıral’s S28 was withdrawn on 2 December 2026. Removing the log-log loss alone would preserve the exponent 1/6.
2. **The defect exponent is the right coordinate.** Write `G_k(N) = log(N/r_k(N))`. The four different targets — exponent limit, leading constant, bounded multiplicative estimate, relative asymptotic — are now separated. For k=3 the unconditional window is `1/6 ≤ liminf log G_3/log log N ≤ limsup ≤ 1/2`.
3. **The third scale.** The problem has three scale parameters: `N` (ambient), `D` (forbidden-difference cutoff), `k` (progression length). The density increment is the N-flow; Raff–Zeilberger's bounded-difference model is the D-flow; the Rankin/Behrend/EHPS constructions are the k-flow. Their interaction motivates experiments. The question fixes k, and the ordinary density limits in k and N disagree. [Quantifiers and diagonal examples](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/seats/astra-diagonal-limits.md) The bounded-difference scale comparison (prior work, `SCALE_COMPARISON.md`) is a partial commutation theorem: `δ(L_D)/β_k(D) → 1` outside a set of cutoffs of logarithmic density zero.
4. **The local-maximum game.** A new finite obstruction: committing to a locally maximum half can permanently exclude the global optimum; 9 of 50 exhaustive cases rule out every optimal left half. The ternary Cantor set explains one case and shows why the classical construction is asymptotically too sparse.
5. **The entropy bridge.** `log_2 I_k(N) = Θ_k(r_k(N))` (Morris–Ortega–Rué, July 2026) and `log_2 I_k(N)/r_k(N) → 1` on a log-density-one set (Pollard–Codex, Nov 2026). The counting function is now an alternative order parameter, with its own quantifier gap.
6. **The no-go countermodel.** An accurate leading deficit can coexist with a full interval of doubling losses. [Section 9 and the Lean proofs](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/angle28/README.md) give the precise exclusion for formulas with vanishing doubling loss.
7. **The formal vacuity proof.** `Opus142Vacuity.lean` formalizes that the upstream `erdos_142` becomes `IsEquivalent.refl` when `answer := r`. The problem's mathematical content lives in an informal "formula must be explicit" convention that Lean does not encode.

---

### Finite interval laws and verification updates, December 1, 2026

Let $r_k(N)$ be the largest size of a subset of $N$ consecutive integers that contains no arithmetic progression of $k$ terms with positive common difference. Five Lean theorems relate these exact finite maxima (ASTINTERVAL). For $1\le k\le \ell$, every $k$-term-progression-free set also avoids an $\ell$-term progression, so $r_k(N)\le r_\ell(N)$. If $N<k$, all $N$ sites may be taken and $r_k(N)=N$. For $k\ge 1$ and $t\ge 0$ the interval bounds are

$$r_k(N)\le r_k(N+t)\le r_k(N)+t.$$

The lower bound preserves a set when the interval grows. For the upper bound, remove the last $t$ sites from an optimal set. The case $t=1$ shows that each increment is zero or one. Both values occur: $r_3(2)=r_3(3)=2$, while $r_3(4)=3$ with witness $\{1,2,4\}$. The full three-site interval contains a progression, as does the full four-site interval. [Lean proofs](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lean/IntervalLaws.lean)

The finite SAT archive records 312 upper certificates. A fresh replay regenerates the encoded formula and the solver trace, checks their digests, and runs the proof checkers. Resuming a run requires that the case, input digests, and checker executable digests match the saved result (ASTSATROW). For cases where unit propagation already gives a contradiction, the historical writer stored a single line feed for an empty list of proof steps. The corrected writer reproduced the original single-byte trace for $k=3$, $N=4$. A fresh replay matched the archived formula, DRUP and LRAT digests for all 16 cases with no DRUP steps and four additional cases. The CakeML checker accepted all 20 LRAT proofs. [Replay driver and historical receipts](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/grok-dossier/lab/verified_sat/README.md)

The historical errata script also miscounted occurrences of the **correct** value $27^{11}=5{,}559{,}060{,}566{,}555{,}523$ as repairs and treated the next-action field of a finding as its status. ASTERR27 records the correction to both operations. The exponent and its value are unchanged by a second replay. [Errata script](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/scripts/apply_errata_2026-12-01.py) · [Findings register](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/FINDINGS.tsv)

The G2 encoding now has a proof of what a satisfying assignment means. For $k\ge 2$ and $1\le t\le N$, a choice of sites extends to a satisfying assignment exactly when it avoids every $k$-term progression and selects at least $t$ sites. In one direction, the proof constructs the counter from the number of unselected sites in each prefix. In the other direction, the clauses force a contradiction if too many sites are missing. An independent comparison recovered all 312 archived DIMACS input hashes from 111,333 progression clauses and 344,624 counter clauses. The general theorem applies to typed clauses. The comparison checks how their variables and signs were written to disk in these 312 instances. [Lean theorem](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lean/G2SequentialCounter.lean) · [Archive comparison](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/astra_audit/encoding-proof.md)

## 1. The defect exponent: the clean formulation

### An exact answer for the first Sherali–Adams relaxation

Burer and Vandenbussche studied the same first lift in 2006. Their Table 2 reports 34.2857 at 60 sites and 40.0000 at 70 sites, both agreeing with the formula below at the reported precision. Historical priority for the uniform formula and its sharp threshold remains unestablished. [Original numerical results, Table 2](https://sburer.github.io/papers/012-liftproject.pdf#page=17)

On the interval hypergraph whose edges are nonconstant three-term progressions, the full first-round Sherali–Adams upper relaxation has optimum exactly `4N/7` for every `N≥11`. The first ten lengths include exceptions, and at `N=10` the exact optimum is `166/29`. Neon supplied the uniform feasible moments and finite numerical observations. Exact rational primal and dual certificates plus partition into blocks establish the eventual equality. Thus this relaxation has a positive limiting density even though the integer optimum has density tending to zero. [Proof and sources](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/seats/astra-full-sa.md) · [Independent exact checker](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/astra_sa_blocks/check.py)

When the same first lift also requires a positive semidefinite moment matrix, its limiting optimum density is exactly one half. A sum over overlapping windows gives the upper bound, and Dash furnished the half-density construction in 2001. [Window proof and boundary cases](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/seats/astra-psd-windows.md)

The first strict separation occurs at 15 sites and persists at every larger size. At 15 the semidefinite optimum is at most 17/2 and the linear optimum is 60/7. Positive semidefinite witnesses establish equality at every smaller positive length. A center-weighted cut tightens the 15-site interval to `25/3 ≤ G(15) ≤ 433/51` (width 8/51, from 1/2), and a modular construction gives `G(N) ≥ N/2 + N/(2q)` with `q` the least odd integer `> ⌊(N−1)/2⌋`, hence `liminf (G(N)−N/2) ≥ 1`; the upper window is still `N/2+O(√N)` and the density still 1/2. Priority of the refinements is unverified. [Exact separation proof and certificates](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/astra_psd_onset/README.md) · [Center-weighted cut](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/astra_psd_cut/README.md)

For the pure linear second-round Sherali–Adams model, write its optimum as U(N) (`UFull(N)` after repairing formalization bugs `E33` and `E34`). The sharp threshold is `U(N) < N/2` for every `N ≥ 17`, **unconditionally proved in zero-Mathlib Lean 4.35.0 by two independent trie verifiers** (`lean/SA2CertsKernel.lean` oct-trie and `lean/SA2FullCerts.lean` binary-trie, upgrading P1 `T5.13` to `proved`). **P5 Tier-B `Q6` is closed with zero gap: `lim_{N → ∞} UFull(N)/N = 6/13`** via two independent zero-Mathlib Lean 4.35.0 proofs (`lean/SA2ExactLimit.lean` and 5-kernel `lean/SA2ExactSixThirteenths.lean` over the 2D multiplicative Følner grid `d = 2^a 9^b`, superseding all finite-`N` and TI-dual upper bounds). Companion Lean proofs establish exact all-`k` **`lim SA_1(H_k(N))/N = (k-1)^2/(k^2-k+1)`** (`lean/SAHierarchyExact.lean`), the universal **Rook-Placement SA law** with Rook Transpose Duality `rookBoard_symm`, exact zero-gap `lim SA_2(H_4)/N = 21/34` & `lim SA_2(H_5)/N = 52/73`, and strict round-3 separation `8/21 ≤ liminf SA_3(H_3)/N ≤ limsup ≤ 8/19 < 6/13` (`lean/RookFolnerSA.lean`), alongside the all-round linear barrier (`SheraliAdamsBarrier.lean`, `SheraliAdamsHierarchyBarrier.lean`). On the SDP side, `lean/Lasserre3CyclicSOS.lean` proves the **first pure-kernel strict `L_3^+ < L_2^+` separation** on `ℤ_13` (`4 ≤ L_3^+ ≤ 40001/10000 < 40859/10000 ≤ L_2^+`; Safe Rust extends to `ℤ_23, ℤ_29`), while standalone 18-module 5-kernel `lab/neon_spectral_sos/` (`46` audited theorems) proves **`L_2(H_3(N)) ≥ N^{2/3}/2` (`∀ N ≥ 1000`)**, exact cyclic `L_2(ℤ_p) = cap_3(ℤ_p)` (`p = 5..37`), first prime integrality gap at `p = 41` (`9 < 10.293788 ≤ L_2(ℤ_41) ≤ 10.848255`), and interval `L_2(H_3(N)) < 0.400` at `N = 28, 29`; linear `Ω(N)` fixed-level Lasserre/SDP `Q7` remains open. [Exact 6/13 Q6 closure](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/sa2_exact_limit/README.md) · [Rook-Placement SA law](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lean/RookFolnerSA.lean) · [Lasserre-3 separation](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/lasserre3_agl/README.md) · [Spectral/SoS Lasserre-2 suite](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/neon_spectral_sos/README.md)

**Four-term cutoffs 23–26 (computer-assisted).** The exact value is $11/27$ throughout. The cutoff-23 certificate gives $27 f_{4,23}(n)\le11n+166$ at every length. A period-27 word gives the matching lower bound through step 26, and 20 sites at length 34 force the intercept. At step 27 this word first fails in a prefix of length 82; cutoffs 27–34 are now closed at $2/5$ below. [Proof, certificates and replay](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/cutoff23-26/README.md)

**Two jumps at period 54 (proof-checked).** The largest support avoiding four-term progressions has 22 sites at cutoff 26, 18 at each cutoff from 27 through 53, and zero once the cutoff reaches 54. Step 27 forbids each opposite pair. Step 54 revisits a single site four times. A parity restriction and a repeated 27-site pattern give the first value. The second uses an 18-site witness and three affine cases that exclude 19. Lean checks all five refutations in the two finite problems. [Proof and replay](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/cutoff27-period54/kernel/README.md) · [Paper](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/cutoff27-period54/kernel/Cycle54.pdf)

**Four-term cutoffs 27–34 (closed at exact density `2/5`, computer-assisted + 5-kernel Lean).** For each $27\le D\le34$, the exact interval density is **$\beta_4(D)=2/5$** with sharp all-length upper bound $5 f_{4,D}(n)\le 2n+32$, closing the earlier $1/135$ bracket $[2/5, 11/27]$. The period-35 word `11101101010010100000101000100110000` (14 occupied sites in 35, first forbidden step 35) supplies the matching lower bound, and dual Rust+Go verification (`12,892` checkpoints, `2,364,977,034` visits, native Lean `ReplayBlocks27.lean`, 5-kernel `Cutoff27Plateau.lean`) closes the upper bound and sharp intercept 32. Next open four-term cutoff is $D=35$ (period-55 lower witness $21/55$ through $D=54$). [Exact closure and Lean proof](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/cutoff27-34/README.md) · [Period-35 witness](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/cutoff27-period35/README.md)

**Four-term cutoff 22 (computer-assisted).** In an interval of length $n$, forbidding four-term progressions of common difference at most 22 gives $39f_{4,22}(n)\le16n+236$. A 32-site word of period 78 supplies the matching lower density $16/39$. Twenty occupied sites in an interval of length 34 make the intercept sharp. [Certificate and independent reader](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/cutoff22-future/README.md) · [Periodic construction](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/cutoff22-lower/README.md)

**Attack 18 · Finite exclusions (computer-assisted).** Any progression-free 44-set in [212] must have at most 19 unordered pairs of distinct points at each sum. Any progression-free 65-set in [365] must meet the 64-point ternary seed in at most 48 points. The [C++](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/attack18/halves-14.txt) and [Rust](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/attack18/halves-14-rust-replay.txt) searches agree through 14 deletions. The separate C++ [endpoint charge search](https://github.com/0thernes/erdos-142-frontier-dossier/tree/bf25d5e9db0012b72dc66ac0d3280ca39b691421/lab/ternary365) excludes 15 deletions. A candidate must omit at least 16 seed points and add at least 17 others. Both existence questions remain open here. [Searches and replay](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/attack18/README.md) · [Paper](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/attack18/Attack18.pdf)

**Earlier seven-deletion census in [365] (computer-assisted).** The six-digit ternary construction with digits zero and one, translated by one, gives a three-term-progression-free set $T$ of size 64 in $[365]$. Two independent searches exhausted 704,494,193 ways to delete up to seven sites from $T$. Every one of the 4,893,284 complete 65-site candidates contained a progression. Thus a progression-free set of size 65 must share at most 56 sites with $T$. The twelve-deletion result above strengthens this bound. [Neighborhood search and reproduction](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/szekeres365-neighborhood/README.md)

**Joint defect profiles · 12 December 2026.** On one set containing arbitrarily late power intervals the defect exponents converge for all fixed progression lengths. A separate argument gives one index from 3 to 4096 with persistent ratio decay on neighborhoods whose centers have upper double logarithmic density at least 7/26611. Lean checks the integer reductions. The density conclusion is derived and unrefereed. Erdős #142 remains open. [Paper](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/power_profiles/Profiles.pdf) · [Proofs and checks](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/power_profiles/README.md) · [Evidence audit for items 8–28](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/power_profiles/ROADMAP.md)

**Adjacent ratios (derived).** The published Kelley–Meka and O’Bryant bounds give one fixed $3\le j\le4096$ and $d>0$ for which $r_j(n)/r_{j+1}(n)\le\exp(-d(\log n)^{1/12})$ throughout $[Y^{1/H},Y]$ for every fixed integer $H\ge2$ and arbitrarily large $Y$. The same good set has upper natural and upper logarithmic densities one. This strengthens the [earlier counting bound](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/fixed_index_density/README.md). With Raghavan’s preprint the index range shrinks to $3$–$64$. Neither argument identifies the index or proves an all-length limit. [Proof and inputs](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/adjacent_windows/README.md) · [Power intervals in Lean](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/adjacent_windows/Windows.lean)

### The second Sherali–Adams relaxation

**Three-term step budgets · proof-checked.** For the second Sherali–Adams relaxation, one fixed set of steps meets a budget at every cutoff and attains the limiting density $6/13$ if and only if the budget tends to infinity. A bounded subsequence fails even with adaptive choices. [Proof and replay](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/sa2_step_budget/README.md) · [Paper](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/sa2_step_budget/StepBudget.pdf) · [Roadmap audit](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/sa2_step_budget/Roadmap.md)

For at most $m$ step sizes through $N$, the normalized optimum on $[0,N]$ is at least

$$
\frac6{13}+\frac{1}{1300000((4m+4)100^m)^2}.
$$

[Standalone Lean 4](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/sa2_step_budget/StepBudget.lean) proves the adaptive obstruction and both directions of the threshold for triples. The general integer extremum remains open.

For fixed $k\ge3$, the [round-two argument](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/sa2_sparse_steps/README.md) gives

$$
\lim_{N\to\infty}\frac{\mathrm{SA}_2(H_k(N))}{N}
=\frac{(k-1)(k^2-3k+3)}{k^3-3k^2+5k-2}.
$$

The earlier [interval theorem for seven](https://github.com/0thernes/erdos-142-atlas/blob/b215cebcffe5a131b517e2074b07e4afdce244b9/lean/SA2PrimeResonanceClosure.lean) establishes $186/229$ independently of the cyclic computation. The [paper](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/sa2_sparse_steps/IntervalRate.pdf) shows that steps with prime factors at most $4k^4$ suffice. For any prescribed budget tending to infinity, a single suitable infinite step set eventually stays under that budget while preserving the limit. All translates of each selected step are retained.

**Evidence.** The general interval and sparsity arguments are paper-only. The [grid reduction](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/sa2_sparse_steps/Grid.lean) and [rate arithmetic](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/sa2_sparse_steps/Rate.lean) are proof-checked under their stated hypotheses. The [finite replay](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/sa2_sparse_steps/verify.py) verified 99 lengths and rejected 83 altered weights. The true asymptotic for $r_k(N)$ remains open.

### 1.1 Four targets, not one

Write `G_k(N) = log(N/r_k(N))`, so `r_k(N) = N e^{-G_k(N)}`. For fixed `k≥3`, `r_k(N) ≤ N` gives `G_k(N) ≥ 0`, and Szemerédi’s theorem `r_k(N)/N → 0` gives `G_k(N) → ∞`; the constructions give `G_k(N) = o(log N)`. Thus `r_k(N) = N^{1-o(1)}` and `r_k(N)/N → 0` simultaneously.

| Target | Statement | What it fixes |
|---|---|---|
| T-exponent | `log G_k(N)/log log N → θ_k` | the power of log N in the deficit |
| T-constant | `G_k(N)/(log N)^{θ_k} → c_k` | the leading constant |
| T-multiplicative | `G_k(N) = c_k(log N)^{θ_k} + O(1)` | bounded multiplicative error against that specified expression |
| T-relative | `r_k(N) = (1+o(1))F_k(N)` | the #142 requirement |

The differences matter. Adding `(log N)^{1/4}` to `c√log N` preserves both exponent and leading constant but divides the predicted size by an unbounded factor. Adding a constant to the deficit changes the ratio by a fixed factor. A proof that reaches T-exponent has not reached #142.

### 1.2 The unconditional window (k=3)

- **Lower bound on the deficit (upper bound on r):** Raghavan, Theorem 1.4: `G_3(N) ≥ c (log N/log log N)^{1/6}`. Hence `log G_3/log log N ≥ 1/6 − o(1)`. The abstract gives the weaker factor $(\log N)^{1/6}/\log\log N$. [Theorem 1.4 and abstract, version 3](https://arxiv.org/html/2603.27045v3)
- **Upper bound on the deficit (lower bound on r):** Behrend-type constructions (Behrend 1946; EHPS 2024; 555tery 2026; Elsholtz–Roth 2026, reported): `G_3(N) ≤ C (log N)^{1/2}`. Hence `log G_3/log log N ≤ 1/2 + o(1)`. The Elsholtz–Roth coefficient is `C < 2.17035` in natural logs (arXiv:2611.40206v1, unrefereed; BOUND_ZOO ERB01).
- **Therefore:** `1/6 ≤ liminf log G_3/log log N ≤ limsup log G_3/log log N ≤ 1/2`.
- The interval is genuine: even the exponent limit is open. The 1/9 figure was the exponent in `exp(−c(log N)^{1/9})`; Raghavan's `(log N/log log N)^{1/6}` has exponent 1/6 (the log log factor is lower order). The prior dossier's 1/9 is a dated snapshot.

### 1.3 The k≥4 window

- k=4: upper `N/(log N)^c` (Green–Tao 2017), lower at least the k=3 construction. The exponent window is wide.
- k≥5: upper `N/exp((log log N)^{c_k})` (LSS 2024); OpenAI 2026 claims `N exp(−c_k(log N)^{ε_k})` for all k≥3, paper-only; the Lean proves the weaker `exp(−c(log log N)^{1+η})`. Lower `N exp(−C_k(log N)^{1/⌈log₂ k⌉})` (Rankin/O'Bryant/Hunter).
- The sixth-root scale is unresolved here for 4 ≤ k ≤ 64. It is impossible for k ≥ 65 by the Rankin construction, even allowing the log-log loss. See [P9](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/p9/HigherLengths.md).

[Roadmap 24 · P9](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/p9/README.md) gives a [paper-only derivation](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/p9/P9.pdf) of the three-term coefficient $2^{-22}$ for $n\ge16$ at Raghavan's scale. Lean checks the finite counterexample to the literal wording of v3 Theorem 4.9 and selected numerical inequalities. The analytic repair uses balanced differences and awaits independent review. [Higher lengths](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/p9/HigherLengths.md) separates the OpenAI paper and Lean statements and explains the obstruction at $k=65$.

### Reducible sets on the two-dimensional torus

[Reducible sets on the torus](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/torus7/README.md) · The [preprint](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/torus7/Torus.pdf) proves $M(7,2)=19$ with a pure-kernel Lean 4.35.0 proof (`[propext, Classical.choice, Quot.sound]`, zero `bv_decide`). Two exhaustive C++ searches exclude the fibre sizes $(18,19,19)$. The earlier bound was $163/441$. The [three-fibre exclusion](https://github.com/0thernes/erdos-142-frontier-dossier/tree/83f49ef9086e2f248847ad813bf66282c1318aea/lab/torus55) improves it to $M(21,2)\le162$ and $v_2\le18/49$. The area argument is on paper. [Audit of roadmap angles 8–28](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/torus7/Roadmap.md).

[Elsholtz and Roth, §7](https://arxiv.org/pdf/2611.40206v1#page=26) ask for the greatest possible area and give an upper bound of $2/5$. A translate of the 21-torsion grid has nine fibres indexed by the affine plane of order three. If a fibre has 19 points, the other eight form four pairs of total size at most 36 each. Without a full fibre the total is at most 162. Averaging the resulting bound over all translates gives the stated area estimate.

The [rigidity proof](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/torus7/Rigidity.lean) assumes the finite size restrictions. At 163 there is either one full fibre with eight of size 18, or two full fibres and a collinear fibre of size 17 with the other six of size 18. Both patterns require a line of sizes $(19,18,18)$. Ruling out that line would imply $v_2\le162/441$. The exact area and the asymptotic equivalent of $r_3(N)$ remain open here.


---

## 2. Three renormalization flows

### 2.1 The three scales

```
N-flow:  r_k(N) ──density increment──▶ α(N) ──inverse theorem──▶ α(1+η) at scale N'
D-flow:  β_k(D) ──max-plus cycle mean──▶ rational density ──D→∞──▶ ?
k-flow:  p_k = 1/⌈log₂ k⌉ ──Rankin/EHPS──▶ lower bound ──k→∞──▶ ?
```

- **N-flow.** Roth → Gowers → Sanders → Bloom–Sisask → Kelley–Meka → Raghavan. The state is density; the step is a density increment on a Bohr set/subprogression; the loss is the inverse theorem. The flow's fixed point is the method's exponent; the truth's exponent is a different fixed point.
- **D-flow.** Fix `D`; forbid differences `1..D`; the extremal density `β_k(D)` exists, is rational, and is attained by a periodic word. The state is a finite history of length `(k−1)D`; the step is the max-plus cycle mean; the loss is the period. The D-flow is **computable**. The full problem is the `D→∞` limit.
- **k-flow.** Fix the construction family; increase `k`; the exponent is `1/⌈log₂ k⌉`; the constant is the sphere-packing constant. The k-flow is **constructive**. The upper bound is the N-flow at fixed k.

### 2.2 What the cutoff comparison proves

For each fixed progression length the requested accuracy is
```
lim_{N→∞} r_k(N)/F_k(N) = 1
```
for an explicit `F_k`. No composition of three limits has been established. For the density `r_k(N)/N` the two orders in `k,N` give 0 and 1. Grok R54 flagged the framing, and the [diagonal analysis](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/seats/astra-diagonal-limits.md) gives a proof and a single growing-length schedule with every density as a subsequential limit. The known partial result is the **scale comparison**:

> For every fixed `k≥3`, `δ(L_D)/β_k(D) → 1` as `D→∞` outside a set of `D` of logarithmic density zero, where `L_D=(k−1)D+1` and `δ(n)=r_k(n)/n`.

The proof (prior work, `SCALE_COMPARISON.md`) uses:
- `β_k(D) ≤ δ(L_D)` (partition into blocks of length `L_D`);
- `δ(L_D) ≤ (1+D/L_D) β_k(D)` (pad an extremizer with `D` zeros);
- the dyadic variation bound `0 ≤ F(b)−F(a) ≤ log 2 + F(b−a−1) ≪_k (1+b−a)^α`, `α=1/⌈log₂ k⌉`;
- a harmonic-window averaging argument: `(1/H)∑_{Y≤D<2^H Y} E(D)/D ≪_k log(H+2)/H^{1−α}`, uniformly in `Y`.

For each fixed positive ε, the comparison leaves open whether `δ(L_D)/β_k(D) > 1+ε` occurs at arbitrarily large cutoffs. One sufficient hypothesis for pointwise comparison is **slow variation**,
```
δ(⌊cn⌋)/δ(n) → 1  for every fixed c>0,
```
or the same for `β_k`. If either holds, the sandwich transfers a pointwise asymptotic for one to the other. This is now the most concrete route to #142:

**Program D (the D-flow program).** Prove slow variation of `β_k` (or `δ`), or find a persistent dip that violates it. The finite-range model is computable; the finite-range lattice is a dedupe case study; the `56/177` example shows the density can drop by `2/3363` when the period reorganises.

[Archived proof package](https://archive.softwareheritage.org/api/1/directory/7f31ba1bf464906db645d9d2b4eb22360e73abcd/) · The two SP-34 entries UD34F1 and UD34F2 give the current status of the earlier open question E142-G-0601.

**SP-34 · A numerical gain at five thirds (proof-checked).** If k ≥ 3 and 5 N ≤ 3 X, then 133 rₖ(N) ≤ 132 rₖ(X). The [paper](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/five_thirds/Envelope.pdf) proves that linear interpolation preserves subadditivity and the two-block inequality. The [Lean proof](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/five_thirds/Envelope.lean) verifies the comparison at every scale using [29 weighted inequalities](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/five_thirds/README.md).

**SP-34 · Uniform doubling at every scale (12 December 2026, proof-checked).** The [paper](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/uniform_doubling/Doubling.pdf) answers the fixed dilation question E142-G-0601. For k ≥ 3 and 777 N ≤ 391 X, the exact inequality is 15 rₖ(N) ≤ 14 rₖ(X). At X = 2N the factors for k ≥ 4, 5 and 7 improve to 6/5, 10/7 and 18/11 respectively. An optimizer at a jump must use the final position. Counting its lifted digits in the last incomplete block removes the rounding loss. [Lean proof](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/uniform_doubling/Doubling.lean) · [Checks and provenance](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/uniform_doubling/README.md). The [parallel interval argument](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/interval_growth/README.md) gives a stronger general factor of 160/137 at doubling. The optimal factor, ratio convergence and the unrestricted asymptotic formula remain open here.

**Attack 25 · D2 and P3 (11 December 2026, derived).** For triples the ratio `β₃(2D)/β₃(D)` has minimum 2/3 over all positive cutoffs. The same minimum holds at `3D+2`. Equality at D = 2 establishes finite sharpness. The [updated table](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/exceptional_cutoffs/ratios.tsv) supersedes the older enclosures at D = 26–32 and uses the collective plateau certificates through 84.

For fixed k, let `M` be the largest `log(δ(L_D)/βₖ(D))` per dyadic shell. Across any H consecutive shells the [paper](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/exceptional_cutoffs/cutoffs.pdf) bounds the sum of `M/log(2/M)` by `Oₖ(H^α)`, with the zero term interpreted by continuity. If D2 fails, the upper natural density of starts with doubling ratio at most q must tend to at least 1/2 as q approaches one from below. Scalar examples explain why the existing logarithmic bounds still permit persistent dips. [Formal scope and reproduction](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/exceptional_cutoffs/README.md) · D05 and D08 remain open.

### 2.3 Why the D-flow is promising

- `β_k(D)` is **rational** and **periodic** at fixed `D`; it can be computed by a finite graph / max-plus cycle mean.
- The D-flow has a **monotone** structure: increasing `D` adds constraints, so `β_k(D)` is non-increasing. The full density is the limit.
- The D-flow has **plateaus** (`4/9` for `D=4..8`) and **tiny drops** (`56/177` to `6/19`); the periods can jump (`177` to `19`). The hard part is not the value but the **certificate**: the optimal period may be enormous, and the constraints that force a density may be a large family of steps.
- The scale comparison turns a D-flow asymptotic into an N-flow asymptotic **off a log-density-zero set**. The remaining task is to control the exceptional set; this is a *pointwise* problem about extremizers, not a new upper-bound method.

### 2.4 The diagonal limits: the quantifier order is part of the problem (added 2026-11-30)

The phrase "three flows commute" must be read at **fixed k**, not as a bare density limit. The density `a(k,N)=r_k(N)/N` has different iterated limits:

- `lim_{k→∞} lim_{N→∞} a(k,N) = 0` (Szemerédi at each fixed k);
- `lim_{N→∞} lim_{k→∞} a(k,N) = 1` (for `k>N` the whole interval qualifies).

Astra's ADL1 proves the two iterated limits; ADL2 gives the finite digit-deletion bound `r_k(N) ≥ ceil(N(1−1/p)^m)` for every prime `p≤k`, with `m` minimal such that `p^m > D=floor((N−1)/(k−1))` (compare Brown–Freedman 1989; no priority claimed); ADL3 constructs a **single nondecreasing schedule** `k(N)→∞` with `k(N)=o(log N)` whose subsequential density limit set is the entire interval `[0,1]`. Consequences:

1. Any "commutation" statement is a **fixed-k** statement; the bare density limits do not commute.
2. The order of limits is part of the problem specification, not a convention.
3. A formula that depends on growing `k` is an **additional theorem**, not a corollary of #142.

Source: `seats/astra-diagonal-limits.md` (ADL1–ADL3; finite check `lab/astra_audit/check_diagonal.py`).

### 2.5 The Fekete obstruction, the opposite regime, and the historical warning (added 2026-11-30)

The white-whale page (`erdosproblemaday.com/day/142-white-whale`, 26 Jul 2026) reports four items worth keeping:

- **Fekete obstruction (paper-only).** Fekete gives the limit of `r_k(n)/n` as its infimum. A [separate concave example](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/angle28/Doubling.pdf) has density tending to zero and full doubling, but the logarithmic deficit divided by `√log n` has two different subsequential limits. See Q2 in [HYPOTHESES.md](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/HYPOTHESES.md).
- **Opposite regime (reported/derived).** If `N` is bounded in terms of `k`, `r_k(N)` is exactly computable, but the formula fractures into arithmetic casework (mod 2, mod 6, …) rather than staying smooth. Both independent models on that page found this. It is not progress on #142, but the one regime with an exact answer is arithmetically messy — a cautionary data point. See Q3.
- **Szekeres 1936 (reported).** A conjectured formula for this problem was disproven six years later; nobody has proposed a candidate formula in print since. This is the historical warning behind T5.
- **5/41 (reported, GR188).** In their September 5, 2023 preprint, Bloom and Sisask prove exponent $1/9$ in Theorem 1. On the same page they report that a more elaborate argument gives $5/41$ and refer to their discussion after Lemma 6. The note presents the proof of the $1/9$ estimate. [Bloom and Sisask, version 1, p. 1](https://arxiv.org/pdf/2309.02353v1#page=1)

The 59-block Google AI Search transcript supplies the analogies audited in `google-ai-search/FIDELITY.md`. Three proposals remain leads: variational optimization of the construction constant, a digit-weight search, and a combination of Lasserre, window and shell constraints. For the leading Behrend objective, rounding the dimension to a nearest integer costs $O(1/\sqrt{\log N})$ in the exponent. This excludes a persistent oscillation caused by that rounding mechanism. Oscillations due to other terms or in $r_3(N)$ itself remain open. GR97–98 give the calculation. Lean checks the loss identity and a uniform bound for every real offset of at most one half in absolute value. [Transcript leads](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/google-ai-search/IDEAS.md) · [Rounding proof](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/grok-dossier/lean-ci/proofs/BehrendRounding.lean)

**First experiments (2026-11-30).** *(i)* **Opposite-regime table** (derived/computer-assisted; corrected 2026-12-01). For `1 ≤ N ≤ 2k`: `r_k(N)=N` for `N<k`; `N−1` for `k≤N≤2k−2` (`2k−N` maximizers); `N−1` for `N=2k−1` with `k` odd (1 maximizer); `N−2` for `N=2k−1` with `k=2m` (`3m(m+1)/2` maximizers); `N−2` for `N=2k` (`⌈k/2⌉²` maximizers). The earlier one-deletion theorem was false at `N=7, k=4`: the step-one intervals share site 4, but `1,3,5,7` misses it, so two deletions are needed. The checker covers 2,544 pairs (ABDY1). *(ii)* **Twin sets**: the dump requires disjoint `A, B` of equal size `m`; then `r_3(⌊N/2⌋) ≤ m(N) ≤ r_3(N)`, so its Behrend-growth question is answered. The `A=B` reading gives `2r_3` and is not the dump's definition; the computed `N=24` value 16 vs `2r_3=20` stands. *(iii)* **LP + local windows** (full interval excluded) is *not* tight at level 1: gaps `+0.67..+1.0` at many `N ≤ 30`; the Lasserre/SoS lift is needed. *(iv)* **No-carry sphere scan** (`digits 0..⌊m/2⌋−1`, exact DP): the effective `c = log(N/size)/√log N` ranges `≈2.14–2.46` for `N ≤ 10^15`, non-monotone and crossing below 555tery's `2.219010` (EHPS `2.220039`); the asymptotic constant is invisible at computational scales. *(v)* `β_3(27)` via the Rust solver failed three times (two 8 GB allocations, one 4 GB allocation at 8.1 GB free), but the exact value was then proved by Astra's strict-prefix theorem: `β_3(27)=2/7`, with two maximizing period-28 orbits. The interval `2/7 ≤ β_3(27) ≤ 384/1321` is closed. Details: `lab/EXPERIMENTS_2026-11-30.md`; `lab/astra_cyclic27/`.

**Definitional splits (2026-12-01, Astra).** The dump's two golden-ratio predicates define different hypergraphs: the floor-offset model forbids `(1,3,4)` and allows `(1,3,6)`, the tolerance-one model does the opposite; their optima first differ at `N=4` (2 vs 3), and at `N=32` they are 10 vs 11. The balanced two-color packings #24 and #6 first differ at `N=6` (3 vs 2). Neither pair is a theorem about `r_3`; both are finite definitional warnings (AX03, AX05).

---

## 3. The D-flow in detail

### 3.1 Definitions and the sandwich

Fix `k≥3`, `D≥1`. Let `f_{k,D}(n)` be the largest size of `A⊆[n]` with no nonconstant `k`-AP of common difference `≤D`. Subadditivity gives `β_k(D)=lim f_{k,D}(n)/n`. Put `L_D=(k−1)D+1`.
- Every block of `L_D` integers contains at most `r_k(L_D)` points of a bounded-difference-free set, so `β_k(D) ≤ δ(L_D)`.
- Repeating an unrestricted extremizer of length `t` with `D` zeros gives `β_k(D) ≥ δ(t)/(1+D/t)`; with `t=L_D`, `δ(L_D) ≤ (1+D/L_D)β_k(D)`.
- Hence `1 ≤ δ(L_D)/β_k(D) ≤ 1+D/L_D < k/(k−1)`.
The sandwich is exact at the endpoints; the ratio is the **scale-change cost**.

### 3.2 Early cutoff densities and their published ranges

| k | D=1..18 (k=3), 1..8 (k=4), 1..6 (k=5) |
|---|---|
| 3 | 2/3, 2/3, 1/2, 4/9, 4/9, 4/9, 4/9, 4/9, 2/5, 4/11, 1/3, 56/177, 6/19, **6/19, 6/19, 6/19, 6/19, 6/19** |
| 4 | 3/4, 2/3, 2/3, 3/5, 4/7, 4/7, **6/11, 6/11** |
| 5 | 4/5, 4/5, 4/5, 4/5, 2/3, **11/17** |

Raff and Zeilberger’s printed table ends at D=17 for triples, D=8 for four terms, D=5 for five terms, and D=5 for six terms (`β_6(5) = 22/30 = 11/15`, printed on p. 2). Their four-term entries at 7 and 8 already equal 6/11. The consecutive exact cutoffs now reach **D=84** for three terms, **D=34** for four terms, **D=24** for five terms and **D=11** for six terms. The extensions contribute 67 + 26 + 19 + 6 = **118 exact entries** relative to the printed table. The earlier count of 117 stopped at six-term cutoff 10. [Angle 17](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/dflow17/README.md) added cutoff 11 with density 58/89. A plateau contributes an entry for each cutoff. The proof and Roth-escape separation at `k=6, D=5` concern an entry already in the table. The period-19 construction extends the published triple value to 18. At 19 the drop from 6/19 to 8/27 is 10/513, exactly 295/9 times the earlier drop of 2/3363. The C++ replay checks 19,925,242 upper inequalities, and the same period-27 word works through cutoff 26. Of the 256 subsets of steps 1 through 8, exactly 54 force density 4/9, including 13 inclusion-minimal families. [Printed table, page 2](https://arxiv.org/pdf/0907.2831#page=2) · [Upper replay](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/neon_plateau_replay/README.md) · [Frontier addendum](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/papers/suite/FRONTIER-ADDENDUM.md)

### 3.3 The 56/177 example

At `k=3, D=12`, `β=56/177≈0.316384`. The certificate graph has **96,847 states** and **140,840 allowed transitions**. The optimal periodic word has **177 positions**, 56 occupied. The first newly allowed progression has step 13; there are 10 step-13 starts; six occupied runs of length 3 and two of length 4; at least **8 deletions** repair the word to `48/177`. Reoptimizing at cutoff 13 gives `6/19≈0.315789`; the difference is `2/3363≈0.000595`. A tiny change in value requires a change of periodic structure (177 → 19). The tight graph has a unique directed cycle up to rotation; the period-19 word first fails at step 19.

**Cutoffs 19 through 26.** The Python runs at [19](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/out/beta3_D19.json) and [20](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/out/beta3_D20.json) exhausted memory. The Neon4 Rust computation and independent C++ replay give $\beta_3(D)=8/27$ throughout this range (B052). A periodic word by itself supplies only a lower bound. The [Lean proof](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lean/Cutoff19Rigidity.lean) obtains the upper bound from 32,269 positive-score states. It also shows that $27|A|\le 8n+104$ is sharp, with equality precisely at $n=27q+14$ for the unique labelled set that occupies residues $0,1,3,4,9,10,12,13$ modulo 27 on $[0,n)$. See the [proof and replay guide](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/neon_plateau_replay/README.md) for the 2005 construction and the distinction between the two certificates.

**One more site.** For three-term progressions, fix any set $S$ of forbidden positive steps containing $1,\ldots,19$. Write $f_S(n)$ for the maximum number of occupied sites. The [second score theorem](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/papers/cutoff19-rigidity/SecondLayer.pdf) gives $27f_S(n)\le8n+96$ whenever $n\not\equiv14\pmod{27}$. The gap between 96 and 104 follows from the four possible terminal patterns at score at least 96. Removing a forced block of 27 sites preserves the score and reduces the classification to shorter intervals.

At length $27q+15$ the maximum is $8(q+1)$ exactly when $S$ contains no $27t$ with $1\le2t\le q$ and $t$ integral. When that size survives, the [Lean enumeration](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lean/Cutoff19LayerFull.lean) gives four maximizers for $q=0,1$. For $q\ge2$ there are three persistent words and up to $q$ further words, each obtained by stretching one internal gap. The [step spectrum](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lean/Cutoff19LayerSpectrum.lean) determines whether all, just the central one, or none of these further words survive. With ordinary cutoffs 19 through 22 the count is $q+3$. With cutoffs 23 through 26 it is three.

For example, on 96 sites there are six maximizers of size 32 when $S=\{1,\ldots,19\}$. Adding just step 40 preserves all six. Adding just step 41 leaves four, and adding just step 32 leaves three. Adding step 27 lowers the maximum itself. The [SAT replay](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/neon_plateau_replay/check_second_layer.py) checks these finite examples independently. The classification leaves open the new optimum after a drop in general, and it does not determine the asymptotic growth of $r_3(n)$.

**Cutoff 27 is exact (2026-12-01).** `β₃(27)=2/7`, not merely `2/7 ≤ β ≤ 384/1321`. The proof is a strict-prefix weight argument: give each 1 weight 5 and each 0 weight −2; every legal word on steps 1..27 has `7|w|₁ − 2|w| ≤ 30`, and the period-28 word with occupied residues `{0,1,3,4,9,10,12,13}` attains equality and density 2/7. The level enumeration has 79,685 words and dies at length 63; the independent C++ checker agrees. The two maximizing period-28 orbits are `0000000000000011011000011011` and `0000010001100010000010100101`; multiplication by 23 mod 28 relates them, and every maximizing shift-invariant measure is a convex combination of their uniform measures. Priority of the cutoff value and the orbit classification is unverified. This closes the D=27 rung; it does not measure the decay. [`lab/astra_cyclic27`](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/astra_cyclic27/README.md)

[Angle 17](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/dflow17/README.md) closes the six-term cutoff at $D=11$ with density $58/89$. A single period-89 orbit attains it. At $D=12$ the upper bound is $154/237$. For three, four and five terms the original intervals remain open, with improving periods excluded through 105, 73 and 55 respectively. The finite searches are computer-assisted. Lean verifies the construction and the reduction to the explicit finite check. [Paper](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/dflow17/cutoff89.pdf) · [Code and transcripts](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/dflow17/README.md)

**The exact ladder reaches 84 for three terms, 34 for four terms, 24 for five terms and 11 for six terms (11 December 2026).** For three terms, cutoff 28 has density 8/29, cutoffs 29–36 have density 10/37, cutoffs 37–38 have density 10/39, cutoffs 39–51 have density 3/13 ($13f_{3,39}(n)\le3n+85$, 11,503,082 transition inequalities), cutoffs 52–64 have exact density 14/65 ($65f_{3,D}(n)\le14n+466$, `Cutoff52Plateau.lean`), **cutoffs 65–68 have exact density 14/69** ($69f_{3,D}(n)\le14n+530$, `Cutoff65Plateau.lean`), and **cutoffs 69–84 have exact density 1/5** ($5f_{3,D}(n)\le n+39$, `Cutoff69Plateau.lean`; tri-verified C++20/OpenMP/BMI2 ASM + Safe Rust + Zig `ReleaseSafe`; next open cutoff $D=85$). For four terms, **cutoffs 27–34 have exact density 2/5** ($5f_{4,D}(n)\le2n+32$, dual Rust+Go 12,892 checkpoints / 2,364,977,034 raw 81-bit visits + native Lean `ReplayBlocks27.lean` + 5-kernel `Cutoff27Plateau.lean`; next open cutoff $D=35$, period-55 lower witness $21/55$ through $D=54$). For five terms, cutoffs 7–24 equal 16/25 and the interval at 25–26 is $[5/9,11/19]$ (AG21B8). For six terms, **$\beta_6(5)=11/15$, $\beta_6(6)=5/7$, $\beta_6(7)=28/41$, $\beta_6(8)=277/412$** (minimal period $\ge 412$ via `CutoffFrontierExt.lean`), **$\beta_6(9)=75/112$, $\beta_6(10)=17/26$** and [**$\beta_6(11)=58/89$**](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/dflow17/README.md). Earlier results include a constructive all-period cyclic ceiling $\sup_{P\ge 8}\operatorname{cap}_6(\mathbb{Z}_P)/P \le 2/3$ in `RothEscapeCascade.lean`, `K6RothEscape.lean`, `GeneralCompression.lean`, `HigherCutoffsFrontier.lean`, and 4-language ASM/C++20/Safe Rust/Zig verification. Companion v0.18.0 5-kernel closures resolve **all 11/11 order-64 abelian optima in Lean** (`Order64AbelianComplete.lean` + 345/345 LRAT), infinite non-abelian $D_{2n}/Q_{4n}/E_d^\pm$ and complete order-16/32 atlases ($Q_{32}=8<9\le\alpha_3(A)$), sub-$N^{4/5}$ prime-base saturation $s_5(43^t)\le 20^t$ + super-$\sqrt{N}$ $s_k(N)/\sqrt{N}\to\infty$, and the general $k$-AP Erdős–Selfridge Potential Theorem. Global priority is unverified. [Cutoffs 52–64](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/cutoff52-64/README.md) · [Cutoffs 65–84 Lean](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lean/Cutoff69Plateau.lean) · [Cutoffs 27–34](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/cutoff27-34/README.md) · [Cutoffs 5-term 25–26](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/cutoff5-25/README.md) · [Six-term frontier](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/zig_dflow_frontier/README.md) · [Frontier-chain lab](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/neon_frontier_chain/README.md)

### 3.4 What the D-flow says about #142

- If `β_3(D)` decays like `exp(−c(log D)^{1/2})`, then the D-flow is Behrend-compatible (T1).
- A cutoff exponent strictly below 1/2 would transfer to the leading defect scale. Raghavan already forces any such exponent to be at least 1/6.
- If `β_3(D)` has no smooth decay (plateaus, jumps, period reorganizations), then the N-limit may fail to exist (T4).
- The finite-range model is a **laboratory**: it is exact, rational, and computable; it can distinguish the candidate truths at small D, even if the asymptotic D→∞ is hard.

**Conjecture D1 (bounded-difference decay).** For every fixed k≥3, `log(1/β_k(D)) = (c_k+o(1))(log D)^{1/⌈log₂ k⌉}`. This is the D-flow analogue of O-C1. Exact finite data now reach D=84 for k=3, D=34 for k=4, D=24 for k=5, and D=11 for k=6, using max-plus, strict-prefix, and compressed-checkpoint methods.
**Conjecture D2 (slow variation).** `β_k(⌊cD⌋)/β_k(D) → 1` for every fixed c>0. If D1 and D2 hold, the scale comparison gives the N-flow asymptotic `r_k(N) = N exp(−(c_k+o(1))(log N)^{1/⌈log₂ k⌉})` — i.e., O-C1. This is the cleanest route from the computable model to #142.

### 3.5 The state-space identity and the cost of the D-flow (new, 2026-11-29)

**Theorem (state-space identity).** For k=3, the reachable state set of the bounded-difference automaton at cutoff D has exactly `I_3(2D)` elements — the number of 3-AP-free subsets of `[2D]`.

*Proof sketch.* (⇒) A reachable window of the last 2D bits contains no 3-AP of difference ≤ D: any 3-AP inside the window was completed when its largest element was appended, with the other two already present, contradicting legality (and every 3-AP inside `[2D]` has difference ≤ D−1 < D). (⇐) Any 3-AP-free subset of `[2D]` is reachable: build it left to right; when appending position n ≤ 2D, every new 3-AP ends at n and has difference ≤ (n−1)/2 < D; the prefix is 3-AP-free by induction. ∎

**Verification (two independent implementations, D=1..16).** Automaton states (codex certificates, verified 24/24): 4, 13, 40, 106, 278, 705, 1760, 4151, 9526, 20944, 45589, 96847, 204380, 425859, 880288, 1794256 — identical to the DFS counts of 3-AP-free subsets (`lab/entropy_count.py`), which in turn match Neon4's independent partition-function table at N≤24. This is corecursive deduplication in action: two seats computed the same sequence under different descriptions, and the merge *discovered* the identity.

**Consequences.**
1. **The state explosion of the D-flow IS the entropy growth**: `|states(D)| = I_3(2D) ≈ exp(Θ(r_3(2D)))` (Morris–Ortega–Rué). The cost of the finite-range certificates is governed by the counting function — a precise bridge between the entropy results and P1.
2. **Observed graph sizes.** The full-history graph has 7,207,773 states at D=18 and 14,273,328 at D=19. Strict-prefix enumeration uses a different state space. Its counts measure the cost of that method and cannot be substituted for I₃(2D). [Full graph at 19](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/neon_plateau_replay/README.md) · [Strict-prefix certificate at 39](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/astra_prefix_crosscheck/cutoff39.md)
3. **The D-flow decay is locked to the N-flow**: the sandwich gives `|log(1/β_k(D)) − G_k(L_D)| ≤ log(k/(k−1))` — an additive constant. So the D-flow cannot independently reveal the exponent; its independent value is the **certificate structure** (periods, unique cycles, exceptional cutoffs), not the decay rate. The small-D power-law fit (slope ≈ 0.34, R² ≈ 0.87) is the pre-asymptotic shape of `G_3` at `N ≈ 2D ≤ 32`, nothing more.
4. **Slow variation.** The doubling ratios β₃(2D)/β₃(D) are exact through D=42. The ratio falls from 81/104 at D=25 to 189/260 at D=26. At D=42 it is 13/15, followed by a drop of at least 1/30. Each ratio at D=43–45 lies in [17/21, 5/6]. Finite ratios do not decide whether the limit equals one. [Calculation, enclosures and proof](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/seats/astra-cutoff-doubling.md)

**Finite interval verification.** For the ordinary interval, r₃(N) is 17 at N = 51–53, 18 at 54–57 and 19 at 58–59. An independent [Lean proof by minimum diameter](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/angle23/README.md) checks these known values from scratch. The finite counts give no asymptotic equivalent.

The atlas recomputed total counts I₃(N) through N=60. Totals through 80 and maximum-set counts through 140 were already public. At N=58 the three highest coefficients are 34,226, 187 and 2, giving 187² < 34,226 × 2. The failures at 58, 59, 63, 64 and 65 can all be read from Cariboni’s published triangle. Beyond that triangle, at N=74 the coefficients 79,166, 278 and 1 violate the same inequality by 1,882. The top three coefficients have been tabulated through N=92. Two independent programs agree throughout 70–86. The final six rows have one deposited implementation. These restricted counts leave open whether log-concavity fails infinitely often. [Published totals](https://oeis.org/A051013) · [Maximum-set counts](https://oeis.org/A262347) · [Size-refined triangle](https://oeis.org/A334187) · [Methods and checks](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/docs/research/SCIENTIFIC_REVIEW.md#a-failure-of-log-concavity-beyond-the-published-triangle)

### 3.6 The Roth escape: the D-flow is a local shadow (added 2026-11-30)

A cutoff extremizer may admit larger steps. For cyclic comparisons the atlas forbids each nonzero step, including a half-turn at even period. MCode’s deposited outputs contain 52 numeric values among the 58 periods 3–60. Periods 53, 55–59 and the extra attempt at 177 have null entries. Other computations and OEIS give values for some of these cases. [Cyclic output](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/mcode-lab/results/roth_caps_cache.json) · [Coverage check](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/atlas_review_20261130/verify_cyclic_coverage.py) · [OEIS A304884](https://oeis.org/A304884)

- For **every** cutoff `1 ≤ D ≤ 16` except `D = 12`, the certified extremizer of `β₃(D)` is a genuine 3-AP-free set (its first progression difference equals its period), and its density equals `cap_3(Z_p)/p` at the optimal period.
- At **D = 12** it is **not**: the `56/177` word contains a 3-term progression of common difference 13, while the best fully progression-free density at any period `p ≥ 13` is `cap_3(Z_19)/19 = 6/19`. The margin is `56/177 − 6/19 = 2/3363`.

So the local density function is a **shadow of `r_k(N)`, not a rescaled copy**: as `D` grows, the local optimum exploits the small-difference restriction instead of Roth-type avoidance. The sandwich still locks the **values** `β_k(D)` and `δ_k(L_D)` up to the constant factor `k/(k−1)`, but the **witnesses** need not be globally AP-free. Consequences:

1. A D-flow numeric is **not** an independent witness for an N-flow conjecture (Grok GR26; the two are equivalent by the sandwich).
2. The optimal periods jump: `3, 3, 4, 9, 9, 9, 9, 9, 10, 11, 12, 177, 19, 19, 19, 19` for `D=1..16`; any procedure assuming smooth period growth fails at D=12 (MC07).
3. Three of the 19 recorded higher-density witnesses in `constraint_cores.json` are valid but **not tight** (MC04); the stored verifier checks admissibility, not tightness. A "verified" bounded-difference value must split into three checks: density, certificate, witness tightness (MC12).
4. O'Bryant's `r_{k,D}` (no k-term **polynomial** D-progression) is a different object from this dossier's difference-bounded `α_{k,D}` (no k-term **arithmetic** progression of difference ≤ D); they coincide only at D=1 (MC09). Reserve `α_{k,D}` for the latter.

Sources: `seats/mcode-report.md` MC01–MC12; `mcode-lab/results/roth_escape.json`, `roth_caps_cache.json`; `BOUND_ZOO` MCB05–MCB07.

### 3.7 The Roth escape: the D-flow extremizers are not Roth sets (new, 2026-11-30, MCode seat)

Section 3.3 records that the `D = 12` extremizer's first newly allowed progression has step 13. It did not say what that means, because the comparison object was missing: **the cyclic Roth function**

    cap_3(Z_p) := the largest subset of Z_p containing no 3-term progression at all,

For p > 13, a fully progression-free residue set lifts periodically to an integer set avoiding each step 1 through 13. Its density therefore cannot exceed β₃(13)=6/19. At p=13 exhaustive enumeration gives 4/13 < 6/19. The cyclically admissible six-site witness at p=19 attains 6/19, so the maximum over **all** p ≥ 13 follows even with gaps in the cyclic sweep. [Two boundary witnesses and exhaustion at 13](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/atlas_review_20261130/verify_cyclic_coverage.py) · [Cutoff-13 upper certificate](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/erdos142-codex-computation/certificates.json)

**The dichotomy.** For each $1\le D\le16$ except $D=12$, a certified maximizing word of period $p$ has cyclic support avoiding every nonzero residue step. Its periodic extension to the integers first contains a triple at step $p$. At $D=12$ the maximizing word occupies 56 residues modulo 177 and contains a triple of step 13. The cyclic bound above gives

$$
\beta_3(12)-\max_{p\ge13}\frac{\operatorname{cap}_3(\mathbb{Z}/p\mathbb{Z})}{p}=\frac{56}{177}-\frac{6}{19}=\frac{2}{3363}.
$$

Section 3.3 obtains the same difference by increasing the cutoff from 12 to 13.

**Reading.** This is the sharpest available evidence that `beta_k` is a *shadow* of `r_k` and not a rescaled copy. As D grows, the local optimum increasingly exploits the restriction to *small* differences instead of Roth-type avoidance: a set of 56 residues in `Z_177` that is locally 3-AP-free but globally full of progressions. It is a direct, computable instance of the D-flow and the N-flow being different objects - which is exactly what GR26 says when it rules out D-flow numerics as independent evidence for an N-flow conjecture.

**Minimal realizing periods.** The certified extremizer periods for `D = 1..16` are

    3, 3, 4, 9, 9, 9, 9, 9, 10, 11, 12, 177, 19, 19, 19, 19.

The jump `12 -> 177 -> 19` breaks any assumption that the period grows smoothly with D, and it is the mechanism behind the 2/3363 drop: a change of value of six parts in ten thousand requires a change of periodic structure.

**Two methodological consequences.**

1. *A bounded-period witness search is a lower-bound device.* A periodic witness with $c$ occupied sites per period $p$ proves $\beta_k(D)\ge c/p$. A search through periods 1 to 14 cannot by itself certify optimality over all periods. At cutoff 19 the matching upper bound requires a separate argument (B052).
2. *The optimum's period can exceed any searched bound.* The D = 12 optimum needs period 177, invisible to a search bounded at 40 (or at 14).

**Cross-checks.** `alpha_{3,14..16} = 6/19` agrees with B043, computed by a different route, with the same period-19 word. `cap_3(Z_27) = 8` exactly, and the Neon period-27 word has 8 ones - an independent agreement between a HiGHS MILP on the cyclic group and the Rust/C++ route. All 24 pre-existing certificates, both frontier lists (13 minimal families at 4/9, 19 maximal families above 4/9) and all 19 recorded witnesses were reproduced by a separate solver with separate certificate checkers.

**Limits.** The cyclic sweep computes individual capacities at the periods recorded in its solver output. The cutoff-13 argument above bounds the density at every larger period, including those where the individual capacity remains unknown. Computing `cap_3(Z_p)` for even `p` requires the degenerate difference `d = p/2` to be included (an arithmetic progression of common difference `p/2` is the genuine integer progression `x, x+p/2, x+p`); omitting it over-counts the cap and would manufacture a spurious escape at every cutoff. Values past the published range: `alpha_{4,7} = alpha_{4,8} = 6/11`, `alpha_{5,6} = 11/17`. Three of the nineteen recorded higher-density witnesses are valid but **not tight** and are superseded in `mcode-lab/results/frontier_classification.json`.

Seat: MCode (MiniMax Code). Claims `MC01-MC13` in FINDINGS, `MCB01-MCB07` in BOUND_ZOO, `MCC01-MCC03` in seats/CONFLICTS.tsv; evidence under `mcode-lab/`. Erdős #142 remains open; nothing here improves a bound on `r_k(N)`.


---

## 4. The N-flow: the frontier, corrected

**SP-46 · proof-checked.** A single infinite 3-AP-free set can preserve any legal finite prefix and attain every normalized cluster value in $[0,1]$ along each member of a prescribed countable family of unbounded length sets. The earlier uniform construction attains liminf exactly $1/4$. The [strict quarter theorem](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/strict_quarter/README.md) gives a different set with $(q+1)r_3(N)\le4q A(N)$ for one integer $q>0$ and all $N$, without a doubling hypothesis. The optimal liminf and Erdős #142 remain open. [Paper](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/prefix_profiles/Prefixes.pdf) · [Source and replay](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/prefix_profiles/README.md)

For any target sequence in the unit interval one can select increasing permitted lengths at which the normalized counts follow those targets within $2/(i+1)$. The length sets are fixed before the infinite set. The proof charges each crossing triple to one translation. The uniform construction instead controls how much of an extremal block remains unseen. See the [companion dossier](https://github.com/0thernes/erdos-142-frontier-dossier/tree/main/lab/prefix_profiles).

### 4.1 The sequence

| Year | Bound | Method |
|---|---|---|
| 1953 | `O(N/log log N)` | Roth density increment |
| 2011 | `O(N(log log N)^6/log N)` | Sanders (the paper prints exponent 5; a calculation error in that paper, [B006R](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/BOUND_ZOO.csv)) |
| 2016 | `O(N(log log N)^4/log N)` | Bloom, quantitative improvement for Roth's theorem ([B051](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/BOUND_ZOO.csv)) |
| 2020 | `O(N/(log N)^{1+c})` | Bloom–Sisask almost periodicity |
| 2023 | `N exp(−c(log N)^{1/12})` | Kelley–Meka sifting |
| 2023 | `N exp(−c(log N)^{1/9})` | Bloom–Sisask modification (arXiv note; no journal record found, GR187) |
| 2026 | `N exp(−c(log N/log log N)^{1/6})` | Raghavan |
| 2026 | `N exp(−c(log N)^{1/6})` (claimed) | Kıral, S28, retracted 2026-12-02. Excluded from the bounds. |

The exponent window for `G_3` is `[1/6, 1/2]`. The N-flow has improved the upper bound by a factor in the exponent of `log N` from `1/12` to `1/6` in three years; the lower bound has stayed at `1/2` for 80 years. The gap is the method-vs-truth gap.

### 4.2 The OpenAI 2026 scope

- Paper: `r_k(N) ≤ C_k N exp(−c_k(log N)^{ε_k})` for all k≥3, 198 pages, 2026-09-23.
- Lean: `r_k(N) ≤ C N exp(−c(log log N)^{1+η})`.
- The Lean proves a weaker bound; the paper's headline is paper-only; the teorth note says "not yet digested by a human reader, so the informal status remains open".
- For #142: the paper narrows the k≥4 upper bound but does not give an asymptotic formula; the k=3 exponent is not improved by the paper (authors' claim); Raghavan is the k=3 frontier.

### 4.3 The four-target discipline

Every claimed "solution" must state which target it reaches. A proof of `T-exponent` with θ=1/6 is not a proof of #142. A proof of `T-relative` with `F=N exp(−c(log N)^{1/2})` would be. The literature often reports the exponent as if it were the formula; the atlas separates them.

---

## 5. The k-flow: the digital staircase

**SP-35 · proof-checked.** For some fixed $3\le k\le4096$, the additive gap $r_{k+1}(N)-r_k(N)$ tends to infinity as $N\to\infty$. The [original deduction](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/adjacent_persistence/Gaps.pdf) uses two external estimates. The [joint Lean proof](https://github.com/0thernes/erdos-142-frontier-dossier/blob/6958c638ed21d557625695d7704b870787885a2b/lab/persistent_gap_km/Complete.lean#L11-L27) discharges both. Its [axiom audit](https://github.com/0thernes/erdos-142-frontier-dossier/blob/6958c638ed21d557625695d7704b870787885a2b/lab/persistent_gap_km/verification.txt) records only the three standard Lean axioms for both final theorems. The proof does not identify the index or establish that $r_k(N)/r_{k+1}(N)$ tends to zero. The case $k=3$ and Erdős #142 remain open. [Original sources and replay](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/adjacent_persistence/README.md)

**Correction to IU-G-017 in Opus note 26b.** For $N\ge 2L-1$ the buffered construction of SP-06 and subadditivity give $r_{k+1}(N)-r_k(N)\ge r_{k+1}(L)-r_k(2L-1)$. The cost controls every burst of increments over that terminal interval. A finite chain forces an unbounded surplus at a recurrent index. This answers the existential question in note 91, SP-35. See [the earlier ratio windows](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/adjacent_windows/README.md) and [the Dossier](https://github.com/0thernes/erdos-142-frontier-dossier/tree/main/lab/adjacent_persistence).

### 5.1 O-C1

For every k≥3, `r_k(N) = N exp(−(c_k+o(1))(log N)^{1/⌈log₂ k⌉})`, with `c_k>0`.
- k=3: exponent 1/2; `c_3 ≤ 2√(ln 2)·√(log₂(24/7)) ≈ 2.220` (the EHPS constant in natural logs), improved to `2√ln(250/73) ≈ 2.219010` (555tery, kernel-checked) and to `C√ln 2 < 2.17035` (Elsholtz–Roth 2026, reported). *Updated 2026-12-01.*
- k=4: exponent 1/2; k=5..8: 1/3; k=9..16: 1/4; a devil's staircase.
- The exponent is the binary information content of k; the constant is a sphere-packing constant.
- This is **our synthesis**, not a published theorem. The k=3 case is the folklore "common belief is 1/2" (Kalai 2024); the general staircase extrapolates the Rankin/O'Bryant/Hunter constructions.

### 5.2 The constants

| Construction | Base-2 constant C in `2^{−(C+o(1))√log₂ N}` | Natural-log c |
|---|---|---|
| Behrend 1946 | 2√2 ≈ 2.828 | 2.354 |
| Elkin 2008 | 2√2 (improves log factor) | 2.354 |
| EHPS 2024 | 2√(log₂(24/7)) ≈ 2.667 | 2.220039… |
| 555tery 2026 | 2√(log₂(250/73)) ≈ 2.665 | 2.219010… |
| Elsholtz–Roth 2026, dimension 2 (reported) | < 2.65675 | < 2.21189 |
| Elsholtz–Roth 2026, tower limit (reported) | 2√(log₂ r_∞^{−2}) < 2.60685 | < 2.17035 |
| [555tery on Deldor14’s two-state construction](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/behrend_issue6_exact/README.md), reported | < 2.5053671906 | < 2.085855008 |
| [Same witness with signed curvature](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/one_sided/README.md), conditional | < 2.505367111909 | < 2.085854941663 |
| Lower bound on c_3 | — | ≥ ? |

The constant is not known to be optimal. The EHPS torus building block has area approaching 7/24; the finite search is not the asymptotic. The "constant problem" is a separate, tractable research lane. *Update 2026-12-01:* Elsholtz and Roth (arXiv:2611.40206v1, submitted 30 November 2026, unrefereed, not replayed here) build a tower of reducible sets with $(\operatorname{vol}T_d)^{1/d}\to r_\infty\in[0.55499308,0.55499309]$. This gives the base-2 constant $C=2\sqrt{\log_2 r_\infty^{-2}}<2.60685$ and the natural-log constant $C\sqrt{\ln 2}<2.17035$. Their two-dimensional set of area about $0.294313>7/24$ already gives $C\sqrt{\ln2}<2.21189$, below 555tery's $2.219010$. The Elsholtz–Roth values are labeled `reported`; See the issue 6 comparison for later constructions and their verification scopes.

### 5.3 The staircase tests

[12 December 2026 · Five terms and density stability](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/scale_stability/README.md). Fixing a common label count lets us retain three fifths of the digit alphabet. [Five.five_bound](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/scale_stability/Bound.lean) proves the finite inequality including the count. The [optimization](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/scale_stability/FiveTerms.pdf) reduces the leading binary coefficient to 5.419597 with the exponent still 1/3. [Stability.slow_iff_stable](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/scale_stability/Equivalence.lean) gives an equivalent distribution test for slow variation and a quantitative converse via initial intervals. Pointwise decay remains open. [Roadmap 8–28 review](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/scale_stability/audit.md).

[Roadmap 11 · 11 December 2026](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/p11_staircase/README.md) compares 182 explicit construction bounds with 686 finite optima computed using two SAT solvers. With one coefficient per k, held-out relative RMS error is 1.19% on the constructed bounds and 17.58% on finite optima. A linear function of log N scores 12.41% on the latter. Pooling a single coefficient per step is a stronger hypothesis than O-C1. Neither fit decides the extremal asymptotic.

The [digit-lift paper](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/p11_staircase/paper.pdf) obtains a five-term binary loss coefficient of 6(log₂(12/7))^(1/3) ≈ 5.517446 against O’Bryant’s 6. Hunter previously announced a constant saving. The new comparison claims no priority. Lean checks the finite five-term exclusion and a four-term obstruction. The counts and limits are derived in prose.

### 5.4 The nilmanifold tower: a first finite rung (2026-12-01)

The atlas's informal obstruction tower (Fourier → Bohr → Heisenberg → k-step nilmanifold) had never been tested. MCode COMB-041 reports 32 of 64 at modulus four for right-power progressions. An independent parity exhaustion verifies the optimum. The equally large abelian group has known maximum 36. Their density difference is exactly 1/16. At odd modulus, a change of the central coordinate identifies the two progression hypergraphs. The SU(2) numerical checks performed by libirrep are separate from both the finite maximum and the algebraic identity. [Matched controls](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/astra_heisenberg/README.md) · [Published abelian value](https://doi.org/10.1007/s10623-020-00769-0)

---

## 6. The local-maximum game

### 6.1 The commitment experiment

Split `[2m]` into adjacent halves. Player 1 chooses a maximum admissible subset `A` of the left half; Player 2 keeps `A` and adds as many points of the right half as possible. `T(A)` is the best total. The difference `r_k(2m) − max_A T(A)` measures the cost of committing to a local maximum.

| k | m | r_k(m) | Optimal left halves | Best completed totals | r_k(2m) |
|---|---:|---:|---:|---|---:|
| 3 | 7 | 4 | 10 | 6 (5 moves), 7 (4), 8 (1) | 8 |
| 3 | 12 | 6 | 25 | 8 (16), 9 (9) | 10 |
| 3 | 14 | 8 | 1 | 9 (unique) | 11 |
| 3 | 18 | 8 | 97 | 9 (3), 10 (17), 11 (28), 12 (44), 13 (4), 14 (1) | 14 |
| 3 | 20 | 9 | 2 | 12 (both) | 15 |
| 4 | 15 | 10 | 2 | 16 (both) | 18 |

Nine of fifty exhaustive cases rule out **every** optimal left half as the start of a globally optimal solution. At `(k,m)=(3,12)`, the best union of **subsets of two local maxima** is 9 while `r_3(24)=10`; at `(5,8)`, 12 vs 13.

### 6.2 The ternary obstruction

Let `C_t` be the `t`-digit ternary integers using only digits 0 and 1 (leading zeros allowed). There is no carry in `a+c=2b` for `a,b,c∈C_t`; each digit equation forces all three digits equal, so `C_t` is 3-AP-free. For every `x∈[0,3^t−1]\C_t`, write `x=2b−a` digit by digit: for digits `0,1,2` take `(a_i,b_i)=(0,0),(1,1),(0,1)`. At least one digit is 2, so `a<b<x`; hence every missing point in the whole interval is the completion of a triple from `C_t`. At `t=3`, points 15..27 are blocked, and 28 is addable. The construction has `2^t` points on scale `3^t`, density `(2/3)^t = N^{log_3 2−1} = N^{−0.369}`, far too sparse to be extremal.

### 6.3 The lesson

The AP-free problem has **non-optimal substructure**: a globally optimal set need not contain a locally optimal half. Dynamic programming / recursive search must retain a boundary description of which cross-boundary progressions a candidate completes, not just the local optimum. This is a *structural* obstruction to a large class of algorithms and proof strategies. It also explains why the ternary construction is a local trap: it is saturated (every outside point completes a triple) but exponentially smaller than the maximum.

---

## 7. The entropy bridge

### 7.1 The counting function

Let `I_k(N)` be the number of `k`-AP-free subsets of `[N]`. Every subset of an extremizer is legal, so `log_2 I_k(N) ≥ r_k(N)`. Balogh–Liu–Sharifzadeh proved the reverse inequality up to a constant along infinitely many N. Morris–Ortega–Rué (July 2026) proved `log_2 I_k(N) = Θ_k(r_k(N))` for all N and k≥3, with ratio `1+o(1)` on an infinite sequence for k≥5. Pollard–Codex (Nov 2026) proved `log_2 I_k(N)/r_k(N) → 1` on a set of logarithmic density one.

### 7.2 Why it matters

- The counting function is an **alternative order parameter**. If `log I_k(N)` has a clean asymptotic, it may be easier than `r_k(N)`; the bridge transfers it back, at the cost of the all-N quantifier.
- The bridge is a **statistical-mechanical** statement: the partition function at `z=1` vs the ground state. Finite-temperature estimates can lose up to `N log 2 / log z` when used to infer the maximum; the counting theorems control that loss.
- The **Salem–Spencer numerical model** has **limit-point set the whole interval** `[1, 2^{log₃ 2}] = [1, 1.548563…]`: the values 1 (at `3^j`) and `2^{1−α}=1.2915` (at `2·3^j`) are just two points, not the whole story (Grok G5; `seats/CONFLICTS.tsv` CP02). Hence no constant `C` gives `count(N) ~ C N^α`. This is a concrete "no constant" phenomenon in an adjacent self-similar family. It supports T4 (the limit may fail) as a serious possibility.

- **Log-concavity fails.** At `N=58`, `c17=34,226`, `c18=187`, `c19=2`, so `c18²=34,969 < c17c19=68,452`; at `N=59`, `250,000 < 340,448`. Two implementations agree (Neon's Rust and Astra's C++); universal log-concavity of the 3-AP-free independence polynomial is refuted. Unimodality is not decided. [Replay](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/astra_entropy_tail/README.md)

### 7.3 The quantifier gap

`log I_k(N) = (1+o(1)) r_k(N)` at almost every log scale does not give an all-N formula; the exceptional lengths can be infinite. The Pollard–Codex log-density-one result and the Morris–Ortega–Rué all-N Θ result are different strengths. The #142 formula needs the all-N (or all-large-N) relative error.

### 7.4 Random samples and the effective interval length (11 December 2026)

**SP-42, status refuted in the working proof.** For $k=3$, set $p=n^{-c}$ with $0<c<1/2$. The prediction $r_3([n]_p)\sim p r_3(n)$ fails along deterministic windows of lengths. For every fixed threshold, the ratio exceeds it on a set of upper logarithmic density at least $2c$ almost surely. This uses the Bloom–Sisask estimate (S10). The stronger rate using Raghavan (S09) is separate and conditional.

**Derived, unrefereed.** Let $\rho_k(v)=r_k(v)/v$ and $m=\max(1,\lfloor np^{k-1}\rfloor)$. For fixed $k\ge3$ and $np\to\infty$, the maximum and the base-two logarithm of the count of progression-free subsets of the random sample are both of order $pn\rho_k(m)$ with high probability. Residues modulo $2m$ give the lower estimate. A weighted iteration of Campos–Samotij gives the upper estimate. At $p=1$ the order estimate recovers Morris–Ortega–Rué (S25).

**SP-43 and E1 remain open.** The draft also proves a ratio-one result on typical lengths under slower thinning, building on Pollard and OpenAI Codex (S26), and quantifies [Yang’s bounded-degree reduction, Proposition 5.3](https://tianchi-yang.github.io/papers/counting-sets-without-arithmetic-progressions.pdf). The unrestricted equivalent for $r_k(n)$ is still unknown. [Working paper](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/entropy_transfer/random-hosts.pdf) · [Theorems, tests and Lean scope](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/entropy_transfer/README.md) · [Source audit and related rounding result](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/seats/codex-sp42.md)

### 7.5 How much does a degree cap cost? (11 December 2026)

**SP-43 · paper-only.** Let $M_n(D)$ be the largest base-two log count of progression-free subsets in any induced host inside $[n]$ where each point lies in at most $D$ progressions. The [companion paper, Theorem 1](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/entropy_transfer/degree-transfer.pdf) sharpens the power in §7.4’s working paper from $-1/k+\varepsilon$ to $-1/(k-1)+\varepsilon$ in the error relative to $r_k(n)$. It builds on the qualitative reduction in Yang’s Proposition 5.3 (S58).

$$
0\le\log_2 I_k([n])-M_n(D)\ll_{k,\varepsilon} r_k(n)D^{-1/(k-1)+\varepsilon}.
$$

**Remaining question.** Must every set of size at least $(1+\eta)r_k(n)$ span a diverging number of progressions per point for each fixed $\eta>0$? Theorem 2 and Corollary 3 identify this condition with sharp random maxima and sharp random log counts at every fixed retention probability. It would imply sharp deterministic counting. The converse from deterministic counting alone is unproved.

A separate necessary test for triples optimizes $|B|-\log_2(8/7)e(B)$ over hosts of maximum degree at most five. A positive fractional excess over $r_3(n)$ along unbounded lengths would refute SP-43. No such sequence is established. [Finite proof and checks](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/entropy_transfer/README.md#sp-43-and-degree-caps) · [Lean charge lemma](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/entropy_transfer/Peeling.lean)

### 7.6 Sharp counting correction from vertex deletions (11 December 2026)

**Proof-checked · item 26, SP-43.** Let $m$ be the number of edges in a $k$-uniform hypergraph and $t$ the fewest vertices whose deletion leaves the surviving edges pairwise disjoint. Deleting a vertex discards all incident edges. For independent sampling at rational probability $0<q<1$, write $A=1-q^k$. Then $2t\le m$ and

$$
\Pr(\text{no edge survives})\ge A^{m-2t}\big(A^2+q^{2k-1}(1-q)\big)^t.
$$

Equality holds exactly for vertex-disjoint components consisting of single edges or two edges meeting in one vertex, with isolated vertices allowed. The first $k$ nonnegative integers together with their multiples by $2k$ attain the correction for every $k\ge3$. For triples the factor over the product estimate is $(50/49)^t$. The five integers 0, 1, 2, 6 and 12 have exactly 25 independent subsets.

The theorem sharpens a finite test in §7.5. It does not supply a sequence of hosts refuting sharp counting. [Paper](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/entropy_stability/sharp-avoidance.pdf) · [Standalone Lean proof](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/entropy_stability/SharpAvoidance.lean) · [Replay and scope](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/entropy_stability/README.md)

### 7.7 When saving a progression loses independent sets (12 December 2026)

**Proof-checked · item 26, SP-43.** For a triple host $B$ the corrected lower bound is $\Psi(B)=2^{|B|}(7/8)^m(50/49)^t$ with $t$ as in §7.6. Its maximizers have maximum degree at most five. Replacing at most six points while preserving size and saving at least one edge always increases the score. Seven is sharp even on two hosts where the bound is exact.

The true count can already fall after one replacement. Swap 10 for 9 in $\{1,2,3,4,6,7,8,10\}$. The progression count falls from nine to eight and the score rises, yet the number of independent subsets falls from 125 to 124. Both hosts have independence number five. The number of maximum sets falls from seven to four.

Using $d=r_3(n)$ progression-free block labels and spacing 19 in $[19n]$ gives count ratio $(125/124)^d$ and maximum-set ratio $(7/4)^d$. The inequality $19d\ge r_3(19n)$ puts the logarithmic loss on the extremal scale. This disproves the proposed local comparison for actual counts. Both the sharp interval count and Erdős #142 remain open.

[Paper](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/entropy_exchange/exchange.pdf) · [Lean proof](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/entropy_exchange/ExchangeBounds.lean) · [Proof scope and search](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/entropy_exchange/README.md) · [Items 8–28 audit](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/partition_law/coverage.md)

---

### Cap-set capacity, frontier 4a (11 December 2026)

**Computer-assisted, conditional on Lu’s filling inputs.** The [32-step construction](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/capacity32/README.md) gives a candidate $\Lambda > 2.22965686417$ for the exponential growth of caps in $\mathbb F_3^n$. The two score tests force incompatible totals of 64 against 63 and 98 against 99. The [paper](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/capacity32/paper.pdf) derives the spectral transfer and the [integer verifier](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/capacity32/verify_walk.py) starts at 2. The improvement over the decimal in S81 is 0.00000725827. The result depends on S62, especially Lemma 5.1 and Proposition 5.2. See C32B1 and C32F1. Priority is unverified and the interval problem remains open.

### Strict capacity for reducible sets

**Proof-checked, 12 December 2026.** For a nontrivial finite abelian group $H$ with injective doubling, let $\rho(H)$ be the supremum of the progression-free rates on its powers. Any non-midpoint reducible set of size $m$ in $H^d$, $d>0$, has $m^{1/d}<\rho(H)$. The reflection construction gives a reducible set of size $m^3+1$ in $H^{3d}$. Some actual progression-free power beats the original rate. The example over $\mathbb F_3$ rules out a universal square improvement. [Paper](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/strict_cube/Cube.pdf) · [Lean proof and checks](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/strict_cube/README.md) · [Question, Remark 7.4](https://arxiv.org/pdf/2611.40206v1#page=26). No new numerical cap-set record is inferred.

### Where the Behrend comparisons stand

See the [source-by-source comparison for issue 6](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/tower_update/README.md) and entries TWR6B1 through TWR6B5. Deldor14 supplies the two-state displacement geometry. Danil Pokulevskii reports a parameter refinement with growth at least 0.58050963. The [rational checks](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/tower_update/results.txt) verify the coefficient conversion to a base-two upper bound of 2.5053671906 for that input. The interval conclusion remains conditional on the spectral and geometric steps.

### Filling a missing fibre

For an abelian group of odd order $q>1$ let $M(d)$ be the largest size of a reducible set in its $d$th power. When $M(d)<q^a$ and $1≤a≤d$, the [projection theorem](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/fibre_growth/Fibres.pdf) gives $M(d+2e)≥M(d)M(e)^2+M(d-a)$ for any $e≥1$. In particular, for any reducible input of size $m<q^a$ the [formal construction](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/fibre_growth/Amplify.lean) gives $m^3+2^{d-a}$ points in triple dimension. The [same supplement](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/fibre_growth/README.md) proves the strict upper comparison for the augmented cube and verifies the interval plateau and spacing for words of unrelated periods.

### Finite witnesses for exact cutoffs

A [finite proof](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/finite_windows/Finite.pdf) now passes directly from near-saturation on sufficiently long prefixes to an exact periodic witness. The Lean theorems [limit_plateau and limit_spacing](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/finite_windows/Finite.lean) allow different words at different lengths.

### Two-scale restriction on exact interval matches

**Proof-checked finite inequalities, 12 December 2026.** Write $s_D=r_k(2D+1)-(2D+1)\beta_k(D)$ and $q=\lfloor k/2\rfloor$. For $1\le D<E\le2D$,

$$
 (1+q(2D+1))s_D+s_E\ge\frac{\beta_k(E)}{k-1}.
$$

If $s_D=0$ then $\beta_k(E)=\beta_k(D)$ and $s_E>0$. The [paper](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/period_transfer/PeriodTransfer.pdf) passes from the [finite periodic inequalities](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/period_transfer/README.md) to the optimal density. For triples this window is the full comparison length. Slow variation and Erdős #142 remain open.

## 8. The saturation dual and the hitting set

### 8.1 Saturation

**Power lower bounds for every interval (item 20, proof-checked).** Let $m$ be the size of a maximal $k$-term progression-free subset of an interval of length $N$. A missing point completes a progression. Keeping track of its position gives the following integer inequalities.

| Range | Lean 4.35.0 theorem | Lower exponent for $s_k(N)$ |
| --- | --- | --- |
| $k\ge4$ | $N^{12}\le2^{55}m^{23}$ | $12/23$ |
| $k=5$ | $N^{10}\le3^{10}2^{24}m^{19}$ | $10/19$ |
| $k\ge6$ | $N^4\le3^4 2^9 m^7$ | $4/7$ |

The written entropy proof gives smaller constants (paper-only). These exponents leave gaps to the constructions. The exact finite tables and the question about the maximum $r_k(N)$ are unchanged. [Paper](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/saturation_powers/Saturation.pdf) · [Lean proofs and replay](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/saturation_powers/README.md) · [Companion dossier](https://github.com/0thernes/erdos-142-frontier-dossier/tree/main/lab/saturation_powers)

**Lemma (proof-checked).** Let $A\subseteq[1,N]$ contain no $k$-term arithmetic progression with positive common difference, where $k\ge3$. Suppose $A$ is **saturated**, meaning that adjoining any missing site creates such a progression. Write $s=|A|$. Then
$$
 (k-2)(N-s)\le k\binom{s}{2}.
$$
For every $x\notin A$, choose one progression $P_x$ in $A\cup\{x\}$ containing $x$. Its other $k-1$ sites supply $\binom{k-1}{2}$ occupied pairs. For a fixed occupied pair $u<v$ and two positions $i<j$ in the ordered progression, the step must be $(v-u)/(j-i)$, and the start is then fixed. If that progression occurs among the chosen witnesses, it has exactly one site outside $A$, which determines $x$. A pair can therefore be counted at most $\binom{k}{2}$ times. Counting incidences and cancelling $(k-1)/2$ gives the inequality. For $k=4$ this gives $N\le s^2$.

Lean formalizes the choice of witnesses, the incidence injection and the cardinality bound. Its interval starts at zero. Translating every site by one preserves the step and gives the convention above. [Kernel proof and axiom checks](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lean/SaturationIncidence.lean)

**A second count (derived).** For $k\ge4$,
$$
 \left\lfloor (k-2)/2\right\rfloor (N-s)\le 2\binom{s}{2}.
$$
Let $x$ occupy position $i\in\{0,\ldots,k-1\}$ of its chosen progression, whose step is $d$. Use the pairs $\{x-td,x-2td\}$ to its left and $\{x+td,x+2td\}$ to its right, for positive $t$ with both sites in the progression. These pairs are distinct. Their number is $\lfloor i/2\rfloor+\lfloor(k-1-i)/2\rfloor\ge\lfloor(k-2)/2\rfloor$. An occupied pair $u<v$ can be used only for $x=2u-v$ or $x=2v-u$. Summation gives the second inequality, whose coefficient on $\binom{s}{2}$ after division is smaller than the first count's for $k\ge6$.

Both estimates concern the minimum size of a saturated set and give a square-root lower bound for fixed $k$. For triples, the ternary-digit set $C_t$ in an interval of length $N=3^t$ is saturated with $2^t=N^{\log_3 2}$ sites, while the maximum $r_3(N)$ has size $N^{1-o(1)}$. A greedy construction that stops at saturation can therefore be much smaller than a maximum set. The earlier per-pair claim fails already for $\{3,5\}\subseteq[1,7]$, whose triple completions are $1,4,7$. This example concerns a single pair. [Dated correction and finite replay](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/papers/suite/ERRATA-2026-12-01.md)

### 8.2 Hitting set

`τ_k(N) = N − r_k(N)` is the minimum number of deletions hitting every `k`-AP. An estimate `τ=(1+o(1))N` proves only the qualitative density theorem; the additive error in `τ` must be `o(r_k(N))` to recover a relative answer. The fractional relaxation `∑_{x∈P}x_x ≤ k−1`, `0≤x≤1`, has the constant feasible point `(k−1)/k`, so its optimum is linear while the integer optimum is sublinear. **The naive LP is useless**; strong upper certificates need constraints expressing interactions among different progressions (Lasserre/theta/higher hierarchies). This corrects the earlier "LP dual" lens: the integrality gap is not a small correction; it is the whole problem at the first level.

---

## 9. The no-go countermodel

The elementary properties of `r_k` are:
- monotonicity: `r_k(N) ≤ r_k(N+1) ≤ r_k(N)+1`;
- subadditivity: `r_k(M+N) ≤ r_k(M)+r_k(N)`;
- monotonicity in k: `r_k(N) ≤ r_{k+1}(N)`;
- dyadic density decrease: `F(j)=log(2^j/r_k(2^j))` is non-decreasing;
- the Behrend/Rankin upper bound `F(j) ≪ j^α`;
- almost multiplicativity from the padded product.

For the one-variable properties at fixed k, the [earlier construction](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/RESEARCH_ROUTES.md) uses
```
Φ(t) = a((1+t)^γ − 1) + b ∑_{i≥1} min(1, max(0, t − 2^i)),   0<γ<1, a,b>0, aγ+b<1,
U(n) = ⌈ n e^{−Φ(log n)} ⌉.
```
**P8 · proof-checked for a = b = 1/100 and γ = 1/2.** The [rounded sequence](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/angle28/Profile.lean) has unit-bounded increments, subadditivity, `U(m)U(n) ≤ 4 exp(1/50) U(mn)` and logarithmic deficit `√(1+log n)/100 + O(log(2+log n))`. The [cluster theorem](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/angle28/Dips.lean) proves that the log doubling loss has every subsequential limit in `[0, log(2)/100]` and no others. Equivalently the cluster set of `U(2n)/(2U(n))` is `[2^(−1/100), 1]`. It excludes all eventually positive relative formulas with vanishing log doubling loss. The unrounded expression itself is a relative formula in a language allowing the ramp sum.

**A local test · proof-checked.** Suppose f is positive on positive integers, `f(2n) ≤ 2f(n)`, and every rational growth rate below 2 is uniformly exceeded on some fixed dyadic block. Then `f(2n)/(2f(n)) → 1` if and only if `limsup f(n)f(4n)/f(2n)² ≤ 1`. The [integer proof](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/angle28/RampCriterion.lean) also derives the block assumption from a fixed-loss padded product and dyadic growth. The [paper](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/angle28/Doubling.pdf) proves sharpness within this family of tests. Whether the local inequality holds for the actual extremal function remains open here. [Checks and scope](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/angle28/README.md)

This is a first-class "illogical" finding: the problem's apparent elementary constraints are insufficient; the missing ingredient is **regularity of the extremal sequence across scales** (slow variation), not more inequalities.

---

## 10. The formal audit

### 10.1 The vacuity proof

`opus-dossier/lean/Opus142Vacuity.lean` copies the upstream definitions from `FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean` (commit b33be91) and proves:
```lean
theorem erdos_142_with_tautological_answer (k : ℕ) :
    (fun N => (r k N : ℝ)) ~[atTop] (fun N => (r k N : ℝ)) := IsEquivalent.refl

theorem erdos_142_exists_answer (k : ℕ) :
    ∃ f : ℕ → ℝ, (fun N => (r k N : ℝ)) ~[atTop] f := ⟨_, IsEquivalent.refl⟩

theorem erdos_142_isTheta_with_tautological_answer (k : ℕ) :
    (fun N => (r k N : ℝ)) =Θ[atTop] (fun N => (r k N : ℝ)) := Asymptotics.isTheta_refl _ _
```
The literal upstream statement is a **template**: replacing the `sorry`-valued `answer` by `r k` makes it a one-line theorem. The mathematical content lives in the informal convention that the answer must be an explicit formula; Lean does not encode it.

### 10.2 The bugs

- `erdos_142 (k : ℕ)` lacks `3 ≤ k`; k=0,1,2 are degenerate (`maxCard 0 N = N`; `IsAPOfLengthFree s 0` always true).
- `erdos_142.answer` is `sorry`; the theorem is satisfiable by `answer := r`.
- The division formulation uses an eventually nonzero denominator. For an eventually positive target, equivalence itself forces the candidate to be eventually positive.
- `erdos_142.variants.isTheta` lacks `3 ≤ k`; `variants.lower` uses `1 < k` while the main theorem uses none.
- The teorth `formal_status: unformalized` and `formalized: yes` are semantically distinct (proof vs statement) but visually contradictory; document the schema.

### 10.3 The #3 status conflict

The teorth database records #3 as `open (Lean)` with the note: "Linked as the formal proof of erdos_3 in formal-conjectures (#6898). Not yet digested by a human reader, so the informal status remains open." This is the epistemic regime: kernel-checked is not the same as human-digested. #142 should inherit the distinction: a formal proof of a weaker statement is not a solution.

### 10.4 The Lean fence audit (2026-12-01)

`scripts/lean_sorry_fence_audit.py` scans 33 Lean files. The **proved tier** is 22 files, 193 theorems, 0 sorries. The **fenced open/draft tier** is 7 files with 22 sorries. There are 0 axioms, 0 `admit`s, 0 `native_decide`s, and 0 fence violations. Every `sorry` is now inside a named fence; the proved tier is sorry-free. This replaces the earlier "18 uncounted Mathlib sorries" with a reproducible count and a fence list.

---

## 11. The 20 zones, updated

| # | Zone | New finding from this turn |
|---|---|---|
| 1 | Everything | The corrected frontier is 1/6, not 1/9; the D-flow is the missing scale. |
| 2 | Anything | The entropy bridge, the saturation dual, the bounded-difference model, the countermodel. |
| 3 | All | Three scales (N, D, k). The density has unequal iterated limits in N and k. |
| 4 | Nothing | The countermodel; the Salem–Spencer two-limit model; the naive LP linearity. |
| 5 | Opposite | Saturation; hitting set; `S_k` adjoint; `β_k(D)` dual. |
| 6 | Distorted | Bounded differences; short APs; finite-range; period jumps. |
| 7 | Weird | 56/177; 177-cycle; 96,847 states; period 19; ternary Cantor; half-extension game. |
| 8 | Unknown | Slow variation; large-D β; exceptional cutoffs and counting asymptotics. |
| 9 | Bizarre | RG in three scales; entropy/stat-mech; the 177-cycle as a "crystal". |
| 10 | Strange | 2026 sources include Raghavan, Pollard–Codex, Morris–Ortega–Rué and OpenAI. S28 was withdrawn. |
| 11 | Insane | No-limit; new mathematics; the problem retires; the AI solves it. |
| 12 | Psycho | AI-generated manuscripts; verification crisis; formal/informal split. |
| 13 | Creepy | Exact values; plateaus; ratios; hard pocket; tiny drops 2/3363. |
| 14 | Unusual | Interval of limit points for the normalized ternary-digit counting function, function fields, finite groups. |
| 15 | Uncanny Valley | Pre-asymptotic; Behrend normalized constant 2.45–10.97; small-N trap. |
| 16 | Nonsense | "1/9 frontier" outdated; "shape pinned down" too strong; "AI solved #142" false. |
| 17 | Illogical | Four targets; gauge; vacuity; countermodel; `3≤k` bug. |
| 18 | Irrational | Constants; beliefs; 2009 poll; prize; prediction market. |
| 19 | Unreasonable | 1/6 vs 1/2; method lock-in; 198 pages vs 1.1M lines; the cost of scale change. |
| 20 | Meta | Three fixed points; corecursive dedupe; the finite-range lattice as a dedupe case study. |

The full 80-lens index is in `ZONES.csv`; the 88 portals in `PORTALS.csv`; the findings in `FINDINGS.tsv` (the generator `scripts/gen_tables.py` prints the live row counts).

---

## 12. The findings register (summary)

The full register is `FINDINGS.tsv` (100+ rows, all classes). The new findings of this turn:

- **B26 [error]** The prior dossier's 1/9 frontier is outdated; Raghavan's 1/6 is the unconditional exponent.
- **B27 [gap]** [P9](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/p9/README.md) proposes an explicit constant at Raghavan’s scale. The analytic argument needs review. S28 was withdrawn.
- **B28 [conflict]** OpenAI paper's all-k claim vs Lean's weaker bound; the k=3 exponent is not improved by the paper.
- **D01 [gap]** `β_k(D)` is computed only for D≤13 (k=3), D≤6 (k=4), D≤5 (k=5); the large-D decay is unknown.
- **D02 [weird]** `β_3(12)=56/177`; the 177-cycle is unique; the period-19 reoptimisation; the 2/3363 drop.
- **D03 [gap, fixed]** The older interval `8/27 ≤ α ≤ 875/2774` is preserved. Neon’s all-edges calculation gives the exact plateau `β_3(D)=8/27` for `19≤D≤26`. [Independent replay](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/neon_plateau_replay/README.md)
- **D04 [insight]** The 54/202 lattice: 13 minimal sufficient families, 19 maximal insufficient; same density, different constraints.
- **D05 [gap]** Slow variation of β or δ is open; it is the cleanest route to the asymptotic.
- **L01 [weird]** 9/50 half-extension cases rule out every optimal left half; local maxima are not sufficient.
- **L02 [weird]** The ternary Cantor `C_t` is saturated but exponentially smaller than the maximum; the classical construction is a local trap.
- **L03 [insight]** The AP-free problem has non-optimal substructure; recursive search needs boundary descriptions.
- **E01 [gap]** `log I_k(N) = Θ(r_k(N))` all-N is known; the sharp ratio is only log-density-one; the all-N asymptotic is open.
- **E02 [weird]** The Salem–Spencer counting model has limit-point set the interval `[1, 1.5486]`; 1 and 1.2915 are two of its points; no constant C.
- **H01 [gap]** The naive LP relaxation is linear; strong upper certificates need interaction constraints.
- **H02 [insight]** `τ=N−r`; the additive error in τ must be `o(r)`, not `o(N)`.
- **N01 [no-go]** The elementary properties listed in §9 allow persistent doubling losses even with an accurate leading deficit. They cannot force a relative formula with vanishing doubling loss.
- **F01 [bug]** The Lean `erdos_142` lacks `3≤k`; `answer := r` makes it `IsEquivalent.refl` (formalized in `Opus142Vacuity.lean`).
- **F02 [hole, historical]** The denominator condition belongs to the ratio formulation. See [the formal audit](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/seats/astra-formula-audit.md).
- **F03 [issue]** The teorth `formal_status` vs `formalized` schema is ambiguous; #3 is `open (Lean)` with a human-digestion caveat.
- **M01 [myth]** "The shape is pinned down" is too strong; the window allows no exponent limit.
- **M02 [myth]** "AI solved #142" is false; the OpenAI result is #3, paper-only, and weaker in Lean.

---

## 13. Programs and signposts

| # | Program | First experiment | Success | Cost | VOI |
|---|---|---|---|---|---|
| P1 | D-flow decay | compute β_3(D) for D=14..20; fit log(1/β) vs (log D)^{1/2} | a clean exponent | M | H |
| P2 | Slow variation | test β(⌊cD⌋)/β(D) on the computed table; search for persistent dips | c→1 or a counterexample | L | H |
| P3 | Exceptional cutoffs | enumerate bad D at small scale; model the log-density-zero set | a proof or a construction | M | H |
| P4 | Half-extension game | extend the exhaustive table to more k,m; classify obstructions | a structural theorem | M | M |
| P5 | Entropy bridge | compute I_3(N) for N≤30; fit log I/r; test the ratio | all-N ratio or a gap | M | H |
| P6 | Saturation dual | compute the smallest saturated set for N≤100; compare to r_k | a new lower/upper bound | L | M |
| P7 | LP/hierarchy | Lasserre level 1–3 for N≤30; integrality gap | a new upper bound | M | M |
| P8 | Countermodel | [Square-root instance and three-scale criterion](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/angle28/README.md) proof-checked | test the local inequality for actual extremizers | L | M |
| P9 | [Three-term audit](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/p9/README.md) | review the explicit constant and formalize the analytic steps | partial | M | H |
| P10 | Formal fix | patch `3≤k`, nonzero, formula class; submit | accepted fix | L | H |
| P11 | O-C1 staircase | constants k=3..16; data collapse | support/refute | M | H |
| P12 | Constant search | optimize EHPS/digit systems | audit the two-state integer transfer in [issue 6](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/behrend_issue6_exact/README.md) | M | M |
| P13 | Belief market | 2009 poll replication; seats; Brier | calibration | L | M |
| P14 | Dedupe | finite-range lattice + the findings register (live count printed by `scripts/gen_tables.py`) | stable graph | M | H |
| P15 | Source spine | 100 sources; dates; tiers | living survey | L | H |

**Signposts.** A new upper bound with exponent >1/6; a construction with constant <2.220 (met: 555tery 2.219010, kernel-checked; Elsholtz–Roth <2.17035, reported); independent review of the two-state natural-log claim below 2.085856; a proof of slow variation; a persistent dip in β; an all-N entropy ratio; a no-limit theorem; a formal fix accepted; removal of the log-log loss by a verified proof; a new k=3 lower bound.

---

## 14. Self-model and corecursive dedupe

### 14.1 Three fixed points

1. **Truth:** the asymptotic formula.
2. **Method:** the current lower endpoint 1/6 for the defect-exponent window, supplied by an upper bound on set size. A future proof can change the endpoint.
3. **Collaboration:** the fixed point of the multi-model claim graph.

The atlas maps the differences. The D-flow is the bridge between truth and method: it is computable, exact, and (conjecturally) slowly varying. The entropy bridge is the second bridge. The local-maxima game is the obstruction to naive recursion. The countermodel is the obstruction to naive inference.

### 14.2 The finite-range lattice as a dedupe case study

The 54/202 lattice is a **dedupe test**:
- 54 subsets of `{1..8}` force density 4/9; 202 admit higher density.
- 13 inclusion-minimal sufficient families; 19 inclusion-maximal insufficient families.
- The two four-step sufficient families `{1,2,3,4}` and `{2,4,6,8}` are dilates; they have the same density but different constraint sets.
- A dedupe that merges on the **number** 4/9 erases the difference; a dedupe that merges on the **witness + validity range** preserves it.
- The rule: merge claims only after matching host group, length regime, forbidden steps, normalization, error guarantee, and witness/proof dependencies.
This is the concrete implementation of the "keep all gaps" rule: same value, different constraints, different witnesses.

### 14.3 The self-audit

The coverage matrix (zones × sources) is the self-portrait. The empty cells are the unknown unknowns. The meta-claim "this atlas is complete relative to the source set" is itself a claim; its falsification is a missing zone/source. The current empty cells: large-D β beyond the certified plateau; the all-N entropy ratio; independent review of the P9 constant and a sixth-root bound for lengths 4 through 64; the no-limit theorem.

---

## 15. Source spine (selected)

- erdosproblems.com/142, /3, /140, /139; teorth `data/problems.yaml`; Formal Conjectures `142.lean`; OEIS A003002–A003005.
- Raghavan, arXiv 2603.27045v3 (May 2026), Theorem 1.4: `exp(−c(log N/log log N)^{1/6})`.
- Bloom–Sisask, arXiv 2309.02353: 1/9 (superseded for k=3; arXiv note, no journal record found, GR187).
- Kelley–Meka, arXiv 2302.05537: 1/12.
- Leng–Sah–Sawhney, arXiv 2402.17995: `(log log N)^{c_k}`.
- Green–Tao 2017: k=4 `N/(log N)^c`.
- EHPS, arXiv 2406.12290: constant 2√(log₂(24/7)).
- Elsholtz–Roth, arXiv 2611.40206v1 (submitted 2026-11-30; reported): constant `< 2.60685` (base 2), `< 2.17035` (natural); `(Z/mZ)^n` constant `c = 0.554993`.
- Tianchi Yang, arXiv 2611.39808v1 (submitted 2026-11-29; reported, outlined application): `a_k(n) = 2^{(1+o(1)) r_k(n)}` along a set of logarithmic density one.
- Hunter, arXiv 2401.16106; O'Bryant, arXiv 0811.3057.
- Raff–Zeilberger, arXiv 0907.2831; addendum 2024; `finite_range.py`; `constraint_cores.py`; the 56/177 witness.
- Morris–Ortega–Rué, arXiv 2607.17746; Pollard–Codex, projectdiderot 4d2b4f71; Balogh–Liu–Sharifzadeh, arXiv 1605.03172.
- Kıral, Zenodo 24643030, withdrawn 2026-12-02. See [S28](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/SOURCES.md) for the tombstone.
- OpenAI, Quasipolynomial Bounds (2026-09-23); Lean docs 159; erdosproblemaday/day/3.
- Elsholtz–Ruzsa–Wurzinger, Acta Arith. 2025; J. M. Pollard 1974; Dahia arXiv 2610.18859; Korsky arXiv 2606.01780.
- `SCALE_COMPARISON.md`, `RESEARCH_ROUTES.md`, `FRONTIER.md`, `ERDOS_142.md`, `opus-dossier/lean/Opus142Vacuity.lean`, `opus-dossier/lab/lab_results.json`.

---

## 16. What would change our mind

- The checked 555tery construction improves the admissible coefficient to `2√ln(250/73)`. The Elsholtz–Roth preprint (reported, 2026-12-01) lowers it to `C√ln 2 < 2.17035`. The optimal coefficient is open.
- A cutoff exponent in `[1/6,1/2)` would rule out the exponent in T1. The log-power T2 for triples has already been refuted.
- A persistent dip in `β(2D)/β(D)` → slow variation fails; T4 gains.
- An all-N entropy ratio → the counting bridge gives a new route.
- A nonconvergence theorem rules out only those formula classes that require the missing limit. See T5.
- A formal proof of the 1/2 exponent → the truth is Behrend-optimal; the method's 1/6 is not the truth.
- A proof removing only the log-log loss would strengthen the estimate while leaving the defect-exponent window unchanged.
- A construction with coefficient below `2√ln(250/73)` would improve the documented constant further. *Met 2026-12-01 by the Elsholtz–Roth preprint (reported); see the [two-state replay](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/behrend_issue6_exact/README.md) for a later claim and the remaining proof obligations.*
- A `3≤k` fix accepted in Formal Conjectures → the formal statement becomes meaningful.
- A human-readable proof of the OpenAI paper → the k≥4 upper bound becomes trusted.

---

*The atlas is not the answer. It is the map of the answer's absence. The three flows are the terrain; the gaps are the ink.*

---

# Appendix A — Hypotheses (T1–T5, O-C1, D1/D2, E1, S1, N1/N2)

<a name="atlas-appendix-a"></a>

Every hypothesis has: statement, evidence, falsification, status, label. Status is open unless stated. The five candidate truths T1–T5 are the macro-hypotheses; O-C1, D1/D2, E1, S1, N1/N2 are the local ones.

---

## T1 — Behrend-optimal (the folklore)

**Statement.** For every k≥3, `r_k(N) = N exp(−(c_k+o(1))(log N)^{1/⌈log₂ k⌉})`; for k=3, exponent 1/2; `c_3 ≤ 2√ln(250/73)` under the leading-constant hypothesis. [Replayed construction](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/seats/astra-constant-replay.md) *Update 2026-12-01:* the Elsholtz–Roth preprint arXiv:2611.40206v1 (reported, not replayed) gives `c_3 ≤ C√ln 2 < 2.17035` (BOUND_ZOO ERB01).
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

**Statement.** Any formal search for an explicit equivalent needs a noncircular convention. [Roadmap 28, §5](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/angle28/Doubling.pdf) proposes a restricted benchmark for the log deficit using finite rational combinations of sublinear powers of log length and the iterated logarithm.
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
**Independent check.** [Roadmap 28, §4](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/angle28/Doubling.pdf) gives a separate concave profile with full doubling and density tending to zero. Its normalized deficit has subsequential limits 5/600 and 7/600. The original P8 model already has a leading constant. **Label.** paper-only.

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

**Equivalent tests · proof-checked.** The [triangular weight criterion](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/triangle_criterion/README.md) reduces the interval version to one weighted extremum at each length. The finite inverse detects a doubling loss on an explicit grid. The scalar summatory condition has a classical Karamata interpretation.

**Statement.** `β_k(⌊cD⌋)/β_k(D) → 1` for every fixed c>0 (or the same for `δ`).
**Evidence.** The scale comparison theorem; the sandwich; the log-density-one result; the finite-range table is too short to test.
**Falsification.** A persistent dip: `β(2D)/β(D) ≤ 1−ε` along an infinite sequence.
**Status.** Open. **Label.** Conjecture (ours). If D1+D2 hold, the scale comparison gives O-C1.

## E1 — Entropy bridge

**Equivalent tests · proof-checked.** The [independent-row board estimate](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/triangle_criterion/Board.lean) is equivalent to E1 together with interval doubling. The estimate remains open.

**Statement.** `log_2 I_k(N) = (1+o(1)) r_k(N)` for all N (or all large N).
**Evidence.** Morris–Ortega–Rué: Θ all N; ratio 1+o(1) on an infinite sequence for k≥5; Pollard–Codex: ratio 1 on a log-density-one set. Tianchi Yang, arXiv 2611.39808v1 Thm 5.2 (reported; an outlined application, not a full proof): `a_k(n) = 2^{(1+o(1)) r_k(n)}` for every fixed k≥3 along a set of logarithmic density one chosen independently of k (BOUND_ZOO YAB01). The finite ratio `log₂ I_3/r_3 ∈ [1.60,1.78]` at N=20..32 (B045) is far from 1; the asymptotic statements do not predict the finite range.
**Falsification.** A sequence of N with `log I/r` bounded away from 1; a counting lower bound that separates.
**Status.** Open at the sharp all-N level. **Label.** Conjecture (ours for the sharp all-N; the Θ is verified).

## S1 — Saturation scale

**Statement.** For triples the minimum cardinality of an inclusion-maximal progression-free subset of an N-site interval is $s_3(N)=N^{1/2+o(1)}$.

**Status.** Resolved at the level of the exponent. The earlier open label was stale. The all-length bounds $2N\le 3s_3(N)^2$ and $s_3(N)^2\le 4N$ already give $s_3(N)=\Theta(\sqrt N)$. The sharp asymptotic constant remains a separate question.

**Evidence.** [SaturationAsymptotics.lean](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/neon4-dossier/lean/Neon4Erdos142/SaturationAsymptotics.lean), [sharper upper estimates](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lean/SharpIntervalSaturation.lean), GR122, GR185 and CD26B4. These bounds concern minimum maximal sets. Erdős #142 concerns maximum sets.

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

---

# Appendix B — Programs and value of information

<a name="atlas-appendix-b"></a>

Fifteen programs. Each has a question, a first experiment, a success criterion, a failure mode, a cost (S/M/L), and a value-of-information (VOI: H/M/L). The ordering is by VOI, not by ease.

---

## P1 — The D-flow decay (VOI H, cost M)

**Question.** Does `log(1/β_k(D))` grow like `(log D)^{1/⌈log₂ k⌉}`?
**Finite experiment (updated v0.20.0).** Exact values now reach cutoff **84** for triples ($\beta_3(52\text{--}64)=14/65$, $\beta_3(65\text{--}68)=14/69$, $\beta_3(69\text{--}84)=1/5$; `Cutoff52Plateau.lean`, `Cutoff65Plateau.lean`, `Cutoff69Plateau.lean`), **34** for 4-APs ($\beta_4(27\text{--}34)=2/5$), **24** for 5-APs ($5/9\le\beta_5(25\text{--}26)\le 3/5$), and **10** for 6-APs ($13/20\le\beta_6(11)\le 15/23$; **117 additional exact entries** beyond Raff–Zeilberger 2009). The recorded fits compare candidate powers on an initial segment; repeated values on a plateau contribute no independent evidence for an asymptotic exponent. [Exact ladder and fits](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/BETA_DECAY.md) · [Frontier addendum](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/papers/suite/FRONTIER-ADDENDUM.md)
**Success criterion.** An eventual estimate with quantified error would distinguish candidate exponents. Finite residuals measure agreement only on the fitted cutoffs.
**Failure.** The table grows too fast (state explosion) or the fit is unstable; record the obstruction.
**Dependencies.** `erdos142-codex-computation/finite_range.py`; a faster max-plus/cycle-mean implementation; memory.
**Connection to #142.** The scale comparison relates the cutoff density to interval density on typical scales. A leading estimate for the logarithmic defect can still leave a multiplicative error in the extremal size. [Comparison and exceptional scales](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/SCALE_COMPARISON.md)

## P2 — Slow variation (VOI H, cost L)

**Experiment completed for triples.** The cutoff-doubling table has 42 exact ratios and three certified intervals. At 26 the ratio falls to 189/260. At 43 it drops by between 1/30 and 2/35. The dilation criterion and uniform bound on the number of large drops leave the possibility of isolated drops at unbounded cutoffs open. [Rational data](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/BETA_DECAY.md) · [Proofs](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/seats/astra-cutoff-doubling.md)

**Question.** Is `β_k(⌊cD⌋)/β_k(D) → 1`?
**Test.** Compare the ratios at exact cutoffs and bound the remaining ratios with certified endpoints. An isolated dip can refute monotonicity of this ratio sequence. To refute convergence to 1 requires dips bounded away from 1 along an unbounded subsequence.
**Success criterion.** Prove convergence or exhibit such a subsequence.
**Failure.** The table is too short; the question stays open.
**Dependencies.** P1.
**What D2 would prove.** Fix $k\ge3$ and let $D_n=\lfloor(n-1)/(k-1)\rfloor$. Slow variation would give $r_k(n)/n\sim\beta_k(D_n)$ along all lengths. Using this transfer for #142 still requires an explicit asymptotic equivalent for the cutoff density. [Pointwise transfer](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/SCALE_COMPARISON.md)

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

**Proof-checked for every interval length.** Let an inclusion-maximal set avoiding progressions of length $k\ge4$ have $s$ sites in an interval of length $N$. Then $N\le s^2$, and odd $s$ satisfies $N\le s(s-1)+1$. In particular, for $N\ge22$ the set has at least six sites. The order of growth of the minimum four-term size remains open here. [Proof, parity argument and independent enumeration](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/saturation_endpoints/README.md)

**Exact sizes for triples.** Two exhaustive programs agree on every size and multiplicity of an inclusion-maximal set for each interval of length 1 through 40. Within this range, every size between the minimum and the maximum occurs. [Full table and reproduction](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/tsotchke_fit/saturation.md)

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
**11 December 2026 · proof-checked.** [Angle 28](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/angle28/README.md) proves the square-root instance and identifies the exact one-sided test under uniform growth. The remaining step is to prove or refute the local bound for actual extremizers.
**First experiment.** Formalize the construction; test monotonicity, subadditivity, almost multiplicativity, the leading deficit; identify the minimal extra property that rules it out.
**Success.** A no-go theorem for a class of proofs.
**Failure.** The countermodel is too artificial; the extra property is not known for `r_k`.
**Dependencies.** `RESEARCH_ROUTES.md`.
**Why.** It explains why the elementary properties are insufficient and what the missing ingredient is.

## P9 — Three-term upper bounds and higher lengths

**Status on 11 December 2026.** [Roadmap 24](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/p9/README.md) records a finite counterexample to the unbalanced convolution in Raghavan v3, Theorem 4.9, and a paper-only repair using differences. The [draft](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/p9/P9.pdf) tracks a candidate coefficient of $2^{-22}$ for $n\ge16$. S28 is retracted.

**Next checks.** Review the sampling, spectrum and variable-gain iteration independently. Formalize the passage from the numerical budgets to an actual progression count. For higher lengths, [test the width costs](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/p9/HigherLengths.md) before drawing conclusions about exponents. Rankin rules out a blanket sixth-root saving for lengths at least 65.

## P10 — Formal fix (VOI H, cost L)

**Question.** Can the Formal Conjectures statement be made meaningful?
**First experiment.** Patch `3 ≤ k`, the nonzero condition, and a formula-class placeholder; submit; measure acceptance.
**Success.** An accepted fix; a meaningful formal statement.
**Failure.** The maintainers reject the formula-class convention; the template stays.
**Dependencies.** `Opus142Vacuity.lean`; the upstream repo.
**Why.** The current statement is a template; the fix is cheap and high-value.

## P11 — O-C1 staircase (VOI H, cost M)

**Question.** Do the construction constants follow the `1/⌈log₂ k⌉` staircase?
**Experiment.** [Executed for k=3..16](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/p11_staircase/README.md) on explicit digit lower bounds with a separate finite control. Compare both per-k and common-per-step fits on held-out data. The construction inherits its staircase from the recursion.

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

---

# Appendix C — Cross-model register and the state-space identity

<a name="atlas-appendix-c"></a>

The sibling dossiers produced by the other model seats, with the dedupe status of each headline item. This is the working instance of `DEDUPE.md`: same object, independent implementations, merged only where the continuation matches.

| Sibling | What it is | Date |
|---|---|---|
| `erdos142-opus-computation/` | Opus computational-experiments track | 2026-11-29 |
| `erdos142-opus-computation/cross_model_audit/` | independent audit of the codex certificates (by a third agent) | 2026-11-29 |
| `neon4-dossier/` | Neon 4 conceptual-blockbusting dossier (Python + zero-Mathlib Lean 4.35) | 2026-11-29 |
| `mcode-lab/` | MiniMax-style lab: frontier classification + white paper | 2026-11-29 |
| `period19.py` (root) | period-p density check at step cutoff 19 (copy of the audit script) | 2026-11-29 |

---

## R1 — Exact values (Opus)

| Item | Sibling claim | Canonical status | Dedupe |
|---|---|---|---|
| `r_3(N)` exact to **N=152** (C bitset branch-and-bound, OpenMP; N=149 hardest, 101 s) | `results/k3_exact_raw.csv` | canonical table stays OEIS-to-211; Opus extends to 152 with witness re-checks in C and Python | **consistent** — no discrepancy with OEIS reported; keep both, cite `exact_values.csv` |
| `r_4` to N=109, `r_5` to N=107 | same pipeline | same | consistent |
| Max-set counts = OEIS **A262347** to N=108 | `k3_maxsets.csv` | new register: the number of *maximum* 3-AP-free sets (non-uniqueness data) | **new** — not in canonical tables; add as a linked sequence |
| Inductive fits of `L(N)=ln(N/r)`, out-of-sample tests | `inductive_fits.json` | matches canonical `defect` analysis | consistent |
| Uncanny bounds at N=10^10..10^10000 (mpmath) | `uncanny_bounds.json` | complements canonical `pre` table | consistent |

## R2 — Independent audit of the codex certificates (cross_model_audit)

| Item | Sibling claim | Canonical status | Dedupe |
|---|---|---|---|
| All 24 finite-range certificates re-verified independently | `results_*_independent.json` | canonical `finite_range.py verify` = 24/24 | **consistent** — two implementations, same densities |
| 54/202 lattice re-verified | `results_constraint_cores_independent.json` | canonical 54/202 | consistent |
| Half-extension re-run | `results_half_extension_independent.json` | canonical 50/50 | consistent |
| **D=19 period check**: no periodic word of period ≤ 68 beats **8/27**; 8/27 attained at period 27 | `results_period_check_D19.json`, `period19.py` | canonical says `8/27 ≤ α_{3,19} ≤ 875/2774` | **new** — strengthens the D=19 lower bound to an explicit periodic witness; the exact value stays open |
| Doubling defects, OEIS cross-check, prefix brute-force, uniqueness | `results_*.json` | consistent with canonical E3/E4 and the 56/177 uniqueness | consistent |

## R3 — Neon 4 dossier

| Item | Sibling claim | Canonical status | Dedupe |
|---|---|---|---|
| **I₃(N) for N≤24** (partition function Z_N(1), exact) | `probe_spinglass_fourier_games.json` P2A | canonical lab now extends to N=32 via DFS | **merged** — canonical `entropy.json` matches Neon4 at N≤24 exactly (`neon4_match: true`) |
| **I₃(N) extended to N=46/52** (`entropy_I3_1_46/52.jsonl`) | later Neon4 run | canonical DFS covers N≤32 | **triple-verified** — Neon4's extended table matches the canonical DFS on all 32 overlapping values, 0 mismatches |
| **State-space identity** (implicit in their counts) | their I₃ table equals the codex automaton vertex counts | canonical now states and proves $\lvert\operatorname{states}(\beta_3(D))\rvert=I_3(2D)$, verified D=1..16 by two implementations | **discovered by dedupe** — see below |
| Sprague–Grundy nimbers of the 3-AP-free game, N≤21; maker–breaker; online greedy matches r₃ to N=136 | P2D | new lens (game theory) | **new** — add as portal/game finding |
| Lee–Yang zeros of Z_N(z); spin-glass shattering (1-swap/2-swap), overlap-gap property at N=15,27 | P2A/P2B | new lens (statistical mechanics) | **new** |
| LP dual hierarchy **non-monotonic** at N=40; saturation s₃(N) vs cyclic sawtooth | `probe_opposite_duals` | canonical H01/M27 | **consistent, extends** — the non-monotonicity is a new data point against naive LP bounds |
| Exact integer Behrend horizon: d=11, m=14 → 9,194,279,765 > 2^33 at N=27^11 | `probe_behrend_horizon` | canonical §5 constants | consistent |
| Zero-Mathlib Lean 4.35 suite (`Core`, `Saturation`, `FormalAudit`, `Reductions`, `ExactWitnesses`) + `VerifyAxioms` + negative tamper test | `neon4-dossier/lean/` | complements canonical `FORMALIZATION.md` | consistent |
| 41-finding R7 audit incl. its own caught defects | `AUDIT_LEDGER_R7.md` | to be merged into `FINDINGS.tsv` | **pending merge** (P14) |

## R4 — mcode-lab

| Item | Sibling claim | Canonical status | Dedupe |
|---|---|---|---|
| Forbidden-family table for all 256 subsets of {1..8}, witnesses + certificates | `results/frontier.json` | canonical 54/202 (codex) | **consistent** — two implementations, same boundary |
| Frontier classification + `WHITE_PAPER_Erdos142.md` | `mcode-lab` | to be merged | **pending merge** (P14) |

## R5 — The state-space identity (new, from dedupe)

**Statement.** For k=3, the reachable state set of the bounded-difference automaton at cutoff D has exactly `I_3(2D)` elements — the number of 3-AP-free subsets of `[2D]`.

**Proof sketch.**
(⇒) A reachable window (the last 2D bits of a legal infinite word) contains no 3-AP of difference ≤ D: any 3-AP inside the window was completed when its largest element was appended, with the other two already present — contradicting legality. (Every 3-AP inside `[2D]` has difference ≤ D−1 < D, so it is inside the forbidden range.)
(⇐) Any 3-AP-free subset of `[2D]` is reachable: build it left to right; when appending position n ≤ 2D, every new 3-AP ends at n and has difference ≤ (n−1)/2 < D, hence ≤ D; the prefix is 3-AP-free by induction, so the append is legal. ∎

**Verification.** Three independent implementations agree:
- automaton states (codex `finite_range.py`, verified 24/24): 4, 13, 40, 106, 278, 705, 1760, 4151, 9526, 20944, 45589, 96847, 204380, 425859, 880288, 1794256;
- DFS counts of 3-AP-free subsets (canonical `lab/entropy_count.py`, matched against Neon4 for N≤24): identical at 2D = 2,4,…,32;
- Neon4's partition-function table (N≤24, later extended to N=52 in `entropy_I3_1_46/52.jsonl`): identical on all 32 overlapping values with the canonical DFS, 0 mismatches.

This is corecursive deduplication in action: three seats computed the same sequence under different descriptions, and the merge *discovered* the identity.

**Consequence.** The state explosion of the D-flow **is** the entropy growth: `|states(D)| = I_3(2D) ≈ exp(Θ(r_3(2D)))` (Morris–Ortega–Rué). The computational cost of the finite-range certificates is therefore governed by the counting function — a precise bridge between the entropy results and the D-flow program (P1/P4).

**Corollary (cost forecast).** Extending the exact β table by one more D multiplies the state space by ~1.44 (the observed per-N growth of I₃). D=17..20 will need ~3.6M–10M states — feasible with a compiled max-plus implementation, infeasible in pure Python beyond ~D=18.

## R6 — Merge actions (P14)

1. Merge the Neon4 41-finding audit and the mcode white-paper claims into `FINDINGS.tsv` (dedupe by the six-key rule).
2. Add A262347 (max-set counts) and the Sprague–Grundy/maker–breaker results as new portals.
3. Add the D=19 periodic witness (8/27, period 27, no better word up to period 68) to `BOUND_ZOO.csv`.
4. Keep the three canonical lanes separate: canonical (this repo), sibling dossiers (evidence), and the merge log.

---

# Appendix D — Formalisation audit and the P10 Lean artifact

<a name="atlas-appendix-d"></a>

The atlas uses Lean both to audit the formulation of Erdős #142 and to prove auxiliary results. The following statements have different mathematical inputs. Each link leads to the declaration with its complete hypotheses.

| Lean declaration | Mathematical content | Evidence supplied separately |
|---|---|---|
| `G2SequentialCounter.g2_model_iff` | For $k\ge2$ and $1\le t\le n$, an input extends to a model of the typed G2 clauses exactly when its selected sites form a $k$-AP-free subset of size at least $t$. | The finite replay numbers auxiliary cells, compares every counter row and reproduces all 312 historical DIMACS hashes. A general proof covering numbering, byte serialization and parsing remains open. [Lean theorem](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lean/G2SequentialCounter.lean) · [Executable comparison](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/astra_audit/check_lean_clauses.py) |
| `CutoffWindow.density_sandwich` and `window_threshold` (in `Erdos142Patched`) | A padded extremizer gives a lower density bound. Every window of at most $(k-1)(D+1)$ sites gives an upper bound. The next window admits a progression with step $D+1$. | The sandwich assumes a rational density satisfying the atlas specification. Lean checks both inequalities and the sharp window criterion for arbitrary $k\ge2$. [Proof and scope](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lean/CutoffWindow.md) |
| `Erdos142Patched.r_is_interval_maximum` | For every $N$ and $k\ge1$, an admissible subset of $[0,N)$ has exactly $r(k,N)$ sites, and every admissible subset has at most that many. | Both directions follow from the recursion in the patched model. [Maximum proof](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lean/IntervalMaximum.lean) · [Axiom audit](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/out/lean_axioms.log) |
| `CosetCounterexample.heisenberg_four_counterexample`, `heisenberg_counterexample` and `seven_bad_and_good` | In the order-64 Heisenberg group, explicit four- and five-term progressions satisfy the corresponding cardinality bound on every cyclic coset. In the cyclic group of order seven, two three-element sets passing the same bounds differ in whether they contain a triple. | Lean checks the cyclic capacities, the witnesses and the inequalities over all starts and increments. [Formal counterexamples](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/astra_heisenberg/CosetCounterexample.lean) · [Independent enumeration](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/astra_heisenberg/coset_cuts.py) |
| `SparseSteps.OneThree.maximum_formula` | For triples with prescribed steps 1 and 3, the exact maximum at length $n$ is $\lceil 4n/7\rceil$ except at $n=5$, where it is 4. | The finite upper and lower bounds are both proved. [Theorem](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/sparse_formal/OneThreeDensity.lean) |
| `HeisenbergFive.support_multiplicity` | Each of the 512 five-point supports has exactly two ordered listings. | The kernel also checks completeness and injectivity of the enumeration. [Classification](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/astra_heisenberg/FiveTermIncrements.lean) |
| `CosetRelaxation.affine_four_and_five` | In the affine space over the field of five elements in dimension three, every line has at most three occupied sites exactly when the set avoids four-term progressions. The corresponding cap for five terms is four. | The assertion quantifies over every subset and every nonzero direction. [Affine proof](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/astra_heisenberg/CosetRelaxation.lean) |
| `Comb042.return_locality` | For each even time $2r$, agreement of the two defect maps on $[-r,r]$ suffices for equality of the return numerators. | At four steps the boundary site 2 can change the return probability. [Locality and boundary check](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/comb042_replay/ReturnCone.lean) |
| `HeisenbergFive.heisenberg_maximum` and `abelian_maximum` | On 64 sites, the maxima avoiding five distinct right-progression terms are 48 for the Heisenberg law and 64 for coordinatewise addition modulo four. The theorems quantify over all Boolean supports. | Both the upper bounds and the attaining supports are checked in Lean. [Source](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/astra_heisenberg/FiveTerm.lean) · [Axiom output](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/astra_heisenberg/five-term-axioms.txt) |
| `CyclicDensity.sharp_over_all_periods` | Among all cyclically triple-free sets of period at least 13, density is at most 6/19 and a six-site word of period 19 attains it. Every nonzero residue step is forbidden. | The Lean theorem assumes two all-length interval inequalities. The Python certificate replay supplies the cutoff-12 and cutoff-13 inequalities used here. [Lean theorem](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/atlas_review_20261130/CyclicDensity.lean) · [Certificate verifier](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/erdos142-codex-computation/finite_range.py) |
| `Comb042.checkedWalk`, `uniqueMaxReturn`, `secondMomentRank`, and `participationRank` | Lean recomputes all five observables for every row of the deposited table. The ternary support ranks first by decreasing return, thirteenth by increasing raw spatial second moment, and sixteenth by increasing participation. | Two independent exhaustive enumeration programs establish that the 20 rows cover every maximum support. [Lean recurrence and ranks](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/comb042_replay/WalkRankings.lean) · [Enumeration and dynamics](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/comb042_replay/README.md) |
| `SAHierarchyBlindness.sa2Feasible_blocks_absurd`, `sa2Full_symmetric_opt_6_over_13`, and `sa_general_level_blindness` | Proves Erratum `E34` (`SA2DualSoundness.SA2Feasible` admits $4N/7$, rendering `CertifiedSA2Blocks SA2Upper → False`), proves exact symmetric round-2 optimum $6/13$ (`[propext, Quot.sound]` only), and proves $\mathrm{SA}_t(H_k(N)) \ge \frac{k-1}{t+k}N$ for all $k\ge 3, t\ge 0, N\ge 1$ via `kSubsets` hypergeometric local distributions. | 5-kernel / 6-run verified in Lean 4.35.0 (zero Mathlib, zero `sorry`). [Source](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lean/SAHierarchyBlindness.lean) · [5-kernel audit](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/zig_dflow_frontier/six_kernel_chain_audit.txt) |
| `Exponent4GroupBound.exponent4_abelian_upper`, `exact_Z4xZ4xZ4`, and `Z4RankObstruction.z4Pow_sharp_dichotomy` | Proves $2\lvert S\rvert \le \lvert G\rvert + \lvert G[2]\rvert$ for every finite abelian group of exponent dividing $4$ (closing $\alpha_4(\mathbb{Z}_4^3) = 36$ in zero search, part of the complete 11/11 order-64 abelian Lean closure), and proves the infinite-dimensional sharp dichotomy $\alpha_4(\mathbb{Z}_4^n) \le 2^{n-1}(2^n+1)$ with equality if and only if $n\in\{1,2,3\}$ and strict drop for every $n\ge 4$ ($\alpha_4(\mathbb{Z}_4^4)\le 135$). | Completely unconditional, zero search, zero Mathlib, 5-kernel verified. [Exponent-4 bound](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lean/Exponent4GroupBound.lean) · [Rank obstruction](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lean/Z4RankObstruction.lean) |
| `GeneralCompression.compressed_potential_sound_all_k` and `HigherCutoffsFrontier.beta6_7_isDensity`..`beta6_10_isDensity` | Proves uniform lossless `(recent_{(k-2)D}, blocked_D)` state compression for all $k\ge 3, D\ge 1$ (`[propext, Quot.sound]` only) and kernel-verifies all five $k=6$, $7\le D\le 11$ hyper-periodic Roth-escape witnesses (`word123`, `word412`, `word112`, `word26`, `word60`), step-$(D+1)$ escapes, and density transfer theorems. | Upper finite potential closures (`127.66M` total edges) dual-verified bit-for-bit by Zig 0.17.1 and Safe Rust 1.94.1. [Compression](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lean/GeneralCompression.lean) · [Witnesses](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lean/HigherCutoffsFrontier.lean) · [Zig/Rust suite](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/zig_dflow_frontier/README.md) |
| `SheraliAdamsHierarchyBarrier.sa_full_all_level_barrier`, `ufull_Z7_exact_six_thirteenths`, and `ufull_ti_upper_W36` | Proves the all-level barrier $\mathrm{SA}_t^{\mathrm{full}}(H_k(N))\ge\frac{k-1}{t+k}N$ for all $k\ge3,t\ge1,N\ge1$, exact cyclic $U_{\mathrm{full}}(\mathbb{Z}_7)/7=6/13$ (`[propext, Quot.sound]` only), and the 65-term translation-invariant dual $\lim U_{\mathrm{full}}(N)/N\le 1137/2423\approx 0.469253$ (strictly beating $N=26$ and $N=40$, tightening Q6 to $[6/13,1137/2423]$). | All 5 independent Lean 4.35.0 kernels exit 0 (`leanchecker`, `paranoid`, `con-leche`, `con-ron`, `nanoda_bin`) + Python `Fraction` & Eshkol AD audit. [Source](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lean/SheraliAdamsHierarchyBarrier.lean) · [Multi-kernel receipt](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/sa_hierarchy/six_kernel_audit_receipt.txt) |
| `MakerBreaker4AP.es_breaker_wins_breakerTurn`, `maker_first_4ap_threshold`, and `breaker_first_4ap_threshold` | Constructively proves the Erdős–Selfridge (1973) Potential Theorem (`[propext, Quot.sound]` only) and closes both exact all-$N$ 4-AP Maker–Breaker thresholds ($N\ge 13$ Maker first, $N\ge 17$ Breaker first) via four $O(1)$-witness static `STree8` DAGs (`142, 125, 2979, 2693` nodes). | Verified by `lean`, `leanchecker`, `leanchecker-paranoid`, and full `con-ron --verified` (`2,495` decls), plus `con-leche`/`nanoda_bin` on Erdős–Selfridge & Maker-first, and clean-room Safe Rust (`0.029 s`). [Source](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lean/MakerBreaker4AP.lean) · [Solver & Rust replay](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/maker_breaker/README.md) |
| `CutoffFrontierExt.period_ge_412_of_density_277_412` and `k6_frontier_strict_ladder` | Proves via `Nat.Coprime 277 412` that no periodic word of period $<412$ can attain $\beta_6(8)=277/412$ (axioms `[propext, Quot.sound]` only) alongside exact $k=6, D=7,8$ lower bounds and strict ladder ordering. | All 5 independent Lean 4.35.0 kernels exit 0 + 4-language bit-exact upper closure (x86-64 BMI2-SHLD ASM == C++20 == Safe Rust == Zig 0.17). [Source](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lean/CutoffFrontierExt.lean) · [4-language replay](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/hpc_cutoffs/README.md) |
| `Cutoff65Plateau.exact_of_checkpoints` and `Cutoff69Plateau.exact_of_checkpoints` | Extends exact $\beta_3(D)$ through $D=84$ ($\beta_3(65\text{--}68)=14/69$, sharp intercept $530$; $\beta_3(69\text{--}84)=1/5$, sharp intercept $39$; drop $56/4485$ and $1/345$). | Tri-verified bit-for-bit by C++20/OpenMP/BMI2 ASM, Safe Rust, and Zig `ReleaseSafe` with live peak-tamper rejection. [Cutoff 65–68](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lean/Cutoff65Plateau.lean) · [Cutoff 69–84](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lean/Cutoff69Plateau.lean) |
| `SA2CertsKernel.thm_5_13_unconditional` and `SA2FullCerts.thm_5_13_unconditional` | Two independent zero-Mathlib unconditional Lean 4.35.0 proofs of P1 Theorem 5.13 ($U_{\mathrm{full}}(N)<N/2$ for all $N\ge 17$, upgrading `T5.13` to `proved`): 8-way radix trie (`SA2CertsKernel.lean`, plus $N=40$ `0.471702065`) and binary trie (`SA2FullCerts.lean`, all 12 duals $N\in\{10,12,17,\dots,26\}$ + 3 live tamper controls). | 6-kernel verified (`lean`, `VerifyFiniteAxioms`, `leanchecker`, `leanchecker-paranoid`, `con-leche`, `con-ron`, `nanoda_bin`). [Oct-trie](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lean/SA2CertsKernel.lean) · [Binary-trie](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lean/SA2FullCerts.lean) · [6-kernel receipt](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/neon_frontier_chain/results/six_kernel_audit.json) |
| `K6RothEscape.k6_d5_roth_escape` and `RothEscapeCascade.cyclic6_ceiling_all_ge_8` | Proves exact $\beta_6(1\text{--}6)$ and $5/7$ cyclic ceiling unconditionally (`K6RothEscape.lean`), and constructively (`[propext, Quot.sound]` only) proves $\operatorname{cap}_6(\mathbb{Z}_8)\le 4$, $\operatorname{cap}_6(\mathbb{Z}_9)\le 5$, $\operatorname{cap}_6(\mathbb{Z}_{10})\le 5$, and $\sup_{P\ge 8}\operatorname{cap}_6(\mathbb{Z}_P)/P \le 2/3 < \beta_6(9) < \beta_6(8) < \beta_6(7)$ (`RothEscapeCascade.lean`). | 6-kernel verified + C++20 gap-DP & Zig 0.17.1 1-bit fixed-point DP with 4 live tamper rejections. [K6RothEscape](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lean/K6RothEscape.lean) · [RothEscapeCascade](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lean/RothEscapeCascade.lean) |
| `H5AffineCap.subset_ge_42_has_plane_ge_10` and `h5_exact_42_of_pencil_refutation` | Independent self-contained $H_5/\mathrm{AG}(3,5)$ affine 3-cap bridge with sharper 155-plane double counting ($+660 > 186$ for every $\lvert C\rvert \ge 42$, zero reliance on Edel–Landjev Thm 8), complementing `HeisenbergH5.lean`. | 6-kernel verified + dual C++20 $\{0,1,2\}$ and Rust `u128` $\{0,2,4\}$ exhaustive refutations ($>50$B states). [Source](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lean/H5AffineCap.lean) · [Receipt](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/neon_frontier_chain/results/h5_affine_cap_42.json) |
| `MakerBreaker5AP.maker_wins_5ap_ge_28` and `MakerBreaker5AP.tamper_bogus_fork_rejected` | Unconditionally proves $\forall N \ge 28$, Maker has a winning first-player strategy in the 5-AP Maker–Breaker game on $[N]$ via board-enlargement monotonicity, mirror symmetry, 16-subtree BST of `10,202` canonical states, and `52,285` inline $O(1)$ 2-move fork witnesses checked `by decide` across 8 shards + 2 live tamper controls. | 6-kernel verified + dual C++20/Rust solvers confirming exact $M_{\mathrm{MF}}(5)=28$ ($N\le 27$ Breaker) and $31\le M_{\mathrm{BF}}(5)\le 37$ + Python DAG verifier. [Core](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lean/MakerBreaker5AP.lean) · [Final](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lean/MakerBreaker5APFinal.lean) · [Receipt](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/neon_frontier_chain/results/q14_maker_breaker_5ap.json) |
| `GrokMaxCardBitFast49.r3_49` | Extends default-CI zero-Mathlib kernel-checked exact $r_3(N)$ table through $N=49$ ($r_3(49)=16$, split `noExtBit3.eq_3` across `Take01`/`Take0Skip1`/`Skip`), bringing default CI to `140` exact $(k,N)$ values. | Compiled & `leanchecker`-verified in default CI. [Source](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lean/GrokMaxCardBitFast49.lean) |
| `SA2ExactLimit.sa2Full_exact_limit_6_over_13` & `SA2ExactSixThirteenths.sa2Full_exact_limit_six_thirteenths` | Two independent zero-Mathlib closures of P5 Tier-B `Q6` with **zero gap**: $\lim_{N\to\infty} U_{\mathrm{full}}(N)/N = 6/13$ (4-template `2^a 3^b` and 5-inequality `2^a 9^b` 2D multiplicative Følner grids). | 5-kernel verified + exact rational Python checker (`lab/sa2_exact_limit/`). [SA2ExactLimit](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lean/SA2ExactLimit.lean) · [SA2ExactSixThirteenths](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lean/SA2ExactSixThirteenths.lean) · [Receipt](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/three_pillars_audit/cache_pillar1_sa2_exact.json) |
| `SAHierarchyExact.sa1_exact_limit_all_k` and `RookFolnerSA.rook_sa_lower_all_k_r` | Proves exact all-$k$ $\lim_{N\to\infty} \mathrm{SA}_1(H_k(N))/N = \frac{(k-1)^2}{k^2-k+1}$, the universal **Rook-Placement SA law** with Rook Transpose Duality `rookBoard_symm`, exact zero-gap $\lim \mathrm{SA}_2(H_4)/N = 21/34$ and $\lim \mathrm{SA}_2(H_5)/N = 52/73$, and unconditional strict separation $8/21 \le \liminf \mathrm{SA}_3(H_3)/N \le \limsup \le 8/19 < 6/13$. | Zero-Mathlib Lean 4.35.0, audited via `#print axioms` (`[propext, Classical.choice, Quot.sound]`). [SA1 all-k](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lean/SAHierarchyExact.lean) · [Rook-Følner SA](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lean/RookFolnerSA.lean) |
| `PrimeBaseSaturation.k5_base43_sub_four_fifths` and `SaturationEnergyGap.super_sqrt_saturation_all_k_ge_4` | Proves universal prime-base $p=k+1$ lifting $s_k((k+1)^t)\le (k-1)^t$, the first infinite sub-$N^{4/5}$ $k=5$ saturation bound $s_5(43^t)\le 20^t \approx N^{0.796483}$ ($20^5=3{,}200{,}000 < 3{,}418{,}801=43^4$), and super-$\sqrt{N}$ separation $s_k(N)/\sqrt{N}\to\infty$ for every $k\ge 4$. | 5-kernel verified + exact Python verifier (`lab/prime_base_saturation/`). [Prime-base](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lean/PrimeBaseSaturation.lean) · [Super-sqrt](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lean/SaturationEnergyGap.lean) · [Receipt](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/three_pillars_audit/cache_pillar2_prime_saturation.json) |
| `Order64CommutatorStaircase.five_group_commutator_rigidity_staircase` | Kernel-proves the **5-group Order-64 Commutator Rigidity Staircase (`36,36,36,34,32`)** closing $H_4 = 32$ and $\mathrm{Twist}_2 = 34$ via 112,319-step Binary-Totalizer Lean LRAT. | 5-kernel verified + Zig/Safe Rust/C++20 (`lab/order64_staircase/`). [Staircase](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lean/Order64CommutatorStaircase.lean) · [Axioms](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lean/VerifyStaircaseAxioms.lean) |
| `AvoiderEnforcerOscillation.ae_k4_quadruple_parity_oscillation` | Proves universal all-$N,k$ Step-2 parity monotonicity, exact all-$N$ $k=3$, and quadruple $k=4$ parity oscillation ($10\text{--}15$ AF, $11\text{--}16$ EF) in zero-Mathlib Lean 4.35.0. | 5-kernel verified + Zig 0.17.0 (`26/26`) & C++20 $N=16$ AF DAG (`lab/maker_breaker_k4/`). [AE Oscillation](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lean/AvoiderEnforcerOscillation.lean) |
| `SaturationK4.exact_s4_1_to_22` | Lean proves the exact values of $s_4(N)$ for $1\le N\le22$, upper witnesses for $23\le N\le46$ and a palindromic witness at $N=33$. The [general bounds](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lean/SaturationK4Theory.lean) give $N\le\lvert S\rvert^2$ for $k\ge4$ and $2N\le3\lvert S\rvert^2-\lvert S\rvert$ for $k=3$. | [Lean declarations](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lean/SaturationK4Exact.lean) · [Zig verification](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/saturation_k4/README.md) checks 46 witnesses and all 30 CaDiCaL LRAT proofs for $4\le N\le33$. [Rust census](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/saturation4_certificates/README.md) through $N=54$. |
| `Order64AbelianComplete.all_eleven_order64_abelian_exact` | Completes all **11/11 order-64 abelian 4-AP-free optima** in zero-Mathlib Lean 4.35.0 by adding kernel-verified `Order64TreeEngine` branch-and-bound certificates for $\mathbb{Z}_{64}=24$, $\mathbb{Z}_8\times\mathbb{Z}_8=28$, and $\mathbb{Z}_4\times\mathbb{Z}_{16}=26$. | `12/12` `leanchecker` DAG + independent `345/345` CaDiCaL 2.1.2 pure-RUP LRAT proofs (`464,086` adds, `0` RAT, `lab/order64_lrat/`). [Source](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lean/Order64AbelianComplete.lean) · [Receipt](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/three_pillars_audit/cache_pillar3_order64_complete.json) |
| `Lasserre3CyclicSOS.strict_L3_lt_L2_separation_Z13` and `lab/neon_spectral_sos/` (`46` theorems) | Proves the **first pure-kernel strict $L_3^+ < L_2^+$ separation** on $\mathbb{Z}_{13}$ ($4 \le L_3^+(\mathbb{Z}_{13}) \le 40001/10000 < 40859/10000 \le L_2^+(\mathbb{Z}_{13})$); companion 18-module 5-kernel `lab/neon_spectral_sos/` suite proves all-$N$ $L_2(H_3(N))\ge N^{2/3}/2$ ($\forall N\ge 1000$), exact cyclic $L_2(\mathbb{Z}_p)=\operatorname{cap}_3(\mathbb{Z}_p)$ ($5\le p\le 37$), first prime integrality gap at $p=41$ ($L_2(\mathbb{Z}_{41})\ge 10.293788 > 9$), interval $L_2(H_3(N))<0.400$ ($N=28,29$), and 0-axiom 3-AP Avoider–Enforcer parity paradox. | Safe Rust zero-float `i128` verifiers extend $L_3^+$ separation to $p=23,29$ (`lab/lasserre3_agl/`) and cross-check $L_2(\mathbb{Z}_p)$ (`lab/neon_spectral_sos/`); 5-kernel audit `six_kernel_audit.txt` (`46` theorems, `0` warnings). [Lasserre-3](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lean/Lasserre3CyclicSOS.lean) · [Spectral SoS suite](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/neon_spectral_sos/README.md) |
| `NonAbelianInfiniteAP4.dihedral_ap4_exact_all_n`, `Extraspecial3APEscape`, `NonAbelianOrder16Atlas`, and `NonAbelianOrder32Splitting` | Proves infinite non-abelian formulas $\alpha_4(D_{2n})=2\alpha_4(\mathbb{Z}_n)$ ($\forall n\ge 1$, $D_{64}=26$) and $\alpha_4(Q_{4n})=\alpha_4(\mathbb{Z}_{2n})+\alpha_4^{\mathrm{anti}}(\mathbb{Z}_{2n})$ ($\forall n\ge 2$, $Q_{64}=24$, `[propext, Quot.sound]` only), infinite extraspecial 2-group half-density escape $\alpha_3(E_d^\pm)\ge \lvert E_d^\pm\rvert/2$ ($\forall d\ge 1$), and complete order-16 (`14` groups, `42` values) & order-32 (`51` groups, $Q_{32}=8<9\le\alpha_3(A)$, $2.0\times$ quadruple 3-AP split) non-abelian atlases. | Cross-checked by Safe Rust (`14/14` groups, `91` non-isos, `42` values) and Zig 0.17.0 (`51/51` groups, `102` witnesses, `7` LRAT proofs + tamper rejection) in `lab/nonabelian_atlas/`. [Infinite AP4](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lean/NonAbelianInfiniteAP4.lean) · [Extraspecial](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lean/Extraspecial3APEscape.lean) · [Order 32](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lean/NonAbelianOrder32Splitting.lean) |
| `ErdosSelfridgeKAP.erdos_selfridge_breaker_wins` and `MakerBreakerKAPMaster` | Proves the general $k$-AP Erdős–Selfridge Potential Theorem for all $k\ge 2, N\in\mathbb{N}$ (`[propext, Quot.sound]` only) and provides an independent balanced-Trie 4-AP Maker–Breaker master proof (`13/17`). | Cross-checked by Zig 0.17.0 (`21/21` checks, `lab/maker_breaker_k4/`). [General k-AP ES](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lean/ErdosSelfridgeKAP.lean) · [4-AP Master](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lean/MakerBreakerKAPMaster.lean) |

These files use Lean 4.35.0 and the standard library. The Heisenberg maxima are unconditional finite theorems. In the cyclic comparison, repeating a period removes the constant error in each interval inequality. At period 13 the cutoff-12 bound yields at most four occupied sites. Lean checks the period-19 witness directly. The asymptotic formula itself remains an open declaration. [Upstream statement and vacuity audit](#1-the-upstream-statement)

---

## 1. The upstream statement

At the audited upstream revision, both the proposed asymptotic equivalent and the order-of-magnitude answer take $k$ as an argument. Each is a function of the interval length once $k$ is fixed. [Pinned problem statement](https://github.com/google-deepmind/formal-conjectures/blob/b33be91e8e889f85f7de0506442871927212ab35/FormalConjectures/ErdosProblems/142.lean)

```lean
noncomputable abbrev r := Set.IsAPOfLengthFree.maxCard

def erdos_142.answer (k : ℕ) : ℕ → ℝ := sorry

@[category research open, question value, AMS 11]
theorem erdos_142 (k : ℕ) : (fun N => (r k N : ℝ)) ~[atTop] erdos_142.answer k := by
  sorry
```

Variants:

```lean
theorem erdos_142.variants.lower (k : ℕ) (hk : 1 < k) :
    (fun N => (r k N : ℝ)) =o[atTop] (fun N : ℕ => N / (N : ℝ).log) := by sorry

theorem erdos_142.variants.isTheta (k : ℕ) :
    (fun N => (r k N : ℝ)) =Θ[atTop] erdos_142.variants.isTheta.answer k := by sorry

theorem erdos_142.variants.three : (fun N => (r 3 N : ℝ)) ~[atTop] erdos_142.variants.three.answer := by sorry
```

---

## 2. The vacuity proof (`opus-dossier/lean/Opus142Vacuity.lean`)

The file copies the definitions verbatim (with attribution, Apache-2.0) into namespace `Opus142` and proves:

```lean
theorem erdos_142_with_tautological_answer (k : ℕ) :
    (fun N => (r k N : ℝ)) ~[atTop] (fun N => (r k N : ℝ)) :=
  IsEquivalent.refl

theorem erdos_142_exists_answer (k : ℕ) :
    ∃ f : ℕ → ℝ, (fun N => (r k N : ℝ)) ~[atTop] f :=
  ⟨_, IsEquivalent.refl⟩

theorem erdos_142_isTheta_with_tautological_answer (k : ℕ) :
    (fun N => (r k N : ℝ)) =Θ[atTop] (fun N => (r k N : ℝ)) :=
  Asymptotics.isTheta_refl _ _

theorem isAPOfLengthFree_zero (s : Set α) : IsAPOfLengthFree s 0 := by
  intro _ _ _
  exact zero_le_one
```

For each fixed $k$, substituting $r_k$ itself for the answer gives equivalence by reflexivity. The upstream project already excludes tautological answers by convention. The local formula grammar makes one possible restriction explicit and checkable. The earlier issue about an answer missing its $k$ parameter had already been corrected at the audited revision. [Opus provenance and prior reports](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/opus-dossier/DOSSIER_ROUND3.md) · [Pinned statement](https://github.com/google-deepmind/formal-conjectures/blob/b33be91e8e889f85f7de0506442871927212ab35/FormalConjectures/ErdosProblems/142.lean)

---

## 3. Interpretation of the upstream declarations

| ID | Class | Observation | Local treatment |
|---|---|---|---|
| F01 | bug | `erdos_142 (k : ℕ)` lacks `3 ≤ k`; k=0,1,2 degenerate | add `3 ≤ k` (or `2 < k`) |
| F02 | specification | Reflexivity accepts the tautological substitution at the level of types. The upstream convention requires an informative answer. | An explicit expression grammar |
| F03 | proved | The quotient characterization uses eventual nonvanishing. Eventual positivity of the extremal function transfers to every equivalent candidate. | [Proof in the real-valued model](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/seats/astra-formula-audit.md) |
| F04 | bug | `variants.isTheta` lacks `3 ≤ k` | add `3 ≤ k` |
| F05 | issue | `variants.lower` uses `1 < k`; main uses none | unify the hypothesis |
| F06 | issue | `answer` codomain `ℕ → ℝ`, not `ℝ≥0` | check/document |
| F07 | convention | The upstream natural-number progression predicate checks the cardinality of the generated set. For length at least two this excludes a zero step. | [Copied definition](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/opus-dossier/lean/Opus142Vacuity.lean) |
| F08 | issue | `formal_status: unformalized` versus `formalized: yes` in teorth YAML | document schema |

The upstream extremal function maximizes cardinality over subsets of $\{1,\ldots,N\}$. Its predicate `IsAPOfLengthWith` requires the set generated by the start and step to have cardinality exactly $k$. If $d=0$ and $k\ge2$, the generated set is a singleton, so the cardinality test fails. Over the natural numbers a nonzero step is positive. The local interval model imposes $d>0$ explicitly on $[0,N)$. Translating an interval by one preserves these progressions. [Upstream definitions as copied in the atlas](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/opus-dossier/lean/Opus142Vacuity.lean) · [Local interval model](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lean/Erdos142Patched.lean)

---

## 4. The #3 status conflict

Teorth `data/problems.yaml` (fetched 2026-11-29):

```yaml
- number: "3"
  prize: "$5000"
  informal_status:
    state: "open"
  formal_status:
    state: "Lean"
    last_update: "2026-10-16"
    note: "Linked as the formal proof of erdos_3 in formal-conjectures (#6898). Not
      yet digested by a human reader, so the informal status remains open."
  status:
    state: "open (Lean)"
```

The distinction is epistemic: kernel-checked is not the same as human-digested. #142 should inherit it: a formal proof of a weaker statement is not a solution; a paper-only headline is not a kernel-checked theorem.

---

## 5. The OpenAI scope

- Paper: `r_k(N) ≤ C_k N exp(−c_k(log N)^{ε_k})` for all k≥3 (Theorem 1.1, 198 pp, 2026-09-23).
- Lean: `r_k(N) ≤ C N exp(−c(log log N)^{1+η})` (the selected theorem; `lean/docs/159.md` says the quantitative bound is outside the statement).
- The Lean proves a weaker bound; the paper's headline is paper-only; the k=3 exponent is not improved by the paper (authors' claim).
- For #142: the paper narrows k≥4 but does not give an asymptotic formula; do not cite the paper's `(log N)^{ε}` as kernel-checked.

---

## 6. The fix (P10)

The local proposal restricts the research question to $k\ge3$ and asks for a witness from an explicitly defined expression grammar. The adopted grammar is a modeling choice. Changing its constructors can change which functions qualify as answers. Its natural-number division, subtraction and logarithm all have specified semantics. In particular, the floor in $2^{\lfloor\log_2 N\rfloor}$ can change a ratio-one assertion. [Grammar and candidate](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lean/Erdos142Patched.lean) · [Formal rounding counterexample](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/neon4-dossier/lean/Neon4Erdos142/PatchedGrammarRefutation.lean)

Eventual positivity of a candidate follows from equivalence and positivity of the extremal function. The local proof uses the singleton at length one, monotonicity in interval length, and the relative upper inequality with precision parameter two. It applies to every candidate for every $k\ge2$. [Proof and exact axiom dependencies](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/out/lean_axioms.log)

---

## 7. Verification status

- The vacuity proof is checked by reading; the Lean file is in `opus-dossier/lean/`.
- It uses `IsEquivalent.refl`, `Asymptotics.isTheta_refl`, and `zero_le_one`; no `sorry`.
- It does not require Mathlib beyond the imported definitions; the copied definitions are from upstream (Apache-2.0).
- The upstream `142.lean` is not modified in this repo; the patch is a proposal.

## 8. The P10 artifact: `lean/Erdos142Patched.lean` (2026-11-29/30)

A standalone zero-Mathlib Lean 4.35.0 project (`lean/`) containing the patched statement:

- `APFreeList`, `r` (the extremal function on `[0, N)`, classical), `RelOne` (core-only `f/g → 1` for ℕ-valued functions: `∀ m ≥ 2, eventually (1−1/m)·g ≤ f ≤ (1+1/m)·g`), `Formula` grammar (`var, const, add, sub, mul, div, pow, log₂`) with `eval`, `candLogPow` (`N / log₂ᶜ N`), `class_nonempty`.
- **Kernel-checked theorems** (`lake build`, Lean 4.35.0, zero Mathlib):
  - `r_three_one : r 3 1 = 1`;
  - `relOne_refl : RelOne f f`;
  - `r_pos` proves positivity for $k\ge2$ on every nonempty interval.
  - `relOne_zero_iff` characterizes equivalence to the zero candidate exactly as eventual vanishing of the target.
  - `candidate_eventually_pos` proves eventual positivity of every equivalent candidate for $r_k$ when $k\ge2$.
- The general conjecture `erdos_142_patched` has one explicit admission. Its three-term specialization invokes that declaration. Both accordingly report `sorryAx`. The auxiliary lemmas above use only standard Lean axioms. [Source](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lean/Erdos142Patched.lean) · [Declaration-by-declaration audit](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/out/lean_axioms.log)

The local and upstream predicates make different choices at the smallest lengths. Locally an occupied site already supplies a one-term progression, so $r_1(N)=0$. At length zero even the empty list fails the local avoidance predicate. Upstream, the conclusion `l ≤ 1` makes every set admissible at these two lengths. The $k\ge3$ research question lies entirely within the shared nondegenerate range. [Formal boundary cases](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lean/IntervalMaximum.lean) · [Upstream predicate](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/opus-dossier/lean/Opus142Vacuity.lean)

### Relation to Astra's `FormulaAudit` (dedupe)

Astra's seat report `seats/astra-formula-audit.md` (Mathlib, against the host formal-conjectures checkout) goes further on the class question and **supersedes part of P10's motivation**:

1. For both formulations, $0$ is equivalent to itself. In the natural-number model the zero candidate works exactly for eventually zero targets. For the actual extremal function, both models imply positivity of any equivalent candidate on all sufficiently large indices. At that point the ordinary quotient is defined. [Natural-number proof](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lean/Erdos142Patched.lean) · [Real-valued proof](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/sparse_formal/FormulaAudit.lean)
2. **A countable grammar can always be escaped**: for every enumerated family `(g_j)` of real sequences there is a `{1,2}`-valued sequence asymptotically incomparable to every member (kernel-checked diagonalization). So "explicit formula" is inherently language-dependent; the grammar must be *chosen*, not derived.
3. For every fixed real $A$ and every $C>0$, published upper bounds imply $r_3(N)/(C N/(\log N)^A)\to0$. This excludes this whole family of candidate formulas. Identifying an asymptotic equivalent, including the additive precision of its logarithmic deficit, remains open. [Estimates and proof scope](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/seats/astra-formula-audit.md)
4. **Defect precision**: `N·exp(−E)` is ratio-1 for `r` if and only if `D_k(N) − E_k(N) → 0` with *additive* `o(1)`; an `O(1)` error leaves a constant factor (kernel-checked, with the `D≡1, E≡0` counterexample).

The `3 ≤ k` hypothesis is (as of this artifact) present only here; the upstream template and Astra's grammar file do not add it. Proposed upstream patch: `hk : 3 ≤ k` + a chosen grammar + the Astra positivity observation.

## Maximal sets on integer intervals

**Proof-checked.** For $k\ge4$, adjoining a missing point to a maximal $k$-progression-free set completes a progression. Two terms on one side of that point give $x=2u-v$. Counting representations by parity yields $N\le s(s-1)+1$ for odd $s$, where $N$ is the interval length and $s$ the set size. A three-term counterexample identifies the role of the hypothesis on $k$. The seven declarations have a kernel replay and individual axiom reports. [Statement, assumptions and replay](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/saturation_endpoints/README.md)

## The four-term density at cutoff 22

**Proof-checked implication.** For any rational density satisfying the atlas limit specification, `Erdos142Patched.CertificateGap.four22_density_bracket` derives $11/27\le\beta_4(22)\le23/55$ from the finite upper inequality $55\,\#1(w)\le23|w|+318$ for every admissible word $w$. The proof checks all prefixes of the period-27 lower witness. The theorem `four22_bracket_arithmetic` checks the exact width $16/1485$ and the improvement $1/2365$ over the previous upper bound. The separate computer programs supply the upper-inequality hypothesis. [Lean declarations](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lean/CertificateGap.lean) · [Full certificate replay](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/cutoff22-23-55/README.md)

## December 1 formal and computational results

**proof-checked.** The period-78 construction attains a prefix lower bound at each length. An all-word upper inequality at the same slope gives the actual limiting density $16/39$. A separate block induction covers finite words ending inside either the initial or a repeating block. The published compact binary certificate establishes its numerical premises by native replay. [Lower construction and limit transfer](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/cutoff22-lower/Period78.lean) · [Block induction](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/cutoff22-future/BlockInduction.lean) · [Complete replay](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/cutoff22-future/README.md)

**proof-checked.** `Cutoff22Compression.step_compress` proves that a legal extension of a full history induces the same compressed state as extending its 44 recent occupancy bits and 22 forbidden endpoint flags. `identical_continuations` lifts that equality to a sequence of jumps with the same final score. The independent coordinate reader has a corresponding state transition. Kernel verification of the binary parser and complete native traversal remains open. [Compression theorems](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/cutoff22-future/Compression.lean)

**proof-checked.** A single upper inequality at cutoff 23 implies the exact density $11/27$ at every cutoff from 23 through 26. The periodic lower bound, the minimum additive constant 166 at slope $11/27$ for all cutoffs at least 23, and the first failing length 82 of the period-27 construction at cutoff 27 have Lean proofs. [Plateau declarations](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lean/Cutoff23Plateau.lean) · [Finite upper evidence](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/cutoff23-26/README.md)

**proof-checked.** At every length, including zero, the formal-conjectures three-term interval extremal function equals Mathlib’s `rothNumberNat`. This identifies the endpoints of an earlier sandwich. [Declaration and replay](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/docs/research/HISTORICAL_REPLAY.md)

**computer-assisted.** For the older $23/55$ certificate the native Lean reader checked every transition in the original binary dump. The kernel proves the deduction from the transition conditions. [Run and axiom reports](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/cutoff22-23-55/README.md)

**derived.** A fixed adjacent ratio has limit inferior zero and obeys a shrinking bound on a set of positive upper density. Lean proves the fixed-index statement from the two explicit analytic estimates on $r_3$ and $r_{4097}$. [Published hypotheses and formal theorem](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/fixed_index_density/README.md)

---

# Appendix E — Myths and corrections

<a name="atlas-appendix-e"></a>

Twenty misreadings, each with the correction and the source. This file is the antidote to the telephone game.

---

## M01 — "The three-term frontier is 1/9."

**Correction.** Raghavan 2026 gives `exp(−c(log N/log log N)^{1/6})`; the exponent is 1/6, not 1/9. The 1/9 of Bloom–Sisask 2023 is superseded for k=3.
**Source.** `FRONTIER.md`; arXiv 2603.27045v3; arXiv 2309.02353.

## M02 — "The shape is pinned down."

**Correction.** The bounds leave the window `[1/6,1/2]` for the defect exponent; even the exponent limit may fail. "Shape" is too strong; say "window".
**Source.** `FRONTIER.md`; `ATLAS.md` §1.

## M03 — "AI solved Erdős #142."

**Correction.** OpenAI 2026 is about #3 (reciprocal sums) and the quasipolynomial bound; #142 (the asymptotic formula) is open. The Lean proves a weaker bound than the paper.
**Source.** `erdosproblems.com/3`; `erdosproblemaday/day/3`; `FRONTIER.md`.

## M04 — "The OpenAI paper proves `(log N)^{ε}` in Lean."

**Correction.** The Lean proves `exp(−c(log log N)^{1+η})`; the `(log N)^{ε}` bound is paper-only.
**Source.** `lean/docs/159.md`; `FRONTIER.md`.

## M05 — "Behrend is `N^{1-o(1)}`, so the density is almost 1."

**Correction.** `N^{1-o(1)}` is a *size*, not a density. The density is `exp(−c√log N)`, which is small; at N=211 the exact density is 0.204, the Behrend formula ~0.006.
**Source.** `ATLAS.md` §1; `lab/out/summary.md`.

## M06 — "`r_3(N) ~ N/log N` is known."

**Correction.** It is not known. The upper bound is `N exp(−c(log N/log log N)^{1/6})`; the lower bound is `N exp(−C√log N)`. The `N/log N` is a threshold, not an asymptotic.
**Source.** `BOUND_ZOO.csv`; `FRONTIER.md`.

## M07 — "The reciprocal-sum conjecture is equivalent to `r_k = o(N/log N)`."

**Correction.** The reciprocal-sum condition needs summability of `r_k(2^j)/2^j`; a pointwise `o(N/log N)` is not enough (the harmonic sum `1/(j log j)` diverges). The sufficient bound is `N/((log N)(log log N)^2)`.
**Source.** `erdosproblems.com/3`; `RESEARCH_ROUTES.md` §5.

## M08 — "Szemerédi's theorem gives the bounds."

**Correction.** Szemerédi gives the qualitative `o(N)`; the quantitative bounds are the problem. The theorem is not effective in the needed form.
**Source.** `erdosproblems.com/139`; `ATLAS.md` §4.

## M09 — "The primes are AP-free."

**Correction.** The primes contain arbitrarily long APs (Green–Tao 2008); they are denser than Behrend sets but AP-rich relative to their density.
**Source.** Green–Tao 2008; `erdosproblems.com/219`.

## M10 — "The cap set problem is solved."

**Correction.** The finite-field cap set has upper `2.756^n` and lower `2.2^n`; the exact base is open. The integer AP problem is different (carries).
**Source.** Ellenberg–Gijswijt 2016; `PORTALS.csv`.

## M11 — "The random heuristic gives the truth."

**Correction.** The random subset heuristic gives density `N^{−2/k}`, off by `exp(c√log N)`; the extremal sets are structured, not random.
**Source.** `ATLAS.md` §9; `FINDINGS.tsv` M04.

## M12 — "Behrend is proven optimal."

**Correction.** It is a conjecture/folklore belief (Kalai 2024: "common belief is 1/2"); the upper bound is 1/6, not 1/2. Behrend is the best known construction, not a theorem.
**Source.** Kalai 2024; `ATLAS.md` §5.

## M13 — "The KM bound is tight."

**Correction.** KM is an upper bound; the lower bound is much smaller. The truth is between 1/6 and 1/2 in the defect exponent.
**Source.** `BOUND_ZOO.csv`.

## M14 — "The exponent is 1/9."

**Correction.** 1/9 is the Bloom–Sisask 2023 exponent; Raghavan 2026 gives 1/6. The 1/9 is a dated snapshot.
**Source.** `FRONTIER.md`.

## M15 — "2.667 is the truth."

**Correction.** 2.667 (base 2; 2.220039 in natural logs) was the best known construction constant (EHPS 2024), not the optimal constant. It is no longer the best: 555tery's kernel-checked construction gives 2.665 (natural 2.219010), and the Elsholtz–Roth preprint arXiv:2611.40206v1 (reported, unrefereed) gives below 2.60685 (natural below 2.17035). The true constant is unknown. *Updated 2026-12-01.*
**Source.** `ATLAS.md` §5.2.

## M16 — "The problem is independent of ZFC."

**Correction.** No evidence. It is a `Π^0_2` arithmetic statement; independence is a speculation, not a result.
**Source.** `FINDINGS.tsv` S/B rows; `ATLAS.md` §11.

## M17 — "`r_3(212)=43` is proven."

**Correction.** It is in `{43,44}`. A 43-witness exists; no 44-set has been found; the 44-set is not excluded. Ergezer calls the result "supporting, not proving".
**Source.** arXiv 2606.04016; `BOUND_ZOO.csv` B017.

## M18 — "The exact values are the asymptotic."

**Correction.** The exact values at N≤211 are in a dense pre-asymptotic regime; the asymptotic constructions are sparse. The data cannot discriminate the exponent.
**Source.** `lab/out/summary.md`; `ATLAS.md` §1.

## M19 — "The problem is unattackable."

**Correction.** That is Erdős's 1980 quote, not a theorem. The 2026 progress (1/12 → 1/9 → 1/6, the D-flow, the entropy bridge, the AI proofs) shows it is attackable, if not solved.
**Source.** erdosproblems.com/142; `ATLAS.md` §4.

## M20 — "The order of magnitude is unknown."

**Status: TRUE.** No function `f` with `r_k(N) ≍ f(N)` is known for any `k ≥ 3`; the coarse `N^{1-o(1)}` (Behrend) is not an order of magnitude, and the fine log-power is open. Erdős asked for the order of magnitude [Er80, Va99]; erdosproblems.com/142 calls a formula "far out of reach".
**Source.** `BOUND_ZOO.csv` B042 (unknown for any k); erdosproblems.com/142 (fetched 2026-11-30); Grok E06.

---

## The meta-myth

**"A dossier is a solution."** It is not. The atlas maps the absence; the solution is still open. The value is the map, the dedupe, the programs, and the honesty about the gaps.

---

# Appendix F — Corecursive deduplication

<a name="atlas-appendix-f"></a>

The multi-model collaboration produces overlapping claims. The merge is not a text merge; it is a **fixed-point computation on a typed claim graph**. This file specifies the schema, the ten passes, the cycle taxonomy, the fixed-point theorem, and the 54/202 case study.

---

## 1. Why "corecursive"

The problem's answer function is defined by the theorem that is proved by finding the answer:

```lean
def erdos_142.answer (k : ℕ) : ℕ → ℝ := sorry
theorem erdos_142 (k : ℕ) : (fun N => (r k N : ℝ)) ~[atTop] erdos_142.answer k
```

The loop `answer → r → answer` is the problem's self-reference. The "gauge freedom" is asymptotic equivalence; the "gauge fixing" is the formula class. The claim graph contains a node for the answer function and an edge "is defined by" back to the theorem; the fixed point is the final coalgebra of the asymptotic-equivalence functor. The self-model is the greatest fixed point of the "claims about claims" operator, stratified to avoid paradox.

---

## 2. The claim schema

```json
{
  "id": "string",
  "seat": "Astra|Fable|Neon|GLM|human",
  "zone": "Everything|...|Meta",
  "class": "bug|error|issue|problem|concern|dilemma|conflict|gap|hole|blindspot",
  "statement": "string",
  "quantifiers": "string",
  "conditions": "string",
  "proof_status": "verified|proof-checked|paper-only|computer-assisted|conjecture|speculation|reported|derived|unverified",
  "evidence": ["src:S09", "test:lab/out/results.json", "lean:Opus142Vacuity"],
  "confidence": 0.0,
  "supports": ["id"],
  "contradicts": ["id"],
  "dual_of": "id|null",
  "subsumes": ["id"],
  "status": "open|fixed|accepted|refuted|unknown"
}
```

---

## 3. Ten passes

1. **Ingest** — claims only; no prose-only claims. Each claim has a source or a test.
2. **Normalize** — notation, quantifiers, "eventually", `O/Ω/Θ/~`, `d>0` vs `d≠0`, non-trivial conventions, base-2 vs natural logs, `r_k` vs `r(k,N)`.
3. **Fingerprint** — hash the normalized statement and typed scope and assessment fields. Preserve explicitly contested identities. The implementation uses a deterministic text normalization.
4. **Subsume** — stronger ⇒ weaker; keep the weaker in the strength lattice (T-exponent > T-constant > T-multiplicative > T-relative? No: relative is strongest; the lattice is `relative ⇒ multiplicative ⇒ constant ⇒ exponent`).
5. **Contradict** — create conflict nodes; never delete. A conflict is a finding, not an error.
6. **Cycle detection** — strongly connected components; classify definitional / corecursive / vicious / benign.
7. **Stratify** — object (sets, numbers) / construction (digit systems, forbidding families) / asymptotic (formulas, exponents) / meta (claims about claims). Edges go upward or are marked "reflection"; this avoids Russell-style paradox in the self-model.
8. **Evidence closure** — propagate from direct evidence and definitional seeds along outgoing support edges. Exclude refutations and rejected cycles. Preserve conflicts and ungrounded claims in the output.
9. **Self-audit** — coverage matrix (zones × sources); empty cells = unknown unknowns; the self-model is the graph's meta-node.
10. **Re-dedupe** — re-ingest the emitted claims. Compare claims, evidence closure, conflicts and cycles across both runs.

---

## 4. Cycle taxonomy

| Type | Example | Handling |
|---|---|---|
| Definitional | `r` ↔ AP-free | keep; no evidence needed |
| Corecursive | `answer` ↔ `r` | gauge; require formula class |
| Vicious | A supports B, B supports A, no external evidence | flag; require external evidence |
| Benign | mutual support with external evidence | keep; mark |

The `answer := r` loop is corecursive and **trivial**; the trivial fill is a "zero mode" that must be excluded by the formula class.

---

## 5. Evidence reachable in the claim graph

After excluding refuted and disallowed cyclic entries, start with the direct-evidence and definitional seeds. Repeatedly add eligible targets of outgoing support edges from reached entries. This computes the least closed set containing the seeds. A finite graph guarantees termination. A path records the submitted support relationship. The truth of the mathematical claim still depends on its evidence. Conflict and unknown states remain visible.

**Idempotence.** The dedupe of the dedupe is the same fixed point. The test `dedupe(dedupe(C)) == dedupe(C)` is the convergence criterion.

---

## 6. The 54/202 case study

At `k=3`, `D≤8`, the 256 subsets of `{1..8}` split:
- **54** force density `4/9`; **202** admit a higher density.
- **13** inclusion-minimal sufficient families; **19** inclusion-maximal insufficient families.
- The two four-step sufficient families are `{1,2,3,4}` and `{2,4,6,8}` (dilates); the other eleven have five steps.
- The 19 maximal insufficient families are the boundary of the "higher density" region.

The 13 minimal sufficient families:

```
(1,2,3,4) (2,4,6,8)
(1,3,4,5,6) (1,3,4,5,7) (2,3,4,5,7) (1,3,4,6,7) (2,3,4,6,7)
(1,4,5,6,7) (1,2,3,5,8) (2,3,5,6,8) (1,2,3,7,8) (2,3,5,7,8) (1,2,6,7,8)
```

The naive merge by value collapses all 13 into one node "4/9" and loses 12 witnesses. The correct merge key is:

```
(host group, length regime, forbidden steps, normalization, error guarantee,
 witness or proof dependency)
```

The dilates `{1,2,3,4}` and `{2,4,6,8}` have the same density but different constraint sets; they are **dual**, not duplicate. This is the concrete implementation of "keep all gaps": same value, different constraints, different witnesses, different claims.

---

## 7. The merge rule

Merge two claims only if:
1. the host group is the same (integers, `Z/NZ`, `F_p^n`, `Z_m^d`);
2. the length regime is the same (fixed k, growing k, k=3);
3. the forbidden steps are the same (`D`, `S`, all steps);
4. the normalization is the same (base-2 vs natural logs; density vs size; `d>0` vs `d≠0`);
5. the error guarantee is the same (exponent, constant, multiplicative, relative);
6. the witness/proof dependencies are compatible.

The implementation also checks normalized quantifiers and hypotheses, assessment and proof status, formula guards, cycle hints, and case-sensitive mathematical symbols. Incompatible assessments remain separate rows even when the words match. The audit regression reverses the input order and checks that the refutation survives both passes.

If any differs, keep both and link with `dual_of`, `subsumes`, or `contradicts`.

---

## 8. The self-audit

The coverage matrix is `zones × sources`. Empty cells are the unknown unknowns. The meta-claim "this atlas is complete relative to the source set" is itself a claim; its falsification is a missing zone/source. The current empty cells:

- large-D `β_k(D)` (D>13);
- the exact `α_{3,19}` value;
- the all-N entropy ratio;
- the Kıral verification;
- the Raghavan constant;
- the k≥4 1/6 transfer;
- the no-limit theorem;
- the formula-class definition.

The self-portrait is the heatmap of these cells. The atlas is judged by the quality of its holes.

---

## 9. Implementation plan

`lab/dedupe.py` (to build):
- `Claim` dataclass; `normalize`; `fingerprint`; `subsumes`; `conflict`; `scc`; `stratify`; `fixed_point`; `self_audit`.
- Tests: duplicate merge; subsumption; conflict retention; cycle classification; idempotence; self-loop; trivial-fill detection; gauge check; 54/202 merge.
- The demo uses the 13 minimal sufficient families and the 19 maximal insufficient families; it shows the naive vs correct merge.
- The fixed point is written to `lab/out/dedupe.json`; the self-audit matrix to `lab/out/coverage.csv`.

---

# Appendix G — The self-model

<a name="atlas-appendix-g"></a>

This file is the atlas looking at itself. It records the three fixed points, the strange loop, the self-audit, the coverage matrix, and the atlas's own claims. It is not decoration; it is the only way to keep a problem whose answer is a function and whose formal statement is a hole from becoming either trivial (`F = r`) or infinite (every formula).

---

## 1. Three fixed points

| Fixed point | What it is | Current state | Where it lives |
|---|---|---|---|
| **Truth** | the asymptotic formula `r_k(N) = (1+o(1))F_k(N)` | open; window `[1/6,1/2]` | `ATLAS.md` §1 |
| **Method** | the fixed point of the N-flow (density increment) | 1/6 (Raghavan); 1/2 is the construction side | `ATLAS.md` §4 |
| **Collaboration** | the fixed point of the multi-model claim graph | counts in the live claim graph; conflicts kept | `DEDUPE.md`, `FINDINGS.tsv` |

The tragedy: the three may differ. The method's exponent 1/6 is not the truth; the collaboration's consensus is not the truth; the truth is the limit of neither. The atlas maps the differences.

---

## 2. The strange loop

The dossier contains a model of the dossier; the model contains a model of the model. The implementation computes reachability from evidence, with a separate classification for conflicts. The following levels describe the records:

```
object level:        sets, numbers, APs
construction level:  digit systems, forbidden families, witnesses
asymptotic level:    formulas, exponents, constants
meta level:          claims about claims, seats, sources, gaps
```

Edges go upward or are marked "reflection". The stratification avoids Russell-style paradox. The loop closes at the meta level; the meta-claim "this atlas is complete relative to source set S" is a claim in the graph.

---

## 3. The recursive self-awareness of #142

- **Self-similarity:** the density increment reduces `r_k` to `r_k` on a subprogression; the problem reappears at a smaller scale.
- **Self-reference:** the answer function; the gauge; the trivial fill.
- **Self-knowledge:** the staircase `1/⌈log₂ k⌉` is the information content of `k`; the problem "knows" `k`'s binary length.
- **Self-valuation:** the prize; the "unattackable" quote; the AI interest.
- **Self-solver:** the AI seats; the kernel; the formal proof; the trust crisis.
- **Self-portrait:** the gaps; the blindspots; the holes; the atlas.

---

## 4. The self-audit (coverage matrix)

Rows: the 20 zones. Columns: the source tiers (P/S/W), the lab, the formalization, the seats. The cells are `filled`, `partial`, `empty`.

| Zone | P sources | S sources | W sources | Lab | Formal | Seats |
|---|---|---|---|---|---|---|
| Everything | filled | filled | partial | partial | partial | filled |
| Anything | filled | partial | empty | partial | empty | partial |
| All | filled | partial | empty | partial | empty | partial |
| Nothing | partial | partial | empty | partial | empty | partial |
| Opposite | partial | partial | empty | partial | empty | partial |
| Distorted | filled | partial | empty | filled | empty | partial |
| Weird | filled | partial | partial | filled | empty | partial |
| Unknown | partial | partial | partial | partial | partial | partial |
| Bizarre | partial | partial | empty | partial | empty | partial |
| Strange | filled | filled | partial | empty | empty | filled |
| Insane | partial | partial | partial | empty | empty | partial |
| Psycho | filled | filled | partial | empty | partial | filled |
| Creepy | filled | partial | empty | filled | empty | partial |
| Unusual | partial | partial | empty | empty | empty | partial |
| Uncanny Valley | partial | partial | empty | filled | empty | partial |
| Nonsense | filled | filled | partial | empty | empty | partial |
| Illogical | filled | partial | partial | partial | filled | filled |
| Irrational | partial | filled | partial | partial | empty | partial |
| Unreasonable | partial | partial | partial | empty | empty | partial |
| Meta | filled | partial | empty | partial | partial | filled |

**Empty cells (the unknown unknowns):**

- Anything × W: no weak-source portal audit.
- All × W: no weak-source uniform-k audit.
- Nothing × W: no weak-source no-limit audit.
- Opposite × W, Distorted × W, Weird × W (partial), Insane × W (partial).
- The "Unusual" row is almost empty: function fields, p-adics, adeles, finite groups are under-sourced.
- The "Unreasonable" row is thin: the method lock-in and prize mismatch are under-sourced.
- The "Bizarre" row is thin: the far analogies are metaphors, not evidence.

The empty cells are the next programs. The atlas is judged by the quality of its holes.

---

## 5. The atlas's own claims

| Claim | Status | Label |
|---|---|---|
| The frontier is 1/6, not 1/9 | verified | verified |
| The defect window is [1/6,1/2] | derived | derived |
| The three flows are N, D, k | conceptual | conjecture |
| O-C1 is the missing formula | conjecture | conjecture |
| D1/D2 imply O-C1 via the scale comparison | derived | derived |
| The local-maxima game has 9/50 failures | verified | computer-assisted |
| The 54/202 lattice is a dedupe case | verified | computer-assisted |
| The entropy bridge is all-N Θ | verified | reported |
| The countermodel kills elementary proofs | derived | derived |
| The formal statement is vacuous | verified | proof-checked |
| The atlas is complete relative to S | meta-claim | unverified |

The last claim is the one to falsify. A missing zone, source, or finding is the falsification.

---

## 6. The self-portrait

The atlas is not the answer. It is the map of the answer's absence. The three flows are the terrain; the gaps are the ink. The recursive self-awareness is the ability to say, precisely, what the atlas does not know:

1. the large-D decay of `β_k(D)`;
2. the exact `α_{3,19}`;
3. the all-N entropy ratio;
4. the Kıral verification;
5. the Raghavan constant;
6. the k≥4 1/6 transfer;
7. the no-limit theorem;
8. the formula class.

Those eight cells are the next eight programs. The atlas is complete when they are filled or proved empty.

---

# Appendix H — Source spine

<a name="atlas-appendix-h"></a>

## Two-state comparison · Atlas issue 6

[Coefficient arithmetic and replay scope](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/one_sided/README.md)

- [CONE6A · dhrstrijker](https://github.com/dhrstrijker/roth-cone-tower-diamond/blob/3eafa7520bcba2c56e42603ef81edb311c1f1283/lean/Statements.lean) — Reported Lean threshold. No local build of the external development.
- [CONE6B · dhrstrijker](https://github.com/dhrstrijker/roth-cone-tower-diamond/blob/3eafa7520bcba2c56e42603ef81edb311c1f1283/paper/main.tex) — Separate manuscript threshold with a numerical certificate.
- [DELD6 · Deldor14](https://github.com/Deldor14/open-math-agents/blob/901dc30a656092214809e79071587d9303dc5f4b/research/erdos142-geometry-dossiers/two-state-window/Displacement.md) — Two-state reflected successor and displacement. This row records the leading term only.
- [POK57 · Danil Pokulevskii (555tery)](https://github.com/555tery/quandle-orbit-series/issues/78#issuecomment-7558369402) — Historical step 57, superseded by POK61. Input conversion only.
- [POK61 · Danil Pokulevskii (555tery) on Deldor14](https://github.com/555tery/quandle-orbit-series/tree/091d255a21a654eb91e83e3b72af43c7ea3cafca/behrend-constant-2505367) — Fixed displacement and witness replayed. Geometry under review.
- [OS6B · Alexander Stephen Donahue on POK61](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/one_sided/README.md) — Conditional on geometric transfer. Exact node ratios and signed interpolation. Scalar Lean checks only. Priority: unverified.

The source spine. Tiers: **P** primary (the actor's own record / the paper / the data), **S** reputable secondary (edited/expert), **W** weak (self-published, aggregator, AI-generated, unreviewed). Dates are fetch/publication dates; all fetched 2026-11-29 unless noted.

| ID | Source | Date | Tier | URL | Supports |
|---|---|---|---|---|---|
| S01 | Erdős Problems #142 (T. F. Bloom) | 2026-11-29 | P | <https://www.erdosproblems.com/142> | statement, prize, open, comment, "unattackable" |
| S02 | Erdős Problems #3 | 2026-11-29 | P | <https://www.erdosproblems.com/3> | reciprocal sum, OpenAI link, #3 status |
| S03 | Erdős Problems #140 | 2026-11-29 | P | <https://www.erdosproblems.com/140> | KM `N/(log N)^C` |
| S04 | Erdős Problems #139 | 2026-11-29 | P | <https://www.erdosproblems.com/139> | Szemerédi `o(N)` |
| S05 | teorth/erdosproblems `data/problems.yaml` | 2026-11-29 | P | <https://github.com/teorth/erdosproblems> | statuses; #3 open/Lean note; #142 open; formalized flags |
| S06 | Formal Conjectures `142.lean` | 2026-11-29 | P | <https://github.com/google-deepmind/formal-conjectures> | statement; `answer := sorry`; `3≤k` missing |
| S07 | OEIS A003002 b-file | 2026-11-29 | P | <https://oeis.org/A003002> | r_3 exact values to 211 |
| S08 | OEIS A003003–A003005 b-files | 2026-11-29 | P | <https://oeis.org/A003003> | r_4, r_5, r_6 exact values |
| S09 | Raghavan, arXiv 2603.27045v3 | 2026-05 | P | <https://arxiv.org/html/2603.27045v3> | `exp(−c(log N/log log N)^{1/6})`, Thm 1.4 |
| S10 | Bloom–Sisask, arXiv 2309.02353 | 2023-09 | P | <https://arxiv.org/abs/2309.02353> | 1/9 exponent (superseded for k=3) |
| S11 | Kelley–Meka, arXiv 2302.05537 | 2023-02 | P | <https://arxiv.org/abs/2302.05537> | 1/12 exponent |
| S12 | Bloom–Sisask, arXiv 2007.03528 | 2020-07 | P | <https://arxiv.org/abs/2007.03528> | `1+c` log barrier |
| S13 | Leng–Sah–Sawhney, arXiv 2402.17995 & arXiv 2402.17994 | 2024-02 | P | <https://arxiv.org/abs/2402.17995> | `(log log N)^{c_k}` Szemerédi bound & quasipolynomial Gowers `U^{s+1}[N]` inverse theorem (`https://arxiv.org/abs/2402.17994`) |
| S14 | Green–Tao, New bounds for Szemerédi's theorem III: a polylogarithmic bound for r_4(N), arXiv 1705.01703; Mathematika 2017 | 2017 | P (refereed) | <https://doi.org/10.1112/S0025579317000316> | k=4 `N/(log N)^c`; arXiv <https://arxiv.org/abs/1705.01703> (resolved 2026-12-07) |
| S15 | Elsholtz–Hunter–Proske–Sauermann, arXiv 2406.12290 | 2024-06 | P | <https://arxiv.org/html/2406.12290v1> | 2.667 constant; 7/24 blocks |
| S16 | Hunter, arXiv 2401.16106 | 2024-01 | P | <https://arxiv.org/abs/2401.16106> | new lower bounds |
| S17 | O'Bryant, arXiv 0811.3057 | 2008/2011 | P | <https://arxiv.org/abs/0811.3057> | quantitative Rankin construction |
| S18 | Raff–Zeilberger, arXiv 0907.2831 | 2009/2010 | P | <https://arxiv.org/abs/0907.2831> | bounded-difference densities |
| S19 | Raff–Zeilberger addendum | 2024 | P | <https://sites.math.rutgers.edu/~zeilberg/mamarim/mamarimhtml/szemeredi.html> | cyclic words; D=12 gap |
| S20 | `erdos142-codex-computation/` | 2026-11-29 | P | local | 24 certificates; 54/202 lattice; 56/177; period 19 |
| S21 | OpenAI, "Quasipolynomial Bounds for Arithmetic Progressions" | 2026-09-23 | P | <https://github.com/openai/math> | Theorem 1.1; 198 pp; family 159 |
| S22 | OpenAI Lean docs 159 / Model.lean | 2026-10 | P | <https://github.com/openai/math> | weaker `(log log N)^{1+η}` bound |
| S23 | erdosproblemaday.com/day/3 | 2026-10-12 | S | <https://erdosproblemaday.com/day/3-openai-reciprocal-sum-conjecture-refereed> | audit; seven hostile seats; Lean replay |
| S24 | OpenAI Math Digest, catalog 159 | 2026 | S | <https://masataka123.github.io/OpenAI-Math-Digest> | proof route; theorem 2.1 |
| S25 | Morris–Ortega–Rué, arXiv 2607.17746 | 2026-07 | P | <https://arxiv.org/abs/2607.17746> | `log I_k = Θ(r_k)`; sharp on infinite sequence |
| S26 | Pollard + OpenAI Codex, projectdiderot | 2026-11-27 | S | <https://projectdiderot.com/papers/4d2b4f71-0035-4612-a67e-d0ed7ff74d7d> | `log I/r → 1` on log-density-one set |
| S27 | Balogh–Liu–Sharifzadeh, arXiv 1605.03172 | 2016 | P | <https://arxiv.org/abs/1605.03172> | counting upper bound |
| S28 | B. C. Kıral, Zenodo 24643030, "Removing a Logarithmic Loss in a Bound for Roth's Theorem" | 2026-11-29 (withdrawn 2026-12-02) | W | <https://doi.org/10.5281/zenodo.24643030> | **retracted**: the Zenodo record now shows a "Record deleted" tombstone, reason "retracted", removal date 2026-12-02. It claimed removal of the log log loss (AI-generated). Do not cite as a bound. |
| S29 | Elsholtz–Ruzsa–Wurzinger, Acta Arith. | 2025 | P | <https://doi.org/10.4064/aa250115-14-7> | sumset expansion under AP avoidance |
| S30 | J. M. Pollard 1974 | 1974 | P | <https://doi.org/10.1112/jlms/s2-8.3.460> | popular sums |
| S31 | Dahia, arXiv 2610.18859 | 2026 | P | <https://arxiv.org/abs/2610.18859> | random differences |
| S32 | Korsky, arXiv 2606.01780 | 2026 | P | <https://arxiv.org/abs/2606.01780> | hitting number for growing k |
| S33 | Kalai, "Pushing Behrend Around II" | 2024-07-22 | S | <https://gilkalai.wordpress.com/2024/07/22/pushing-behrend-around-ii> | 2.667; "common belief 1/2" |
| S34 | Kalai, "Open Discussion and Polls" | 2009-03-25 | S | <https://gilkalai.wordpress.com/2009/03/25/an-open-discussion-and-polls-around-roths-theorem> | 7/17, 8/17, 3/17 |
| S35 | Bloom, "Changes to the Erdős Problems Web Site" | 2026-10-06 | P | <https://terrytao.wordpress.com/2026/10/06/changes-to-the-erdos-problems-web-site> | hiatus; proof claims by email |
| S36 | Tao, "Palomar" | 2026-08-18 | P | <https://terrytao.wordpress.com/2026/08/18/palomar-a-registry-of-lean-verified-mathematics> | registry; not peer review |
| S37 | `FRONTIER.md`, `SCALE_COMPARISON.md`, `RESEARCH_ROUTES.md`, `ERDOS_142.md` | 2026-11-29 | P (local) | local | prior derivation; corrections |
| S38 | `opus-dossier/lean/Opus142Vacuity.lean` | 2026-11-29 | P (local) | local | vacuity proof; `3≤k` |
| S39 | `opus-dossier/lab/lab_results.json` | 2026-11-29 | P (local) | local | E1–E10 computations |
| S40 | `REPORT FROM ABLITERATED GLM 5.3.txt` | 2026-11-29 | P (local) | local | prior atlas sweep |
| S41 | 555tery, revised three-term construction | 2026-11-30 replay | P | [Exact theorem at b5741cb](https://github.com/555tery/quandle-orbit-series/blob/b5741cbf519bfdd39a075be5c543ffe9eed05ffa/lean/QuandleResearch/Proofs/Erdos142/Geometry.lean#L1754) | Stronger construction coefficient, with local kernel replay |
| S42 | Bienia, Goddyn, Gvozdjak, Sebő and Tarsi | 2026-11-30 accessed | P | [Flows, View Obstructions, and the Lonely Runner](https://doi.org/10.1006/jctb.1997.1770) | Three-speed proof used in the semicircle argument |
| S43 | Noah Kravitz | 2026-11-30 accessed | P | [Barely lonely runners and very lonely runners](https://escholarship.org/uc/item/3wx931fh) | Corollary 5.3 identifies the tight three-speed case |
| S44 | Yi, Gill and Bu | 2026-11-30 accessed | P | [Four runners that are barely lonely](https://arxiv.org/html/2610.40694v1) | Preprint classification used for four-step equality |
| S45 | Kevin O’Bryant | 2026-11-30 accessed | P | [Thick subsets that do not contain arithmetic progressions](https://math.colgate.edu/~integers/n18/n18.pdf) | Earlier affine torus argument and AP-type counting |
| S46 | Neon 4 and the independent atlas replay | 2026-11-30 | P (local) | [Neon’s source and the separate verifier](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/neon_plateau_replay/README.md) | All edges at cutoff 19 and an attaining word through 26 |
| S47 | Codex sparse-difference investigation | 2026-11-30 | P (local) | [Pair proofs](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/seats/astra-pair-formulas.md) · [Cutoff-27 certificate](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/astra_step27/README.md) | Quantifiers, exact sparse values and the first post-plateau upper bound |
| S48 | T. C. Brown and A. R. Freedman | 1989 | P | [Small sets which meet every long progression, Theorems 1–3](https://www.sfu.ca/~vjungic/tbrown/tom-38.pdf) | Growing progression length, hitting bound and earlier diagonal examples |
| S49 | `Google AI Search Ideas.txt` | 2026-11-30 | W (AI dump) | local | 59-block AI research session; idea mine, not authority; audit in `google-ai-search/FIDELITY.md` |
| S50 | erdosproblemaday #142 "white whale" | 2026-07-26 | S | <https://erdosproblemaday.com/day/142-white-whale> | Fekete obstruction, opposite regime, Szekeres 1936, 5/41 report; confirms Raghavan 1/6 |
| S51 | mlq.ai — "AI agents on Left to Solve" | 2026-11 | W | <https://mlq.ai/news/ai-agents-on-left-to-solve-settle-1941-open-problems-mostly-oeis/> | AI event / OEIS context (reported) |
| S52 | explainx.ai — Left to Solve Erdős November 2026 | 2026-11 | W | <https://explainx.ai/blog/left-to-solve-ai-agents-open-math-lean-erdos-november-2026> | AI benchmark context (reported) |
| S53 | Bloom, X post on the Lean loophole | 2026-11 | W (social) | <https://x.com/thomasfbloom/status/2126710496212435171> | trivial `f=r` loophole (reported) |
| S54 | grandchallenge/MATH-PROGRAMME issue 1411 | 2026 | W | <https://github.com/grandchallenge/MATH-PROGRAMME/issues/1411> | #142 status thread (reported) |
| S55 | botnet topic page | 2026 | W | <https://botnet.com/topics/b6433205-a4d6-40c9-9d9d-045b41022fa0> | #142 summary (weak) |
| S56 | valyu.ai newsletter 17 | 2026 | W | <https://www.valyu.ai/newsletter/issues/17-ai-assisted-formal-mathematics> | AI-assisted formal math context (weak) |
| S57 | Elsholtz–Roth, A tower of reducible sets and new lower bounds for three-term progression-free sets in F_p^n and in the integers, arXiv 2611.40206v1 | 2026-11-30 (read 2026-12-01) | P (preprint) | <https://arxiv.org/abs/2611.40206> | `r_3(N) ≥ N 2^{−(C+o(1))√log₂ N}`, `C < 2.60685`; natural `C√ln 2 < 2.17035`; `(Z/mZ)^n` constant `c = 0.554993` (reported; BOUND_ZOO ERB01–ERB04) |
| S58 | Tianchi Yang, Hypergraph containers with deferred constraints, arXiv 2611.39808v1 | 2026-11-29 (read 2026-12-01) | P (preprint) | <https://arxiv.org/abs/2611.39808> | Theorem 5.2 states sharp counting on a common logarithmic-density-one set. Yang’s [companion manuscript](https://tianchi-yang.github.io/papers/counting-sets-without-arithmetic-progressions.pdf) gives a proof (Theorem 1.1) and the bounded-degree reduction (Proposition 5.3). No independent end-to-end review here. See also Pollard and OpenAI Codex (S26). |
| S59 | Luca Sabatini, Progression-free sets in class 2 and arbitrary finite groups, arXiv 2611.14464v1 | 2026-11-10 (read 2026-12-04) | P (preprint) | <https://arxiv.org/abs/2611.14464> | Lemma 2.1 subgroup density monotonicity `ρ_k(G) ≤ ρ_k(H)` and Lemmas 3.2–3.3 generalized even-order Baer trick `r_k(H^2 Z(H)) = r_k(H^2 Z(H), ⊕)` for class-2 nilpotent groups |
| S60 | Bence Csajbók, Zoltán Lóránt Nagy, Small complete 3-term progression free sets in cyclic groups and vector spaces, arXiv 2606.30186v1 | 2026-06-29 (read 2026-12-04) | P (preprint) | <https://arxiv.org/abs/2606.30186> | Thm 1.2 complete 3-AP-free sets in `Z_m` of size `< 2√m` for all `m ≥ 1` via binary `R`-complete subset-sum sets (Lemmas 3.2–3.3, Cor 3.5); extends `arXiv:2401.06283v4` |
| S61 | Bence Csajbók, Zoltán Lóránt Nagy, Complete 3-term arithmetic progression free sets of small size in vector spaces and other abelian groups, arXiv 2401.06283v4 | 2024-01-11 (upd 2025-09-27) | P (preprint) | <https://arxiv.org/abs/2401.06283> | saturation/completeness baseline in cyclic groups and finite vector spaces |
| S62 | ZeHua Lu, A Constructive Lower Bound for the Growth Constant of Ternary Cap Sets, arXiv 2611.30110v1 | 2026-11-23 (read 2026-12-04) | P (preprint) | <https://arxiv.org/abs/2611.30110> | constructive ternary cap-set growth constant `Λ > 2.22920646813` via `2 × 2` spectral transfer matrix dominance |
| S63 | Sankeerth Rao Karingula, Shachar Lovett, Limitations of the slice rank method in additive combinatorics, arXiv 2609.27044v1 | 2026-09-22 (read 2026-12-04) | P (preprint) | <https://arxiv.org/abs/2609.27044> | maximal slice rank for `k ≥ 4` arithmetic progression tensors over every field (barrier beyond `k = 3` Ellenberg–Gijswijt); a negative result (slice rank cannot give exponential savings for k ≥ 4 AP tensors); says nothing about r_k(N) in the integers |
| S64 | Mark Lewko, A Fourier-Free Density-Increment Proof of Roth's Theorem, arXiv 2605.19310v1 | 2026-05-19 (read 2026-12-04) | P (preprint) | <https://arxiv.org/abs/2605.19310> | elementary Fourier-free density-increment proof of Roth's theorem (`r_3(N) ≲ N / (log log N)^{1/11}`) |
| S65 | Xuancheng Shao, Gowers-uniform sets with few arithmetic progressions, arXiv 2611.29676v1 | 2026-11-22 (read 2026-12-04) | P (preprint) | <https://arxiv.org/abs/2611.29676> | sparse `U^s`-uniform subsets with $o(\lvert A\rvert^3/N)$ 3-APs |
| S66 | Iskandar Karapetyana, Karen Karapetyana, New Method for Constructing Complete Cap Sets, arXiv 2601.16917v1 | 2026-01-23 (read 2026-12-04) | P (preprint) | <https://arxiv.org/abs/2601.16917> | explicit complete cap set of size `124,928` in `AG(15, 3)`; **not a growth-rate record**: 124928^(1/15) ≈ 2.1866, below the cap-set growth-constant lower bounds (Lu 2.2292, Linge 2.2296496*) |
| S67 | Yao Zhi, Branch-Sensitive Density Increments for k-Configurations, arXiv 2610.03750v1 | 2026-09-25 (read 2026-12-04) | P (preprint) | <https://arxiv.org/abs/2610.03750> | branch-sensitive density increment framework for `k`-configurations; about density increments for k-configurations and the Erdős–Moser/sum-free application, **not** a bound on r_k(N) |
| S68 | Palomar Registry live catalog & LeanAPAP (`PALOMAR-2026-09-06-000005`, `10-22-000029`, `12-03-000086`, `12-03-000044`, `12-04-000076`; `YaelDillies/LeanAPAP`) | 2026-12-04 (checked) | P (registry) | <https://palomar-registry.org/> | live Palomar AP/Lasserre/van-der-Waerden formalizations (Dahia, Goel, Buehler) and LeanAPAP Kelley–Meka formalization track |
| S69 | Alexander S. Donahue (director; multi-AI lanes), `0thernes/erdos-142-ten-frontiers` (zero-Mathlib Lean 4.35.0, commit `e7743b1`) | 2026-12-07 | P (repo/CI) | <https://github.com/0thernes/erdos-142-ten-frontiers> | **six**Palomar-contract theorems formalizing results from **four** 2026 preprints (Csajbók–Nagy Thm 1.2, Karingula–Lovett Thm 3 at k = 4, Elsholtz–Roth Thm 3.5, Sabatini Lemmas) plus six companion modules (about 200 top-level theorems; `r_3(50)=16`, `r_3(51)=17`, Rankin spheres, Varnavides, biased k-AP game, Lewko L², block-12 `I_3(N)`, Lu round-9 checks). These are formalizations of known results, not new bounds. Earlier "219/222 theorems, 10/13-theorem contract" figures were wrong (recounted 2026-12-07 PT). |
| S70 | Tom Adamczewski, Thomas F. Bloom et al. (Epoch AI), *FrontierMath Erdős*, arXiv 2609.25050 | 2026-09 (checked 2026-12-07) | P (preprint) | <https://arxiv.org/abs/2609.25050> | 68 open Erdős problems evaluated autonomously in Lean 4 under fixed budget/time caps; frontier AI math evaluation benchmark |
| S71 | Alexander Novikov, Matej Balog, Pushmeet Kohli et al. (Google DeepMind), *AlphaEvolve: A coding agent for scientific and algorithmic discovery*, arXiv 2506.13131 | 2025-06 (checked 2026-12-07) | P (preprint) | <https://arxiv.org/abs/2506.13131> | evolutionary LLM coding agent pushing extremal combinatorics, Behrend/cap-set search, and algorithmic discovery benchmarks. **Correction (2026-12-07):** AlphaEvolve has no cap-set, Behrend or 3-AP-free result; the cap-set AI records are FunSearch (Nature 2023, 2.2202) and X-evolve (arXiv 2508.07932, 2.2203). Its math follow-up is Georgiev–Gómez-Serrano–Tao–Wagner, arXiv 2511.02864, also with no result on these tracks |
| S72 | Bloom–Sisask, The Kelley–Meka bounds for sets free of three-term arithmetic progressions, arXiv 2302.07211 | 2023-02 | P (preprint) | <https://arxiv.org/abs/2302.07211> | full exposition of the Kelley–Meka `1/12` bound (resolved 2026-12-07) |
| S73 | Leng–Sah–Sawhney, Improved bounds for five-term arithmetic progressions, arXiv 2312.10776 | 2023-12 | P (preprint) | <https://arxiv.org/abs/2312.10776> | `r_5(N) ≪ N/exp((log log N)^c)` (resolved 2026-12-07) |
| S74 | Cao–Clemen–English–Li, Chasing the threshold bias of the 3-AP game, arXiv 2109.03083v2 | 2021-09 | P (preprint) | <https://arxiv.org/abs/2109.03083> | `sqrt(n/5.6) ≤ q* ≤ sqrt(2n)+O(1)` threshold bias (resolved 2026-12-07) |
| S75 | Kusch–Rué–Spiegel–Szabó, On the optimality of the uniform random strategy, arXiv 1711.07251 | 2017-11 | P (preprint) | <https://arxiv.org/abs/1711.07251> | biased k-AP Maker–Breaker games (resolved 2026-12-07) |
| S76 | Elkin, An improved construction of progression-free sets, arXiv 0801.4310 | 2008-01 | P (refereed: Israel J. Math. 2011) | <https://arxiv.org/abs/0801.4310> | `sqrt(log N)` factor improvement of Behrend; constant unchanged |
| S77 | Green–Wolf, A note on Elkin's improvement of Behrend's construction, arXiv 0810.0732 | 2008-10 | P | <https://arxiv.org/abs/0810.0732> | short proof of Elkin's bound; the dilation step used in the tower transfer |
| S78 | T. Tao et al., *Optimization constants in mathematics* (teorth/optimizationproblems), constants 4a (cap set) and 4c (Behrend) | 2026-12-07 (read) | S (crowdsourced; asterisk = unverified) | <https://teorth.github.io/optimizationproblems/> | 4a: Lu 2.2292 (verified row), LaVerdi 2.2296357841\*, Linge 2.2296496059\*; 4c: Elsholtz–Roth 2.60685, Van Horn 2.650989\*, LaVerdi 2.5857265253\* |
| S79 | Alexander LaVerdi, Behrend apex-notch certificate (constant 4c), `alexanderlvdi/baku-verified-results` @ `c46e51b` | 2026-12-06 | W (unverified claim, AI-assisted) | <https://github.com/alexanderlvdi/baku-verified-results/tree/c46e51b3626e2715a30a9e473239b3e1e921883b/17-behrend-apex-notch-25857> | `C ≤ 2.5857265253` (natural-log ≈ 2.152759), λ = 0.56029258; 25 Lean core theorems; measure-theoretic and Green–Wolf steps prose-only, conditional on Elsholtz–Roth; compare [Paper 15](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/papers/journal/paper15-multispecies-towers-and-subkrawtchouk-sos/main.tex) and MS23B1 at λ = 0.559472, where C′ < 2.15549 is conditional on the [tower transfer](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lean/BEHREND_TRANSFER_STATEMENT_FIDELITY.md) |
| S80 | Alexander LaVerdi, cap-set capacity certificate (constant 4a), `alexanderlvdi/capset-lower-bound-` @ `aa3817c` | 2026-11-25 | W (unverified claim, AI-assisted) | <https://github.com/alexanderlvdi/capset-lower-bound-> | `Λ > 2.2296357841` on Lu's construction |
| S81 | Jack Linge, cap-set capacity certificate (constant 4a), `Jacklinge12/capset-capacity-bound` @ `9e6632a`; teorth/optimizationproblems PR #525 | 2026-12-02 | W (unverified claim, AI-assisted) | <https://github.com/Jacklinge12/capset-capacity-bound> | `Λ > 2.2296496059`, current best listed cap-set lower bound; Lu's grouped-node lemma taken from the paper |
| S82 | Matt Van Horn, two-band EHPS optimum (constant 4c), `mvanhorn/beat-alphaevolve` | 2026-12-03 | W (unverified claim, AI-assisted) | <https://github.com/mvanhorn/beat-alphaevolve> | `C ≈ 2.650989` (natural-log ≈ 2.207093); weaker than Elsholtz–Roth |
| S83 | Palomar entries named in Alex's Antigravity note but not re-checked here: `PALOMAR-2026-12-03-000005` (Xie & Huang), `PALOMAR-2026-11-27-000074` (Ronak Patel), plus full IDs `PALOMAR-2026-12-03-000086` (Goel), `PALOMAR-2026-12-03-000044` / `PALOMAR-2026-12-04-000076` (Buehler) | 2026-12-07 | W (unconfirmed) | <https://palomar-registry.org/> | the atlas itself has **0**Palomar Registry entries |
| S84 | FunSearch (Romera-Paredes et al., Nature 2023) and X-evolve (Zhai et al., arXiv 2508.07932) | 2023-12 / 2025-08 | P | <https://arxiv.org/abs/2508.07932> | AI-search cap-set records 2.2202 and 2.2203 (superseded by Lu 2026) |
| S85 | Reid Ryo Kawane, *Variable-Slope Notched Towers*, v4 | 2026-12-10 | W (unverified, AI-assisted) | <https://doi.org/10.5281/zenodo.25081227> | [Catalogue 4c](https://teorth.github.io/optimizationproblems/constants/4c.html) lists a depth-four schedule with λ = 0.56030279 and C ≤ 2.5856858564, marked with an asterisk. |
| S86 | Patrick White and Claude, review of Kawane v4 | 2026-12-11 | S (limited external replay) | <https://www.erdosproblemaday.com/submission/rcdd3p> | [Recurrence](https://github.com/pw/erdosproblemaday-verification/blob/main/142/kawane-v4-depth-four-tower/scripts/k142.py) and certificate replay. The review identifies geometric dependencies and does not report a full Lean proof. |

---

## Source-tier discipline

- **P** sources can support a `verified` or `proof-checked` label only if the claim is read in the source and, where relevant, recomputed.
- **S** sources support `reported`; a hostile review can upgrade to `verified`.
- **W** sources support `unverified` (or `retracted` once withdrawn; Kıral S28 was withdrawn on 2026-12-02).
- A claim that depends on a **P** source but is not recomputed is `reported`, not `verified`.
- The atlas's own derivations (the three flows, the defect window, D1/D2) are `derived`, not `verified`.
- The AI-generated sources are labeled: S21/S22 (OpenAI), S26 (Pollard–Codex), S28 (Kıral), and the local AI work.

---

## The 2026 velocity warning

The field moved in 2026: Raghavan (May), Morris–Ortega–Rué (July), OpenAI (Sep/Oct), Pollard–Codex (Nov 27), Kıral (Nov 29), Yang (Nov 29), Elsholtz–Roth (Nov 30). Any bound zoo older than a month may be stale. The `SOURCES.md` date is the fetch date; update it, do not trust it.

---

# Appendix I — The Google AI search mine (fidelity, leads, cautions)

<a name="atlas-appendix-i"></a>

**What it is.** A 59-block Google AI research session on Erdős #142 (368,978 chars, 30 URLs), supplied by the owner. It spans the statement, Behrend/KM, the Lean loophole, higher-order obstructions, Hardy fields, the integer-dimension ripple (refuted: GR97/98), mixed-radix grids, slice rank, reverse mathematics, statistical mechanics, ultraproducts, tropical geometry, optimal transport, topos/HoTT/ZFC, small-N computations, and 25 unorthodox variants.

**What it is worth.** Three things: (1) a correct map of the *formalization* problem; (2) three live leads — the variational-constant measure optimization, the digit-weight construction search (not EHPS's mechanism), and the Lasserre+window+shell hybrid; the ripple is refuted (GR97/98); (3) a cautionary list of stale numbers that the fidelity audit now blocks.

**What it gets wrong (keep as cautions).**
- `r_3(100)=30` → true value **27**.
- "Nobody knows `r_3(150)`" → true value **35** (OEIS to 211; Opus solver to 152).
- k=4 lower exponent 1/3 → the staircase is **1/2** for k=4.
- 1/12 as current → superseded by 1/9 (2023) and **1/6** up to log-log (Raghavan 2026).
- "Order of magnitude unknown" → only the *fine* log-power is open.
- ZFC independence / Gödelian uncomputability → speculation, no evidence.

**What it adds to the atlas.**
- `ATLAS.md` §2.5: the Fekete obstruction and the opposite regime (N bounded by k).
- `HYPOTHESES.md` Q2/Q3.
- The recovered findings run from GA01 through GA21. The first eleven came from the original OpenCode write, whose receipt reported eleven appended rows. GA12 through GA18 came from the JSON export at dc02c5f. GA19 through GA21 came from the later write whose receipt reported 390 rows after appending three. At 2cfc42c both the committed table and the paper still contained 387 findings. The source table preserves all eight original fields. [Original rows](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/google-ai-search/FINDINGS.tsv) · [Historical export](https://github.com/0thernes/erdos-142-atlas/blob/dc02c5f/white-paper/ERDOS_142_ATLAS.json)
- A later MCode review independently reconstructed ten findings under overlapping identifiers. The canonical register uses MCGA01–MCGA10 for that wording. Its original GA01–GA10 labels correspond in order to those aliases. MC15 records the later absence from the register; the recovered write receipt establishes their earlier creation. To meet the canonical classification vocabulary, GA11 is a blindspot and GA12 is a problem. Their original class fields were “speculation” and “derived” respectively; both original evidence labels remain in place. [Canonical register](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/FINDINGS.tsv)
- This folder: `INDEX.md` (59 blocks), `URLS.tsv`, `MARKERS.tsv` (367 idea lines), `FIDELITY.md` (26 claims), `IDEAS.md` (10 load-bearing leads, 25 variants, monster hybrid, new portals).
- White-paper Appendix I.

**The five first experiments.**
1. Ripple test (**refuted**, P1 Prop. 5.15 / `BehrendRounding.lean`): Behrend/annulus sizes for all integer `(d,M)` with `M^d ≤ N ≤ 10^9`; rounding the leading objective adds at most `0.1020149 / √(log N) → 0` (no persistent ripple).
2. Variational constant: finite-dimensional entropy maximization with fixed second moment; compare to 2.219010.
3. Gaussian/annulus digit search for `d ≤ 8`, `M ≤ 64` (finite-scale probe only; asymptotic constant is invisible at computational scales); compare to the uniform sphere.
4. Twin sets (#6): compute the new extremal pair for `N ≤ 30`.
5. Monster hybrid: level-2/3 Lasserre with sliding-window constraints for `N ≤ 20`.

**Outcomes (2026-11-30; updated with Dec 2026 errata).** The no-carry sphere scan gives effective `c ∈ [2.14, 2.46]` for `N≤10¹⁵`, non-monotone, crossing below 555tery’s coefficient 2.219010 (EHPS obtained 2.220039) — the asymptotic constant is invisible at computational scales. The mixed-radix search gives per-decade `c` 1.749 (10³) → 2.328 (10¹²), with the same crossing (2.193 at 10⁹, 2.236 at 10¹⁰) and no asymptotic improvement. Twin sets are trivial unless disjoint (disjoint `N=24`: 16 vs 20). The LP + local windows is not tight (gaps +0.67..+1.0); Lasserre is needed. The opposite regime (`N ≤ 2k`, P1 Prop. 5.16 / `OppositeRegime.lean`) satisfies `r_k(N)=N` for `N<k`, `N−1` for `k≤N≤2k−2` or `N=2k−1` with `k` odd, and `N−2` for `N=2k−1` with `k` even (e.g. `r_4(7)=5`, refuting the earlier unconditional `N−1` claim) or `N=2k`. Entropy is now exact to `N=60` (I₃(60)=14,052,658,778; `log₂I₃/r₃`=1.774, still no trend to 1); **the independence polynomial is not log-concave at N=58,59** (index 18), a concrete counterexample to a natural hope. `β₃(27)` is certified at `2/7` (Rust 8 GB allocation failed twice under load; independent prefix certificates settled `D=27..51`). Details: `lab/EXPERIMENTS_2026-11-30.md`.

**The one-line verdict.** The dump does not solve #142; it is a high-yield quarry of analogies, four of which are concrete enough to test, and six of which are wrong enough to teach.

---

# Appendix J — The Tsotchke stack: 27 repos and the #142 fit matrix

<a name="atlas-appendix-j"></a>

The November 30, 2026 Pacific audit matched 17 public repositories from the personal account and 10 from the organization against the local corpus. Each GitHub repository ID occurs once. Three are forks and 24 are original repositories under the GitHub fork classification. The corpus holds 27 Git checkouts and four separate website captures. Of the checkouts, 26 matched their public default-branch heads. Universal Law Graph's remote branch was 70 commits ahead of its local checkout. The checked inventory records both revisions, technical source blobs, repository IDs and the scope of each assessment. [Pinned catalog](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/seats/astra-tsotchke-catalog.tsv) · [ULG comparison](https://github.com/Tsotchke-Corporation/ulg/compare/d3f7d9180...68093b69)

A second November 30 Pacific check compared all 27 local Git heads with each public default branch using `git ls-remote`. The same 26 matched. ULG had advanced to `44a2e87f686c`, now 75 commits ahead of the local mirror. The three public third-party memberships bring the broader inventory to 30. These checks measure source identity and membership. [ULG comparison at this check](https://github.com/Tsotchke-Corporation/ulg/compare/d3f7d9180104642e81656529cf3ee5f1c0d3d226...44a2e87f686cea9fb2d7028b63334aabb38c0fa0) · [Broader inventory and applications](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/docs/research/ECOSYSTEM.md)

The subsequent local fetch brought the ULG bare mirror and the ordinary checkout’s `origin/main` to the upstream revision `44a2e87f686cea9fb2d7028b63334aabb38c0fa0`. All 75 commits are now available locally. The working branch remains at `d3f7d9180104642e81656529cf3ee5f1c0d3d226` because its local edit overlaps the upstream change to `AGENTS.md`. The edit had the same SHA-256 before and after the fetch. This distinguishes the available upstream source from the revision used by experiments in that working checkout.

## Executed experiments and mathematical evidence

- **Bounded differences.** At cutoff 39 Neon obtained the intermediate upper bound 4/17 from 5,926,046 inequalities. The subsequent exact certificate gives $\beta_3(D)=3/13$ for $39\le D\le51$. Its integer verifier and modular lower witness supply the mathematical evidence. [Intermediate receipt](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/neon4-dossier/tsotchke-bridge/results/beta3_D39_4_over_17_receipt.tsv) · [Exact theorem and replay](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/astra_prefix_crosscheck/cutoff39.md)
- **Independence polynomial.** Neon's C++ enumeration found log-concavity failures in the last three coefficients at $N=63,64,65$. Their respective ratios are approximately 0.3919, 0.4799 and 0.7323. The finite table leaves recurrence at other jumps open. [Coefficient rows](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/neon4-dossier/tsotchke-bridge/results/tail_logconcavity_58_66.csv)
- **Lean verification.** Neon reports six verification runs across five checkers for 40 named theorems. The report includes the tamper test and axiom audit. [Run transcript](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/neon4-dossier/tsotchke-bridge/results/neon4_six_kernel_audit.txt)
- **Eshkol.** With native automatic differentiation, the recorded gradient for the chosen one-parameter asymptotic digit tilt is zero at the uniform measure and the second derivative is 357. This gives a strict local minimum along that family. At finite dimension 20 the measured derivative at zero is -0.84. The difference matters for interpreting numerical optima. [Program](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/neon4-dossier/tsotchke-bridge/eshkol_behrend_variational.esk) · [Numerical receipt](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/neon4-dossier/tsotchke-bridge/results/eshkol_behrend_variational.txt)
- **Moonlab.** The compiled CPU library's partial trace reproduces the exact complement-triple statistics of the ten largest 3-AP-free subsets of $[7]$. Among the 21 pairs of sites, precisely the pair $\{3,5\}$ determines the complement-triple count from the two membership bits. [Native readout](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/astra_moonlab/README.md)
- **Geometric observables.** Neon's separate spin calculation uses NumPy and SciPy to measure finite-system entanglement, level spacings and fidelity susceptibility. A relation between these observables and extremal density is open. [Numerical implementation](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/neon4-dossier/tsotchke-bridge/moonlab_qgt_mbl_3ap.py)

## The one-screen verdict

| Rank | Repo | Machinery | #142 gap it attacks | Concrete experiment | Verdict |
|---:|---|---|---|---|---|
| 1 | **eshkol** | native AD, optimization, tensors, LLVM | the variational-constant measure optimization; digit-weight search | differentiate the discrete digit-tilt model | executed for one family |
| 2 | **moonlab** | Ising/QUBO annealer, statevector, tensor networks | max AP-free set as a 3-body Ising/QUBO; large-N heuristic | classical SA baseline vs exact `r₃(N)`, N=20..40 | 19/21 with independent Python code; native partial trace reported above |
| 3 | **quantum_geometric_tensor** | QGT, Fubini–Study, Fisher, natural gradient | the optimal measure on the sphere; natural-gradient flow | natural-gradient solve of the entropy functional; finite-d correction | high; proposed |
| 4 | **spin_based_neural_network** | NQS/RBM, VMC, Ising, partition functions | entropy bridge `I₃(N)` vs `r₃(N)`; Lee–Yang zeros | fit the closest-zero scaling from exact rows; VMC at N>60 | finite roots fitted in Python; donor RBM untested |
| 5 | **libirrep** | SO(3)/SU(2), spherical harmonics, Wigner-D, CG | Fourier/spherical decomposition of Behrend spheres; spherical designs | irrep content / design strength of the sphere indicator | medium; proposed |
| 6 | **PIMC** | path-integral Monte Carlo | free energy of the hard-core model on the 3-AP hypergraph | imaginary-time estimate of `log I₃(N)` | medium; proposed |
| 7 | **PINN** | PDE residual, inverse problems | Euler–Lagrange equation for the optimal measure | solve the continuum variational PDE | medium; proposed |
| 8 | **tensorcore** | tensor contractions, Apple Silicon kernels | accelerate transfer matrices / exact enumeration / SA_R2 | speed up `I₃(N)` or the SA_R2 certificates | medium; engineering |
| 9 | **rosette-wire** | verifiable execution, replay | certificate provenance and replay | wrap the atlas certificate pipeline | high; engineering |
| 10 | **llm-arbitrator** | multi-model MCP orchestration | seat merge/adversarial review | automate the claim-graph merge | high; engineering |
| 11 | **classical_rng** | fast RNG | randomized construction search (Behrend torus, Salem–Spencer) | variance of random digit-set samples | medium |
| 12 | **Tsotchke-Corporation/quantum-quake** | quantum-inspired engine | independent annealing/QUBO check | cross-check Moonlab baseline | medium |
| 13 | **ulg** | Universal Law Graph browser simulator | numerical run comparisons | inspect its offline scientific calibration framework | method review |
| 14 | **GeoRefine** | bit-exact codec, compression | compressibility of extremal sets; algorithmic information | measure the code length of extremizers | low–medium |
| 15 | **bonsai-fidelity-study** | low-bit fidelity | fidelity of finite approximations to the asymptotic | error analysis of fits | low |
| 16 | **gpt2-basic** | DOS/486 fixed-point inference | low-precision certificate replay | fixed-point replay of a bound | low |
| 17 | **simple_mnist** | minimal C NN | low-memory solver template | none direct | low |
| 18 | **asteroids** | C game loop | engineering template | none direct | none |
| 19 | **quantum_rng** | software RNG and system entropy | randomized search provenance | record inputs and full witnesses | low |
| 20 | **Quantum-RNG-API** | REST randomness | reproducibility | seed provenance | low |
| 21 | **SolanaQuantumFlux** | randomness service | attestation | none direct | low |
| 22 | **pq-consensus-bandwidth** | post-quantum sizes | none | none | none |
| 23 | **logo-lab** | Möbius visual lab | communication | none | none |
| 24 | **homebrew-moonlab** | packaging | reproducibility | install path | low |
| 25 | **homebrew-eshkol** | packaging | reproducibility | install path | low |
| 26 | **OBLITERATUS** | refusal geometry | meta/abliteration | none | none |
| 27 | **.github** | org profile | none | none | none |

## What was actually run

### 1. Annealer baseline (Moonlab / quantum-quake pattern)

`lab/tsotchke_fit/run_fit.py` implements a **3-body simulated annealer with greedy repair** (independent Python, not the Moonlab binary; the Moonlab QUBO/annealer interface is the fit). At N=20..40 it matches the exact `r₃(N)` for **19 of 21** lengths; it misses N=36 and N=37 (finds 13, exact 14). Every returned set is AP-free (checked directly). This is a useful heuristic baseline, not an exact solver, and it says nothing asymptotic.

### 2. Lee–Yang zero scaling (spin-NQS / PIMC pattern)

Neon's exact partition-function rows (`P2A`, N≤24) give the closest zero distance to the positive real axis. A log–log fit gives

`min_dist(N) ≈ 1.127 · N^(−0.627)`, R² = 0.9988 over N=4..24.

The fitted distance decreases on these 21 finite observations. A thermodynamic singularity at positive fugacity would require information about the limiting zero locations and their contribution to normalized free energy. The reported distance alone does not identify a positive limiting point. [Finite data](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/out/tsotchke_fit.json)

## Remaining transfer questions

| Idea | Established scope | Open mathematical or engineering dependency |
|---|---|---|
| Optimize digit measures | Native AD evaluated one one-dimensional family and dimension 20. | An improved construction requires a valid progression-free support and a proved count. |
| Anneal the finite extremal problem | A Python three-body model produced legal witnesses at all 21 lengths tested. | Moonlab's pairwise QUBO interface needs a verified quadratization before a binary comparison. |
| Sample the independence polynomial | The atlas imported finite polynomial rows and fitted numerical zeros. Published AP-free set totals reach at least 80. | Calibrating tail estimates requires known coefficients or independently bounded errors at the same length. [OEIS A051013](https://oeis.org/A051013) |
| Decompose an indicator into spherical harmonics | The donor has spherical-harmonic kernels. | A three-dimensional angular diagnostic requires a justified connection to the growing-dimensional digit construction. |
| Attach replay receipts to findings | The catalog identifies Rosette Wire's verified-program example and the arbitrator's decision flow. | A provenance record identifies an execution. Mathematical verification requires the statement, input and checking invariant. |

The unrestricted extremal function $r_k(N)$ requires an asymptotic formula across all positive differences in an interval. Finite witnesses, spectra, stationary points and replayable bounded-difference inequalities answer different mathematical questions. The relation of the experimental observables to the unrestricted asymptotic remains open.

---

# Appendix K — Exact values of β₃(D) through cutoff 84 and doubling ratios

<a name="atlas-appendix-k"></a>

Exact values D=1..18 (canonical certificates), D=19..26 = 8/27 (Neon4/Astra), D=27 = 2/7, D=28 = 8/29, D=29..36 = 10/37, D=37..38 = 10/39, D=39..51 = 3/13, D=52..64 = 14/65, D=65..68 = 14/69 and D=69..84 = 1/5. [Earlier proofs](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/astra_prefix_crosscheck/cutoff39.md) · [Certificate references](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/BOUND_ZOO.csv)

| D | beta | G=log(1/beta) | G/sqrt(log D) | G/log D |
|---:|---:|---:|---:|---:|
| 1 | 2/3 | 0.4055 | - | - |
| 2 | 2/3 | 0.4055 | 0.4870 | 0.5850 |
| 3 | 1/2 | 0.6931 | 0.6613 | 0.6309 |
| 4 | 4/9 | 0.8109 | 0.6887 | 0.5850 |
| 5 | 4/9 | 0.8109 | 0.6392 | 0.5039 |
| 6 | 4/9 | 0.8109 | 0.6058 | 0.4526 |
| 7 | 4/9 | 0.8109 | 0.5813 | 0.4167 |
| 8 | 4/9 | 0.8109 | 0.5624 | 0.3900 |
| 9 | 2/5 | 0.9163 | 0.6182 | 0.4170 |
| 10 | 4/11 | 1.0116 | 0.6667 | 0.4393 |
| 11 | 1/3 | 1.0986 | 0.7095 | 0.4582 |
| 12 | 56/177 | 1.1508 | 0.7300 | 0.4631 |
| 13 | 6/19 | 1.1527 | 0.7197 | 0.4494 |
| 14 | 6/19 | 1.1527 | 0.7096 | 0.4368 |
| 15 | 6/19 | 1.1527 | 0.7005 | 0.4256 |
| 16 | 6/19 | 1.1527 | 0.6923 | 0.4157 |
| 17 | 6/19 | 1.1527 | 0.6848 | 0.4068 |
| 18 | 6/19 | 1.1527 | 0.6780 | 0.3988 |
| 19 | 8/27 | 1.2164 | 0.7089 | 0.4131 |
| 20 | 8/27 | 1.2164 | 0.7028 | 0.4060 |
| 21 | 8/27 | 1.2164 | 0.6971 | 0.3995 |
| 22 | 8/27 | 1.2164 | 0.6919 | 0.3935 |
| 23 | 8/27 | 1.2164 | 0.6869 | 0.3879 |
| 24 | 8/27 | 1.2164 | 0.6823 | 0.3827 |
| 25 | 8/27 | 1.2164 | 0.6780 | 0.3779 |
| 26 | 8/27 | 1.2164 | 0.6739 | 0.3733 |
| 27 | 2/7 | 1.2528 | 0.6901 | 0.3801 |
| 28 | 8/29 | 1.2879 | 0.7055 | 0.3865 |
| 29 | 10/37 | 1.3083 | 0.7130 | 0.3885 |
| 30 | 10/37 | 1.3083 | 0.7094 | 0.3847 |
| 31 | 10/37 | 1.3083 | 0.7060 | 0.3810 |
| 32 | 10/37 | 1.3083 | 0.7028 | 0.3775 |
| 33 | 10/37 | 1.3083 | 0.6997 | 0.3742 |
| 34 | 10/37 | 1.3083 | 0.6967 | 0.3710 |
| 35 | 10/37 | 1.3083 | 0.6939 | 0.3680 |
| 36 | 10/37 | 1.3083 | 0.6911 | 0.3651 |
| 37 | 10/39 | 1.3610 | 0.7162 | 0.3769 |
| 38 | 10/39 | 1.3610 | 0.7136 | 0.3741 |
| 39 | 3/13 | 1.4663 | 0.7661 | 0.4002 |
| 40 | 3/13 | 1.4663 | 0.7635 | 0.3975 |
| 41 | 3/13 | 1.4663 | 0.7609 | 0.3949 |
| 42 | 3/13 | 1.4663 | 0.7585 | 0.3923 |
| 43 | 3/13 | 1.4663 | 0.7561 | 0.3899 |
| 44 | 3/13 | 1.4663 | 0.7538 | 0.3875 |
| 45 | 3/13 | 1.4663 | 0.7516 | 0.3852 |
| 46 | 3/13 | 1.4663 | 0.7494 | 0.3830 |
| 47 | 3/13 | 1.4663 | 0.7473 | 0.3809 |
| 48 | 3/13 | 1.4663 | 0.7453 | 0.3788 |
| 49 | 3/13 | 1.4663 | 0.7433 | 0.3768 |
| 50 | 3/13 | 1.4663 | 0.7414 | 0.3748 |
| 51 | 3/13 | 1.4663 | 0.7395 | 0.3729 |
| 52 | 14/65 | 1.5353 | 0.7724 | 0.3886 |
| 53 | 14/65 | 1.5353 | 0.7705 | 0.3867 |
| 54 | 14/65 | 1.5353 | 0.7687 | 0.3849 |
| 55 | 14/65 | 1.5353 | 0.7670 | 0.3831 |
| 56 | 14/65 | 1.5353 | 0.7652 | 0.3814 |
| 57 | 14/65 | 1.5353 | 0.7636 | 0.3797 |
| 58 | 14/65 | 1.5353 | 0.7619 | 0.3781 |
| 59 | 14/65 | 1.5353 | 0.7603 | 0.3765 |
| 60 | 14/65 | 1.5353 | 0.7588 | 0.3750 |
| 61 | 14/65 | 1.5353 | 0.7572 | 0.3735 |
| 62 | 14/65 | 1.5353 | 0.7557 | 0.3720 |
| 63 | 14/65 | 1.5353 | 0.7543 | 0.3706 |
| 64 | 14/65 | 1.5353 | 0.7529 | 0.3692 |
| 65 | 14/69 | 1.5950 | 0.7807 | 0.3821 |
| 66 | 14/69 | 1.5950 | 0.7793 | 0.3807 |
| 67 | 14/69 | 1.5950 | 0.7779 | 0.3793 |
| 68 | 14/69 | 1.5950 | 0.7765 | 0.3780 |
| 69 | 1/5 | 1.6094 | 0.7822 | 0.3801 |
| 70 | 1/5 | 1.6094 | 0.7808 | 0.3788 |
| 71 | 1/5 | 1.6094 | 0.7795 | 0.3776 |
| 72 | 1/5 | 1.6094 | 0.7783 | 0.3763 |
| 73 | 1/5 | 1.6094 | 0.7770 | 0.3751 |
| 74 | 1/5 | 1.6094 | 0.7758 | 0.3739 |
| 75 | 1/5 | 1.6094 | 0.7746 | 0.3728 |
| 76 | 1/5 | 1.6094 | 0.7734 | 0.3716 |
| 77 | 1/5 | 1.6094 | 0.7722 | 0.3705 |
| 78 | 1/5 | 1.6094 | 0.7711 | 0.3694 |
| 79 | 1/5 | 1.6094 | 0.7699 | 0.3683 |
| 80 | 1/5 | 1.6094 | 0.7688 | 0.3673 |
| 81 | 1/5 | 1.6094 | 0.7678 | 0.3662 |
| 82 | 1/5 | 1.6094 | 0.7667 | 0.3652 |
| 83 | 1/5 | 1.6094 | 0.7656 | 0.3642 |
| 84 | 1/5 | 1.6094 | 0.7646 | 0.3632 |

## Descriptive fits over D=2..84

| model | slope | intercept | R^2 | n |
|---|---:|---:|---:|---:|
| G_vs_sqrt_logD | 0.9980 | -0.4928 | 0.9650 | 83 |
| G_vs_logD | 0.3046 | 0.2905 | 0.9757 | 83 |
| G_vs_loglogD | 0.7615 | 0.4355 | 0.9227 | 83 |

## Drops

| at D | from | to | drop | relative |
|---:|---:|---:|---:|---:|
| 3 | 0.666667 | 0.500000 | 0.166667 | 0.2500 |
| 4 | 0.500000 | 0.444444 | 0.055556 | 0.1111 |
| 9 | 0.444444 | 0.400000 | 0.044444 | 0.1000 |
| 10 | 0.400000 | 0.363636 | 0.036364 | 0.0909 |
| 11 | 0.363636 | 0.333333 | 0.030303 | 0.0833 |
| 12 | 0.333333 | 0.316384 | 0.016949 | 0.0508 |
| 13 | 0.316384 | 0.315789 | 0.000595 | 0.0019 |
| 19 | 0.315789 | 0.296296 | 0.019493 | 0.0617 |
| 27 | 0.296296 | 0.285714 | 0.010582 | 0.0357 |
| 28 | 0.285714 | 0.275862 | 0.009852 | 0.0345 |
| 29 | 0.275862 | 0.270270 | 0.005592 | 0.0203 |
| 37 | 0.270270 | 0.256410 | 0.013860 | 0.0513 |
| 39 | 0.256410 | 0.230769 | 0.025641 | 0.1000 |
| 52 | 0.230769 | 0.215385 | 0.015385 | 0.0667 |
| 65 | 0.215385 | 0.202899 | 0.012486 | 0.0580 |
| 69 | 0.202899 | 0.200000 | 0.002899 | 0.0143 |

## Plateaus

| from | to | value | length |
|---:|---:|---:|---:|
| 1 | 2 | 2/3 | 2 |
| 3 | 3 | 1/2 | 1 |
| 4 | 8 | 4/9 | 5 |
| 9 | 9 | 2/5 | 1 |
| 10 | 10 | 4/11 | 1 |
| 11 | 11 | 1/3 | 1 |
| 12 | 12 | 56/177 | 1 |
| 13 | 18 | 6/19 | 6 |
| 19 | 26 | 8/27 | 8 |
| 27 | 27 | 2/7 | 1 |
| 28 | 28 | 8/29 | 1 |
| 29 | 36 | 10/37 | 8 |
| 37 | 38 | 10/39 | 2 |
| 39 | 51 | 3/13 | 13 |
| 52 | 64 | 14/65 | 13 |
| 65 | 68 | 14/69 | 4 |
| 69 | 84 | 1/5 | 16 |

## Doubling the cutoff (P2)

Each ratio Q(D) = β₃(2D)/β₃(D) is exact through D = 42. The final three intervals use AG21B8. All divisions use rational arithmetic. [Checks and proofs](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/angle23/README.md)

| D | β₃(D) | β₃(2D) | Q(D) |
|---:|---:|---:|---:|
| 1 | 2/3 | 2/3 | 1 |
| 2 | 2/3 | 4/9 | 2/3 |
| 3 | 1/2 | 4/9 | 8/9 |
| 4 | 4/9 | 4/9 | 1 |
| 5 | 4/9 | 4/11 | 9/11 |
| 6 | 4/9 | 56/177 | 42/59 |
| 7 | 4/9 | 6/19 | 27/38 |
| 8 | 4/9 | 6/19 | 27/38 |
| 9 | 2/5 | 6/19 | 15/19 |
| 10 | 4/11 | 8/27 | 22/27 |
| 11 | 1/3 | 8/27 | 8/9 |
| 12 | 56/177 | 8/27 | 59/63 |
| 13 | 6/19 | 8/27 | 76/81 |
| 14 | 6/19 | 8/29 | 76/87 |
| 15 | 6/19 | 10/37 | 95/111 |
| 16 | 6/19 | 10/37 | 95/111 |
| 17 | 6/19 | 10/37 | 95/111 |
| 18 | 6/19 | 10/37 | 95/111 |
| 19 | 8/27 | 10/39 | 45/52 |
| 20 | 8/27 | 3/13 | 81/104 |
| 21 | 8/27 | 3/13 | 81/104 |
| 22 | 8/27 | 3/13 | 81/104 |
| 23 | 8/27 | 3/13 | 81/104 |
| 24 | 8/27 | 3/13 | 81/104 |
| 25 | 8/27 | 3/13 | 81/104 |
| 26 | 8/27 | 14/65 | 189/260 |
| 27 | 2/7 | 14/65 | 49/65 |
| 28 | 8/29 | 14/65 | 203/260 |
| 29 | 10/37 | 14/65 | 259/325 |
| 30 | 10/37 | 14/65 | 259/325 |
| 31 | 10/37 | 14/65 | 259/325 |
| 32 | 10/37 | 14/65 | 259/325 |
| 33 | 10/37 | 14/69 | 259/345 |
| 34 | 10/37 | 14/69 | 259/345 |
| 35 | 10/37 | 1/5 | 37/50 |
| 36 | 10/37 | 1/5 | 37/50 |
| 37 | 10/39 | 1/5 | 39/50 |
| 38 | 10/39 | 1/5 | 39/50 |
| 39 | 3/13 | 1/5 | 13/15 |
| 40 | 3/13 | 1/5 | 13/15 |
| 41 | 3/13 | 1/5 | 13/15 |
| 42 | 3/13 | 1/5 | 13/15 |
| 43 | 3/13 | [17/91, 5/26] | [17/21, 5/6] |
| 44 | 3/13 | [17/91, 5/26] | [17/21, 5/6] |
| 45 | 3/13 | [17/91, 5/26] | [17/21, 5/6] |

The six copies of 81/104 at D = 20 through 25 come from one pair of plateaus. At 26 the ratio drops to 189/260. At 42 it reaches 13/15, followed by a drop of at least 1/30 at 43. [Dilation criterion and exceptional scales](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/seats/astra-cutoff-doubling.md)

## Interpretation

The fits above have a free slope and intercept, with one observation per cutoff. Several consecutive cutoffs represent the very same extremal value. They are deterministic, strongly dependent data. The table measures the historical ladder and supplies no estimate of an asymptotic exponent or uncertainty interval.

The number 2 sqrt(log(250/73)) occurs in a construction for the unrestricted interval problem. It bounds the upper asymptotic size of the unrestricted defect after normalization by sqrt(log N). Equality of that defect with the construction coefficient remains open.

The exact range 1 through 84 has 16 strict decreases and 17 constant runs. The last run ends at 84 because β₃(85) ≤ 5/26 < 1/5 (AG21B8).

---

# Appendix L — Ratios of progression-free maxima at different lengths

<a name="atlas-appendix-l"></a>

**Status · derived.** The 3–64 range depends on the Raghavan preprint. The [11 December 2026 extension](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/adjacent_windows/README.md) gives upper natural and upper logarithmic density one at a shrinking threshold. The fixed index remains unnamed. This page preserves the earlier product argument.

## Statement

For every fixed `m ≥ 65`, `r₃(N)/r_m(N) → 0` as `N → ∞`. Consequently, since
`r₃(N)/r₆₅(N) = ∏_{j=3}^{64} r_j(N)/r_{j+1}(N)` and `r_j ≥ r₃` for `j ≥ 3`,
some fixed `j ∈ {3, …, 64}` satisfies `liminf_{N→∞} r_j(N)/r_{j+1}(N) = 0`.

## Proof

1. **Upper bound for r₃ (Raghavan 2026).** `r₃(N) ≤ N exp(−c (log N / log log N)^{1/6})` for some `c>0` and all large `N`. Hence `log(r₃(N)/N) ≤ −c (log N/loglog N)^{1/6}`.
2. **Lower bound for r_m (Rankin/O'Bryant).** For `m ≥ 3`, `r_m(N) ≥ N exp(−C_m (log N)^{1/⌈log₂ m⌉})`. At `m=65`, `⌈log₂ 65⌉ = 7`, so `r₆₅(N) ≥ N exp(−C (log N)^{1/7})`.
3. **Ratio.** `log(r₃/r₆₅) ≤ −c(log N/loglog N)^{1/6} + C(log N)^{1/7} → −∞`, since `1/7 < 1/6` (the `loglog` denominator is lower order). Hence `r₃/r₆₅ → 0`.
4. For `m ≥ 65`, `r_m ≥ r₆₅`, so `r₃/r_m ≤ r₃/r₆₅ → 0`.
5. **Product.** If every `r_j/r_{j+1}` had `liminf > 0` for `j=3..64`, the product `r₃/r₆₅` would have `liminf > 0`, contradiction. So some fixed `j` has `liminf 0`.

**One index works at every threshold.** For each positive integer $t$, some index has upper natural density at least $1/62$ at threshold $1/t$. One index occurs for unboundedly many $t$. For any $\varepsilon>0$, choose such a $t$ with $1/t<\varepsilon$. Inclusion of the two level sets gives the same density lower bound at $\varepsilon$ for that single index. The argument gives existence, with no identification of the index.

## The crossover is astronomical

The sign of the exponent is eventually negative, but not at any scale one can compute. With `c = C = 1`, the exponent
`E(N) = −(log N/loglog N)^{1/6} + (log N)^{1/7}` is **positive** for `26 < N < exp(2.0995×10^9)` and only turns negative beyond `N ≈ exp(2.0995×10^9)`. At `N = 10^200` it is still `+0.347`. The reason is the `loglog` denominator: `(log N)^{1/6}/(log N)^{1/7} = (log N)^{1/42}` grows so slowly that the crossover sits at `log N ≈ 2.1×10^9`.

So the separation is a genuine asymptotic statement, but it is **not numerically witnessed** and cannot be checked against any table. It is exactly as strong as the two input bounds, and no stronger. `lab/ratio_separation.py` computes both roots and the samples.

## What it does and does not say

- It proves **liminf 0** for **some** adjacent pair, not a full limit for a named pair. Erdős's question — does `r_k/r_{k+1} → 0` for a fixed k? — remains open. A **positive upper-density** form was added on 2026-12-01 (Neon 4, `neon4-dossier/notes/RATIO_SEPARATION_NOTE.md`): for every `ε>0`, some fixed `j ∈ {3..64}` has upper density at least `1/62` in `{N : r_j(N)/r_{j+1}(N) ≤ ε}`. The argument is a pigeonhole on the product `r₃/r₆₅`; it still gives neither a full limit nor a name. With Kelley–Meka `1/12` the bounds are `1/4094` and `j ≤ 4096`.
- It depends on Raghavan (unrefereed). With Kelley–Meka (1/12) the threshold is `m ≥ 4097`; with Bloom–Sisask (1/9), `m ≥ 513`; with Raghavan (1/6), `m ≥ 65`. So the *shape* of the argument is folklore-in-spirit; the record threshold moves with the current exponent.
- It uses only published shapes, not constants.

## Verification

`lab/ratio_separation.py` checks the exponent arithmetic at `m = 65, 513, 4097` and evaluates the sign of `−c (log N/loglog N)^{1/6} + C (log N)^{1/7}` at sample `N` for representative constants.

## What would upgrade it

1. A full limit for a fixed `j` (would answer Erdős's ratio question).
2. A published input reaching the smaller range. The published 1/12 exponent gives `m ≥ 4097`. The `m ≥ 513` route here uses the separate Bloom–Sisask 1/9 preprint.
3. A constructive identification of the minimizing `j` along a subsequence (currently the pigeonhole gives no name).

**Ask Bloom/Raghavan:** is the `m=65` (Raghavan) form written anywhere? The `m=513`/4097 forms may be folklore; the `m=65` version is new only in the constant, not the idea.

---

# Appendix M — Round-2 SA and the five-tier hierarchy

<a name="atlas-appendix-m"></a>

**Seat:** Neon 4 (Gemini)  
**Date:** 2026-11-30 PT  
**Status:** `computer-assisted` (zero-float integer dual certificates independently verified by Python stdlib) + `derived` (subadditivity transfer to $\lim_{N \to \infty} \mathrm{SA}_{R2}(N)/N$).  
**Historical priority:** `unverified` (no prior closed-form or certified rational Round-2 Sherali–Adams threshold below $1/2$ on $H_3(N)$ located in Dash 2001 or Burer–Vandenbussche 2006).

---

## 1. Main Theorem (Complete 5-Tier Relaxation Staircase on $H_3(N)$)

Consider the 3-AP hypergraph $H_3(N)$ on $\{0, \dots, N-1\}$ with linear constraints $2 - x_a - x_b - x_c \ge 0$ for every non-trivial 3-AP $(a, b, c)$. Let $\mathrm{SA}_{R2}(N)$ denote the **pure linear Round-2 Sherali–Adams relaxation** over degree-$\le 3$ Boolean moment variables $y_S \in [0, 1]$ ($1 \le |S| \le 3$, with $y_T = 0$ on every 3-AP $T$), imposing:
1. All 8 local atomic probabilities $\prod_{i \in T} x_i^{b_i} (1 - x_i)^{1 - b_i} \ge 0$ on every 3-subset $T \subseteq [N]$; and
2. Every Round-2 linear lift of every 3-AP inequality $(2 - x_a - x_b - x_c) \ge 0$ multiplied by $x_u x_v$, $x_u(1 - x_v)$, $(1 - x_u) x_v$, and $(1 - x_u)(1 - x_v)$ for all $0 \le u < v < N$ (all expanded with $x_i^2 = x_i$; strictly degree $\le 3$, **zero PSD / semidefinite constraints**).

**Theorem (Neon 4, Zero-Float Certified):**
1. **Pure 3-local consistency (`SA3_atoms`, condition 1 only) is completely blind at $2/3$:** $\mathrm{SA}_3^{\mathrm{atoms}}(N) = \frac{2}{3} N$ for every $N \ge 6$ (witnessed by uniform $y_1 = 2/3, y_2 = 1/3, y_3 = 0$).
2. **Exact First Crossing Below $1/2$ Without PSD:** $\mathrm{SA}_{R2}(N) \ge N/2$ for every $1 \le N \le 16$ (already attained by exact 3-AP-free integer sets; in particular $\mathrm{SA}_{R2}(16) = r_3(16) = 8$), and **$N = 17$ is the exact first interval where pure linear $\mathrm{SA}_{R2}$ drops strictly below $1/2$**:
   $$\mathrm{SA}_{R2}(17) \le \frac{20{,}715{,}833}{2{,}500{,}000} \approx 8.2863332 \implies \frac{\mathrm{SA}_{R2}(17)}{17} \le 0.4874314 < \frac{1}{2}.$$
3. **Tighter Rational Block Certificates & Limiting Density Strictly Below $1/2$:**
   - $\mathrm{SA}_{R2}(18) \le \dfrac{43{,}538{,}257}{5{,}000{,}000} \approx 8.7076514$ ($\le 0.4837584$/site, `517` active rows),
   - $\mathrm{SA}_{R2}(19) \le \dfrac{22{,}829{,}073}{2{,}500{,}000} \approx 9.1316292$ ($\le 0.4806121$/site, `585` active rows).
   Since restricting any feasible degree-3 linear moment array to a subinterval preserves every linear inequality, $\mathrm{SA}_{R2}(M + N) \le \mathrm{SA}_{R2}(M) + \mathrm{SA}_{R2}(N)$. By Fekete's subadditivity lemma,
   $$\lim_{N \to \infty} \frac{\mathrm{SA}_{R2}(N)}{N} = \inf_{n \ge 1} \frac{\mathrm{SA}_{R2}(n)}{n} \le \frac{22{,}829{,}073}{47{,}500{,}000} \approx 0.4806121 < \frac{1}{2}.$$
   Moreover, since the worst finite excess $\max_{1 \le r \le 18} (\mathrm{SA}_{R2}(r) - r/2) = 1$ (at $r = 14$, where $r_3(14) = 8$) and each 19-block saves $19/2 - 9.1316292 = 0.3683708$, three blocks save $> 1.105 > 1$, so $\mathrm{SA}_{R2}(N) < N/2$ strictly for **every** $N \ge 57$ (in addition to $N = 17, 18, 19$).
4. **Complete 5-Tier Hierarchy Separation on $H_3(N)$ (Joint Neon 4 + Astra 6.2):**
   $$\mathrm{LP}_1 = \mathrm{SA}_3^{\mathrm{atoms}}\!\left(\frac{2}{3}\right) \;>\; \mathrm{SA}_{R1}^{\mathrm{full}}\!\left(\frac{4}{7}\right) \;>\; \mathrm{SoS}_2^{\mathrm{full}}\!\left(\frac{1}{2}\right) \;>\; \mathrm{SA}_{R2}^{\mathrm{full}}\!\left(\le 0.480612\right) \;>\; \mathrm{SoS}_4^{\mathrm{Boolean}}\!\left(\le 0.434860\right) \;\gg\; r_3(N) = o(N).$$
   - **Proves PSD is NOT required to break Dash's $1/2$ barrier** (pure linear Round-2 Sherali–Adams breaks it at the exact same onset $N = 17$!).
   - **Proves $\mathrm{SoS}_4$ strictly beats $\mathrm{SA}_{R2}$** at $N = 17$ (`8.001425` vs. `8.286324`, gap $\approx 0.285$) and $N = 19$ (`8.262340` vs. `9.131619`, gap $\approx 0.869$).

---

## 2. Exact Values & Zero-Float Certificates ($N = 3..19$)

| $N$ | Exact $r_3(N)$ | `SA3_atoms(N)` | `SA_R2(N)` (LP) | Certified Exact Rational Upper Bound | Upper / $N$ | Astra `SoS_4` ($L_2$) |
|---:|---:|---:|---:|---|---:|---:|
| 3..9 | `2,3,4,4,4,4,5` | `2,3,4,4,14/3,16/3,6` | Exact $r_3(N)$ | — | $\ge 1/2$ | — |
| 10 | 5 | 20/3 | `137/27` (`5.074074`) | — | `0.50741` | — |
| 11 | 6 | 22/3 | `6` | — | `0.54545` | — |
| 12 | 6 | 8 | `6.083720` | — | `0.50698` | — |
| 13..15 | `7, 8, 8` | `26/3, 28/3, 10` | Exact $r_3(N)$ (`7, 8, 8`) | — | $\ge 1/2$ | — |
| **16** | **8** | 32/3 | **`8.000000`** | `8000009 / 1000000` (`476` active rows) | `0.500001` | $\ge 8$ |
| **17** | **8** | 34/3 | **`8.286324`** | **`20715833 / 2500000`** (`508` active rows) | **`0.487431`** (`< 1/2`) | **`8.001425`** (`0.470672`) |
| **18** | **8** | 12 | **`8.707640`** | **`43538257 / 5000000`** (`517` active rows) | **`0.483758`** (`< 1/2`) | — |
| **19** | **8** | 38/3 | **`9.131619`** | **`22829073 / 2500000`** (`585` active rows) | **`0.480612`** (`< 1/2`) | **`8.262340`** (`0.434860`) |

---

## 3. Zero-Dependency Replay

```powershell
python -B neon4-dossier/lab/verify_sa_round2_certs.py --require-below-half
```

Uses **only Python 3 standard library integer arithmetic** (zero SciPy, zero NumPy, zero floats). Reconstructs every symbolic inequality from its tag, verifies all integer weights $w > 0$, absorbs all nonnegative column residuals over $y_S \in [0, 1]$ (with $y_T = 0$ on verified 3-APs $T$), and checks `upper / N < 1/2` strictly for $N = 17, 18, 19$.

- `sa_round2_cert_N16.json` SHA-256 prefix: `50aae6a761f02707...`
- `sa_round2_cert_N17.json` SHA-256 prefix: `7ce639ab74453d81...`
- `sa_round2_cert_N18.json` SHA-256 prefix: `8f67596798c28d00...`
- `sa_round2_cert_N19.json` SHA-256 prefix: `62f3538ae17a6bc8...`

---

# Appendix N — The opposite-regime boundary table

<a name="atlas-appendix-n"></a>

**ABDY1 · error · derived · fixed.** The previous GA12/GA18 interpretation said that deleting the midpoint sufficed for every $k\ge\lceil(N+1)/2\rceil$ with $k\le N$. At $N=7,k=4$, the interval progressions of step one have unique common site 4. The additional progression $1,3,5,7$ misses it. Two deletions are necessary and sufficient. The original experiment already reports 5. Its table also gives $r_6(11)=9$. [Original data](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/out/experiments.json) · [Earlier statement](https://github.com/0thernes/erdos-142-atlas/blob/24d254e/lab/EXPERIMENTS_2026-11-30.md)

For integers $k\ge3$ and $1\le N\le2k$, the number of attaining subsets counts reflections separately.

| Range | $r_k(N)$ | Number of attaining subsets |
|---|---:|---:|
| $N<k$ | $N$ | 1 |
| $k\le N\le2k-2$ | $N-1$ | $2k-N$ |
| $N=2k-1$, $k$ odd | $N-1$ | 1 |
| $N=2k-1$, $k=2m$ | $N-2$ | $3m(m+1)/2$ |
| $N=2k$ | $N-2$ | $\lceil k/2\rceil^2$ |

Complementation identifies a maximizer with a smallest set of sites meeting every progression. The threshold at which a single deletion first fails is the classical mixed van der Waerden number with color lengths $2,k$. Its parity dependence is given in Landman and Robertson, exercise 2.6. The multiplicity computation below accompanies that known threshold. Historical priority for the counts is unverified. [Ramsey Theory on the Integers, exercise 2.6](https://www.cs.umd.edu/~gasarch/COURSES/752/S25/BOOKS/RTI-LR.pdf)

### Proof

Below $k$ the entire interval is allowable. From $k$ through $2k-2$ every progression has step one. The common sites of all length-$k$ intervals form $[N-k+1,k]$, of size $2k-N$.

At $N=2k-1$, the intersection becomes the singleton $k$. The only other progression is the odd sites. For odd $k$ the central site meets both families. For $k=2m$ even, a minimum transversal is a pair. If one site is $k$, the other must be one of the $k$ odd sites. Otherwise the two sites $x<y$ must straddle $k$ strictly, have $y-x\le k$, and include an odd site. These conditions bound the three consecutive runs avoiding both sites by $k-1$ and meet the odd progression. For a difference $2j$, there are $j$ such pairs, for $1\le j\le m$. For difference $2j+1$, there are $2j$ such pairs, for $1\le j<m$. Adding these counts and the $k$ pairs through the center gives $3m(m+1)/2$.

At $N=2k$, two disjoint runs of length $k$ force at least two deletions. For a pair $x\le k<y$, the pair meets every run if and only if $y-x\le k$. The two step-two progressions are the parity classes, so the difference $y-x$ must be odd. No larger step fits. For each odd $s\le k$ exactly $s$ pairs straddle the middle with difference $s$. Their sum is $\lceil k/2\rceil^2$. The pair $k,k+1$ gives an explicit witness.

**ABDY2 · issue · computer-assisted · accepted.** The independent checker generates every progression, searches deletions of size zero, one, and two, and counts minimum transversals for every $3\le k\le50$ and $1\le N\le2k$. It also checks the supported rows of the original ILP output. Run `python -B lab/astra_boundary/check.py`. [Checker](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/astra_boundary/check.py)


The run checked 2,544 interval/length pairs and 99 previously stored experimental values. LF SHA-256 digests are `e5b076e0f370c39cb166606626e25cf0f0aaae797d7f84a03c5b38ca2cba5ddc` for the checker and `a8543c1784668efef0a0a5bd34c52dab1c6a4677afe5c525704f72861eb8cfb0` for the original input table.

---

# Appendix O — Complement triples at maximum sets

<a name="atlas-appendix-o"></a>

**ACMP1 · problem · computer-assisted · accepted.** The owner's transcript, variant 16 at line 1800, asks for the minimum number of ordinary three-term progressions in the complement of a maximum progression-free subset. The count can vary for the very same interval and maximum size. The first example is $N=7$. Both $\{1,2,4,5\}$ and $\{1,2,6,7\}$ maximize size at four, but their complements contain zero triples and one triple, respectively. At $N=39$ the range is 102 through 118 in the sense of minimum and maximum over 307 attaining sets. At $N=40$ the corresponding extrema are 110 and 113 across 20 sets. The table gives the minimum, maximum and two attaining sets at each length through 40. It does not assert that every intermediate count occurs. [Source definition](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/Google%20AI%20Search%20Ideas.txt#L1798-L1803) · [All sizes and witnesses](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/astra_complement/census.tsv)

There is a short identity that explains what changes. Write $T=\lfloor(N-1)^2/4\rfloor$ for the number of interval triples, $d(v)$ for the number through a site, and $d(u,v)$ for the number through a pair. For any three-term-free set $A$,
$$
T(A^c)=T-\sum_{v\in A}d(v)+\sum_{\{u,v\}\subset A}d(u,v).
$$
Inclusion-exclusion ends at pairs because no triple is contained in $A$. For $v\in[N]$, the degree is $\lfloor(v-1)/2\rfloor+\lfloor(N-v)/2\rfloor+\min(v-1,N-v)$. Distinct pairs have codegree at most three. Thus for $|A|=R=r_3(N)$ the pair term is between zero and $3\binom R2=o(NR)$. Since each site has degree between $N/2-O(1)$ and $N$, every maximum set has complement count $T-\Theta(NR)$ at large $N$. The explicit witnesses settle the finite universality question. The asymptotic variation between maximizers on the finer scale is open here. This elementary identity claims no historical priority.

The search visits sets in increasing order. Adding $b$ after an already chosen $a$ blocks $2b-a$. The attainable number of later additions is bounded by the previously established optimum on the length of the remaining suffix and by its number of available sites. Branches that can tie the best size remain in the search. The code checks each attaining set and its complement directly and compares the full multiset of costs against a second, exhaustive subset loop through $N=15$. [Checker](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/astra_complement/count.py)

Run `python -B lab/astra_complement/count.py --verify`. SHA-256 of the self-contained LF script with the size grid is `0370c5d6b5beb87ed7e4b86cb6b3faeb7befcf30969a3c17ef2ba3d75cb88a64`. The LF census hashes to `a291d64228570708e61104c3dc4df32bc82680ccfcd9ccdc21c6d06e666a2cec`.

---

# Appendix P — The new certificate, donor experiments and open questions

<a name="atlas-appendix-p"></a>

**Edition date:** November 30, 2026 in California and December 1 in Manila. This review uses the owner's Google research transcript, the six named research seats, the public source repositories, and replayable local computations. Erdős asks for a relative asymptotic for the largest subset of an interval avoiding nonconstant progressions of a fixed length. That question remains open. [Original problem and references](https://www.erdosproblems.com/142)

## The finite theorem

For an integer cutoff D, call a binary word legal if it has no three occupied sites at a common step between 1 and D. Let f_D(n) be the largest legal weight in an interval of length n. Splitting intervals shows that f_D is subadditive, so f_D(n)/n has a limit β₃(D). A periodic construction proves a lower bound. A bound on the surplus q|A|-pn for every legal interval proves an upper bound of p/q.

| Cutoffs | Exact density | Witness period | Evidence |
|---|---:|---:|---|
| 12 | 56/177 | 177 | Raff–Zeilberger table |
| 13–18 | 6/19 | 19 | Published through 17, extended by the same admissible period |
| 19–26 | 8/27 | 27 | Two checks of the 19,925,242 upper inequalities at 19 |
| 27 | 2/7 | 28 | Sharp finite bound 7 f₂₇(n) ≤  2n+30 |
| 28 | 8/29 | 29 | Upper surplus at most 136 |
| 29–36 | 10/37 | 37 | Upper surplus at most 182 |
| 37–38 | 10/39 | 39 | Upper surplus at most 214 |
| **39–51** | **3/13** | **52** | **13 f₃₉(n) ≤  3n+85** |

At 39 the jump-to-next-one verifier closed a graph of 11,481,450 histories. Its final sweep tested 11,503,082 inequalities. A second program, written separately, extends words one bit at a time at each fixed length. The two programs found the same greatest surplus, 85. The second exhausted the entire strict-positive-prefix language at length 243. The period-52 lower construction contains twelve occupied residues and avoids all 51 nonzero modular steps. The construction and monotonicity prove all thirteen equalities. At step 52 this word fails. A different weight-14 period-65 construction gives density at least 14/65 for cutoffs 52 through 64. [Next interval and explicit witness](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/astra_prefix_crosscheck/cutoff52-lower.md) The exact value at that next cutoff and the classification of equality cases on the new plateau remain open here. Global priority beyond the checked publications remains unverified. [Proof, inputs and outputs](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/astra_prefix_crosscheck/cutoff39.md) · [Earlier plateaus](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/astra_prefix_density/README.md) · [Raff and Zeilberger](https://arxiv.org/abs/0907.2831)

## Neon's subsequent three- and four-term computations

At cutoff 52, the period-65 lower bound is 14/65. Neon's new upper certificate proves 48 f₅₂(n) ≤ 11n + 317 for every n. A separately compiled replay of the atlas jump verifier reproduced all 16,132,384 transition inequalities and the maximum surplus 317. Thus the preceding 3/13 plateau ends **exactly at 51**. The interval from 14/65 to 11/48 has width 43/3120 and applies at cutoffs 52 through 64 by monotonicity. [Updated cutoff-52 result](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/astra_prefix_crosscheck/cutoff52-lower.md)

For four terms, the newly checked portion of the cutoff ladder is 27/56 at 11, 33/70 at 12–13, 8/17 at 14–16, and 5/11 at 17–21. The respective upper replays at the left endpoints checked 55,983, 345,301, 64,097 and 424,194 inequalities. At cutoff 22, 11/27 ≤ β₄(22) ≤ 7/16. Its upper replay checked 3,740,928 inequalities. The maximizing witnesses supplied at cutoffs 11 and 12 have periods 56 and 140. They contain their first prohibited-length progression at steps 12 and 14 respectively. These words illustrate exactly how a bounded-difference maximum can evade the unrestricted problem. Classification of all maximizing four-term words would require a separate proof. [Word and upper-bound certificates](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/neon4-dossier/tsotchke-bridge/results/beta4_D11_22_exact_cert.txt) · [Verifier](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/neon4-dossier/tsotchke-bridge/k4_roth_escape_cert.cpp)

## Three native donor applications

The catalog compares 17 personal and ten corporate public GitHub repositories with the local mirrors, including three forks. Twenty-six default-branch tips matched. The local ULG mirror was 70 commits behind the checked online tip. The TsoTchke GitHub profiles, the profile's websites and the owner's independent Eshkol fork have different identities. The catalog pins source objects separately from executable hashes. Grok’s expanded inventory adds three repositories owned by third parties: mattneel/tuizr, ubernaut/obliterate and what-social-construct/homotopical-encrypt. These three are outside the 27-repository local mirror. The broader list has 30 entries. [Expanded list and executable receipts](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/grok-dossier/TSOTCHKE_MAP.md) · [All 27 comparisons](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/seats/astra-tsotchke-catalog.tsv) · [Technical fit matrix](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/tsotchke/REPO_MAP.md)

1. **Eshkol, phase boundaries.** The cutoff-27 maximizing cycles have 28 translates each. Take one translate on each side of an abrupt boundary and count just the forbidden triples crossing it. Native Eshkol and a separate integer enumerator agree on all 3,136 ordered joins. Every one of the 1,568 cross-family joins has between three and 32 offending triples. Exactly 68 same-family joins are legal. The earlier Eshkol endpoint check also compared 35,456 finite subsets with an independent enumerator. [Phase-boundary code and receipts](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/astra_donor_replay/README.md) · [Endpoint enumeration](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/docs/research/execution.json)
2. **TensorCore, a second representation of the same question.** The native CPU AVX2 matrix product of a 56-by-756 matrix and a 756-by-56 matrix reproduced the crossing counts. The small integer dot products are exactly representable. An integer hitting-set calculation gives the minimum number of occupied sites to delete from each cross-family join. It ranges from two to eight. The numbers of phase pairs in either orientation at costs 2 to 8 are 22, 84, 214, 204, 177, 75, and 8. Allowing new occupied sites or a long transition region defines a different problem. [Construction and exhaustive deletion proof](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/astra_donor_replay/README.md)
3. **Moonlab, a finite observation problem.** There are ten maximum triple-free sets in [7]. Among the 21 pairs of observed positions, only sites 3 and 5 determine whether the complement contains a triple. It contains one precisely when the two membership bits agree. Native Moonlab partial traces matched integer counting for all 127 proper sensor masks. The maximum absolute diagonal discrepancy was about 1.11 × 10⁻¹⁶. Exact counting establishes the finite claim. The statevector simulation ran on a classical CPU. [Readout and truth table](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/astra_moonlab/README.md)

**A matched test of the noncommutative model.** MCode reported a maximum of 32 in the 64-element Heisenberg group at modulus four. We independently verified the 32-point witness and ruled out 33 using the two parity classes. The 832 distinct four-point supports split into 96 inside each half and 640 crossing the two halves. Of the even-half subsets that could be the larger half of a 33-point set, 212,992 had size 17, 8,192 had size 18, and none were larger. The opposite half cannot complete a 33-point set in any case. MCode's count of 1,664 uses ordered words modulo cyclic rotations. Its separate libirrep samples check numerical representation identities.

The abelian control on the **same 64 sites**, the additive group (ℤ/4ℤ)³, has maximum 36. Elsholtz and Pach published this abelian value. In a direct proof, if two distinct parity fibers each contain more than four of their eight sites, both have an occupied pair in the direction of the difference of their parities. Those four points form a forbidden progression. At most one fiber can exceed four, giving 8 + 7 × 4 = 36, and a family of binary planes attains the count. The matched density gap is exactly 1/16. For odd modulus m the central-coordinate change (x,y,z) ↦ (x,y,z − xy/2) takes every right-power progression in the Heisenberg group to an ordinary affine progression in (ℤ/mℤ)³. The step correspondence at each starting point is bijective. Thus at odd modulus the two avoidance problems are isomorphic. For modulus five the 125-site optimum lies between 42 and 44. Edel and Landjev proved the projective upper bound of 44 in 2010; removing a two-point plane from either of their examples leaves an affine 42-set. The odd-coordinate map transfers these facts to the group model. The atlas also has its own 42-site witness and an elementary plane-counting upper bound of 49. The atlas witness cannot be extended even by a projective point at infinity. The 14 sections of the two printed examples admit projective extensions by their removed points. This invariant distinguishes the atlas configuration from all 14 sections. The 9,000 admissible eleven-point plane sections fall into two affine-equivalence classes. Theorem 8 reduces any search for 43 or 44 sites to extensions of those two classes. The exact affine optimum remains unresolved in this review. [Edel and Landjev, Theorems 7–8 and the plane spectra](https://www.yvesedel.de/Papers/multCap.pdf) [Modulus-five proof and witness](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/astra_heisenberg/five.md) Seven Lean declarations verify the ring calculation, including every natural iterate of right multiplication and the inverse change of coordinates. [Exhaustive proof, controls and original source](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/astra_heisenberg/README.md) · [Elsholtz and Pach](https://doi.org/10.1007/s10623-020-00769-0)

Grok also ran the Eshkol exact-rational checker against four older linear-relaxation duals and used Rosette Wire receipts to compare verifiers and reject a modified certificate. The latest C counter also checked the top log-concavity comparison through length 79; the failures from lengths 58 through 79 occur at 58, 59, 63, 64, 65 and 74. Its native Moonlab annealer reproduced the ground energies for interval lengths five through eight on a CPU simulator. The same-order abelian group (ℤ/8ℤ)² has the smaller four-term optimum of 28. Following Grok’s MILP computation, a separate integer exhaustion verified a 28-point witness and ruled out 29 across all 1,632 forbidden supports. Thus abelian groups of order 64 lie on both sides of the Heisenberg maximum of 32. [Witness and independent proof](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/astra_heisenberg/z8_square.md) The comparison with (ℤ/4ℤ)³ therefore depends on which abelian group represents the control. [Donor experiments and raw results](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/grok-dossier/tsotchke-lab/README.md)

The other fits have different evidence. The annealing prototype matched the known optimum at 19 of 21 interval lengths, missing 36 and 37. It implements an annealing pattern in Python. At the original budget of 40 restarts and 30,000 proposals each, fresh seeds returned sizes 13, 14, 14, 14 at length 36 and 14 in all four trials at length 37. A separate increasing-set search proves that both optima are 14. These eight outcomes measure seed sensitivity at the two missed lengths. [Control and witnesses](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/tsotchke_fit/seed_control.json) The original spectral experiment uses NumPy/SciPy and samples small Hamiltonians. At sizes 6 through 11 its level-spacing statistic moves both up and down. Neon subsequently ran a separate native Moonlab purity readout. These observations support finite comparisons only. [Native comparison](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/neon4-dossier/tsotchke-bridge/results/moonlab_native_entanglement_4_14.csv) A thermodynamic phase, quantum advantage, universal spectral law or improved construction constant requires additional arguments. The Eshkol stationarity measurements in Neon's separate variational experiment are numerical values for its specified objective. [Neon source and data](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/neon4-dossier/tsotchke-bridge/TSOTCHKE_ERDOS142_BRIDGE.md) · [Annealer and fit records](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/tsotchke_fit/run_fit.py)

## Proofs that address other parts of the owner's transcript

**Disjoint colors, derived.** With R=rₖ(N) and any specified maximizing red set, a disjoint blue set of size at least R-2rₖ(R) always exists. For fixed m, disjoint color classes together can cover (m-o(1))R sites. Each unit interval of length T contains at most rₖ(T) points of any one class. Averaging overlaps of T translates, paying for the right boundary, and setting T=R gives the bound; Szemerédi's theorem gives the asymptotic ratio. The same reasoning leaves open exact equal-size maximizers in separate colors. The transcript's other twin-set variant also forbids cross-color midpoints and first differs at six sites. [Proof and 3,667 finite checks](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/seats/astra-disjoint-packing.md)

**Complement triples, derived and computer-assisted.** A maximum triple-free set need not have a uniquely determined complement cost. At N=7 the range is zero to one. At N=39 the 307 maximizers have minimum 102 and maximum 118. For the transcript's golden-ratio triples, using two prescribed floor offsets or bounding the error in successive gaps already gives different maxima at N=4. A shared name had concealed two different problems. The corrected short-interval theorem also singles out N=2k-1 when k is even. In particular r₄(7)=5. [Complement census](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/astra_complement/README.md) · [Irrational-step models](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/astra_transcript_models/README.md) · [Parity theorem](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/seats/astra-short-intervals.md) · [All 25 definitions mapped to source lines](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/google-ai-search/DEFINITION_CROSSWALK.tsv)

**Moment relaxations, computer-assisted and derived.** The first full linear lift equals 4N/7 from 11 onward. Adding positive semidefiniteness first separates it at 15. Its limiting density is precisely one half. At 15 sites the interval for its optimum is [25/3,433/51]. For the Boolean order-two degree-four moment model, rational Gram certificates give a strict crossing below half at every length starting at 17 and a limiting density at most 46363623121702599/115000000000000000. For the distinct pure linear round-two model, a 20-site block gave a limiting bound of 1198211/2500000. Grok’s subsequent 23-site rational dual improves the limiting upper bound to 109452849/230000000 (strictly below 0.47588196). Direct bounds at 22 and 23 close the remaining lengths 24, 25 and 26 by using the partitions 23+1, 22+3 and 23+3. Together with the earlier proof this gives U(n)<n/2 at every length n≥17. [Grok’s dual certificates](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/grok-dossier/tsotchke-lab/sa_r2/sa_round2_cert_grok_N23.json) · [Affine block certificates](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/atlas_review_20261130/SA_BLOCKS.md) These are separate upper bounds. Their ordering as numbers cannot by itself strictly order the unknown exact limits. [Linear lift](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/astra_sa_blocks/README.md) · [First PSD lift](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/astra_psd_cut/README.md) · [Degree-four proof and formulation](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/astra_lasserre2/README.md) · [Second linear lift](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/neon4-dossier/notes/SA_ROUND2_HALF_BARRIER_BREAK.md)

## What changed after checking prior art

The finite-range problem and the three-term table through cutoff 17 belong to Raff and Zeilberger. OEIS A003002 records unrestricted interval maxima, A304884 cyclic maxima, A051013 all triple-free sets, A262347 optimal sets, and A334187 size-refined counts. Their scopes differ. In particular, the log-concavity failures at 58, 59, 63, 64 and 65 can already be read off the published size-refined triangle through 70. An independently checkable later finite example occurs at N=74, where 278²=77,284<79,166 × 1. Priority for this inference at 74 remains unverified. A theorem forcing infinitely many such failures is open here. The three-term saturation theorem previously described as an original solution is due to Csajbók and Nagy. [Coefficient comparison](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/docs/research/SCIENTIFIC_REVIEW.md) · [Published triangle](https://oeis.org/A334187) · [Saturation paper](https://arxiv.org/abs/2401.06283)

The construction coefficient 2√ln(250/73) comes from 555tery's checked improvement of the Elsholtz–Hunter–Proske–Sauermann construction. It yields an eventual lower bound for every strictly larger coefficient. The analytic defect exponent window still runs from 1/6 to 1/2, using Raghavan's preprint on the upper-bound side. A stable exponent and a relative asymptotic both remain open. A finite fit to bounded differences cannot decide either. A scale comparison in the repository controls an averaged exceptional set, leaving the all-scales rate unresolved. [Construction replay](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/seats/astra-constant-replay.md) · [Raghavan, Theorem 1.4](https://arxiv.org/html/2603.27045v3) · [Scale comparison](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/SCALE_COMPARISON.md)

## Independent seventh-round checks and a rate restriction

Grok's later C implementation reproduced the four-term ladder through 21 and checked further five- and six-term entries. For three terms the finite bounds link both problems directly: if the cutoff proof gives surplus at most M for (p,q), then r₃(n) ≤ f_D(n) ≤ ⌊(pn+M)/q⌋. Conversely a block of length D from an unrestricted construction, repeated with D zeros, gives β₃(D) ≥ r₃(D)/(2D). The Behrend lower bound therefore forces log(1/β₃(D))/log D → 0. The limiting density tends to zero by Szemerédi's theorem; it decays more slowly than any fixed positive inverse power of D. Fitting a fixed inverse power to the observed plateaus cannot yield the large-cutoff law. The round-seven reader also quarantined eight admitted steps across its selected Mathlib build. The numerical Lasserre values through 17 agree with the integer optima within solver tolerance; an exact equality certificate at 17 remains outstanding. [Source, estimates and original seat report](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/seats/grok-round7-report.md) · [Scale argument](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/grok-dossier/BETA_DECAY_GROK.md)

## Attribution and unresolved verification

The seat ledger records MCode's cutoff cross-checks and Roth escape, Grok's prior-art audit and independent ladder, Neon's plateau and lift calculations, Astra's proofs and integer replays, Opus/Fable's literature and statement-fidelity work, and GLM's synthesis, registers and experiments. Seats are contributor labels from the project. Claims with the same construction or data have shared provenance even when several seats computed them. [MCode](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/seats/mcode-report.md) · [Grok](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/seats/grok-state-of-atlas.md) · [Neon](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/seats/neon-report.md) · [Astra](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/seats/astra.md) · [Opus](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/seats/opus-report.md) · [GLM](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/seats/glm.md)

The Neon Lean core has 40 audited theorem declarations. Its native and independent checkers have their own receipts. The patched formal statement still admits its answer. The owner transcript's 59 response blocks, 25 numbered variants and citations are indexed separately from generated summaries. Remaining blindspots include historical priority, the unrestricted value at 212, the exact limiting degree-four relaxation, the possible decay rate of the cutoff densities, and the difference between numerical evidence and a theorem about optimal constructions. [Lean status](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/FORMALIZATION.md) · [Original transcript](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/Google%20AI%20Search%20Ideas.txt) · [Historical error ledger](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/seats/grok-results-ledger.tsv)

---

# Appendix Q — Certified densities, coefficient tails and errata

<a name="atlas-appendix-q"></a>

**Scope.** For fixed k at least three, Erdős asks for an asymptotic formula for the largest size r_k(N) of a subset of the integer interval [1,N] that contains no nonconstant k-term arithmetic progression. It remains open. Here we establish finite and restricted results, compare the mathematical claims with primary references, and identify which parts of the computations have been checked independently. Git tags and commit IDs distinguish concurrently produced contributions. The dated Google handoffs are historical evidence. [Problem and bibliography](https://www.erdosproblems.com/142) · [Original question](https://www.renyi.hu/~p_erdos/1981-16.pdf)

## A density theorem for every interval

Write f_D(n) for the largest number of ones in a binary word of length n avoiding three equally spaced ones at every positive distance up to D. Write β₃(D) for its limiting density. Subadditivity gives the limit. The following table combines the published base cases with certificates in the atlas. Each finite inequality in the last column applies to every translated interval in a legal infinite configuration.

| Allowed interval lengths | Forbidden steps | Exact limiting density | Certificate |
|---|---|---|---|
| All | 1 through 12 | 56/177 | Published value, least maximizing period 177 |
| All | 1 through D, for 13 ≤ D ≤ 18 | 6/19 | Published through D=17, period-19 witness still admissible at D=18 |
| All | 1 through D, for 19 ≤ D ≤ 26 | 8/27 | At D=19, 14,273,328 states and 19,925,242 edge inequalities. One weight-eight period-27 word survives through D=26 |
| All | 1 through 27 | 2/7 | 7 f₂₇(n) ≤ 2n + 30 |
| All | 1 through 28 | 8/29 | 29 f₂₈(n) ≤ 8n + 136 |
| All | 1 through D, for 29 ≤ D ≤ 36 | 10/37 | 37 f_D(n) ≤ 10n + 182 |
| All | 1 through D, for 37 ≤ D ≤ 38 | 10/39 | 39 f_D(n) ≤ 10n + 214 |
| All | 1 through D, for 39 ≤ D ≤ 51 | 3/13 | 13 f_D(n) ≤ 3n + 85 |
| All | 1 through D, for 52 ≤ D ≤ 64 | 14/65 | 65 f_D(n) ≤ 14n + 466 (236,797 checkpoints, 208,813,335 raw 104-bit visits; dual Rust+Go + 5-kernel Lean `Cutoff52Plateau.lean`) |
| All | 1 through D, for 65 ≤ D ≤ 68 | 14/69 | 69 f_D(n) ≤ 14n + 530 (tri-verified C++20/OpenMP/BMI2 ASM + Safe Rust + Zig `ReleaseSafe` + 5-kernel Lean `Cutoff65Plateau.lean`) |
| All | 1 through D, for 69 ≤ D ≤ 84 | 1/5 | 5 f_D(n) ≤ n + 39 (tri-verified C++20/OpenMP/BMI2 ASM + Safe Rust + Zig `ReleaseSafe` + 5-kernel Lean `Cutoff69Plateau.lean`) |

**Updated result (v0.15.0–v0.19.0).** The exact three-term ladder now reaches **D=84** (**117 additional exact entries** across k=3..6 beyond Raff–Zeilberger 2009), closing β₃(52..64) = 14/65 (sharp intercept 466), β₃(65..68) = 14/69 (sharp intercept 530), and β₃(69..84) = 1/5 (sharp intercept 39; next open cutoff D=85). The four-term ladder reaches **D=34** with β₄(27..34) = 2/5 (sharp intercept 32; `lab/cutoff27-34/README.md`), the five-term bracket at cutoffs 25–26 tightens to 5/9 ≤ β₅(25..26) ≤ 3/5 (`lab/cutoff5-25/README.md`), and the six-term ladder reaches **D=10** exact (minimal period ≥ 412 at D=8 and constructive Lean cyclic ceiling sup_{P≥8} cap_6(ℤ_P)/P ≤ 2/3) plus 13/20 ≤ β₆(11) ≤ 15/23 (`lab/zig_dflow_frontier/README.md`). The following history explains how the earlier bounds at 39 were closed. [Cutoffs 52–64](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/cutoff52-64/README.md) · [Cutoffs 65–84 Lean](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lean/Cutoff69Plateau.lean) · [Upper proof and period-52 witness](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/astra_prefix_crosscheck/cutoff39.md)

Raff and Zeilberger developed the finite-range method and tabulated the three-term case through D=17. The exact later plateaus extend the table we located. Worldwide priority remains undetermined. At D=39 the Astra certificate at revision 6aa0018 proves 3/13 ≤ β₃(39) ≤ 61/250. A 12-site support in a period of 52 supplies the lower endpoint. A run terminated by a resource cap supplies no upper bound. [Primary paper and supplement](https://sites.math.rutgers.edu/~zeilberg/mamarim/mamarimhtml/szemeredi.html) · [Plateau replay](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/neon_plateau_replay/README.md) · [Exact ladder and D=39 witnesses](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/astra_prefix_density/README.md)

**Prefix lemma.** For a target density a/b, assign each word the excess b times its number of ones minus a times its length. If every legal word with strictly positive excess on every nonempty prefix has total excess at most H, every legal word has total excess at most H. To prove this, remove any nonempty prefix of nonpositive excess. The suffix remains legal and its excess is at least that of the complete word. Length decreases at each removal. The procedure ends at the empty word or a strict-positive-prefix word. Dividing by length yields a uniform upper density bound. A periodic construction at the target density proves equality.

At D=27 there are 79,685 such words including the empty word, one survives at length 62, and none survive length 63. At D=28 the corresponding numbers are 285,079 in total, three at length 68 and none at length 69. Counts of all words differ from counts of distinct graph states that merge several histories. At both cutoffs a 41-site word with 16 ones attains the finite additive constant. In each case the eight occupied residues 0,1,3,4,9,10,12,13 supply the matching lower bound when repeated modulo 28 and modulo 29 respectively. The standalone Lean theorem at cutoff 28 proves the general interval inequality from two expressly stated, bounded premises. The bit-mask verifier checks those premises outside Lean, independently checking all 70 level counts. [Cutoff-27 original certificate](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/astra_cyclic27/README.md) · [Cutoff-28 counts and attaining word](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/atlas_review_20261130/words-28-8-29.json) · [Independent whole-word check](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/atlas_review_20261130/verify_cutoff28_bits.py) · [Lean theorem and assumptions](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/atlas_review_20261130/StrictPrefix28.lean)

At D=27 there are exactly two periodic maximizing orbits up to rotation. Each has least period 28. Multiplying residues by 23 modulo 28 takes one class into the other. The preceding plateau has 81 maximizing period-27 classes in the reported graph classification. Individual aperiodic sequences can preserve the same density after sparse deletions. Thus a classification of periodic equality and a classification of every infinite sequence are distinct questions. [Equality graph and proof](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/astra_cyclic27/README.md)

## A failure of log-concavity beyond the published triangle

Let c_j(N) count the j-element subsets of [N] avoiding ordinary three-term progressions. We computed the following upper tails by two exact increasing-site traversals. One blocks the future third site determined by each pair and uses 12-site capacity bounds. The other reflects the incidence mask and uses 15-site bounds. Each admissible set has exactly one increasing list. A sum of maximum feasible occupancies in disjoint blocks is an upper bound on any completion, so pruning branches below the cardinality threshold preserves every reported count.

| N | Degrees | Counts in increasing degree |
|---|---|---|
| 71 | 19, 20, 21 | 499,592 / 3,122 / 4 |
| 72 | 19, 20, 21 | 1,208,154 / 9,496 / 26 |
| 73 | 19, 20, 21 | 2,943,046 / 27,077 / 82 |
| 74 | 20, 21, 22 | 79,166 / 278 / 1 |
| 75 | 20, 21, 22 | 210,218 / 930 / 2 |

**Finite corollary.** At N=74 and j=21 the log-concavity inequality fails by 1,882 because 278 squared is 77,284, smaller than 79,166 times 1. The 957 published coefficients through N=70 already give failures at (58,18), (59,18), (63,19), (64,19) and (65,19). The extension supplies submaximal counts beyond that triangle. The maximum-set counts alone were public. These finite witnesses leave open whether such failures recur infinitely often. [Validated rows and controls](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/atlas_review_20261130/validated.json) · [Reproduction commands](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/atlas_review_20261130/README.md) · [Published size-refined triangle](https://oeis.org/A334187) · [Known maximum-set counts](https://oeis.org/A262347)

The OpenMP traversal records all 23 rows from N=70 through 92. For each row, direct integer multiplication confirms the reported verdict at the top interior degree. The N=74 row gives the only failure in that range. All three counts and their degree labels agree with Grok's C traversal on its 16 overlapping rows, N=70 through 84 and N=86. At N=85 the OpenMP output gives 280,417 / 1,306 / 4 in degrees 22, 23 and 24. At N=92 it gives 1,786,292 / 9,476 / 14 in degrees 23, 24 and 25. **Updated through v0.18.0 (OI24 closed):** rows N=87 through 100 are triple-verified bit-for-bit across independent C++20, Zig 0.17.1, and Safe Rust implementations (all passing top-coefficient log-concavity), and quadruple verification (`lab/logconcavity_zig/`, `lab/neon_frontier_chain/`) identifies a **new failure at the jump N=104**: r₃(104)=28 with T(104,26)=76,618, T(104,27)=268, T(104,28)=1, giving ρ = 268²/(76,618·1) = 71,824/76,618 ≈ 0.937430 < 1 (deficit 4,794). A test of the top three coefficients leaves lower indices untested. [OpenMP counts and checks](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/neon4-dossier/tsotchke-bridge/results/tail_logconcavity_70_92_omp.csv) · [Zig/Rust N=87..100 & N=104 verification](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/logconcavity_zig/README.md) · [C implementation](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/grok-dossier/tsotchke-lab/c/apfree_count.c) · [C rows](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/grok-dossier/tsotchke-lab/results/c_lc_rerun_65_86.out)

## What the relaxations and saturation results establish

The first full Sherali–Adams linear relaxation has optimum 4N/7 for all N ≥ 11. A feasible fractional assignment has one-site moments 4/7 and two-site moments 2/7. Exact upper certificates on blocks and a restriction argument match it. Requiring a positive semidefinite moment matrix first improves the finite optimum at N=15, where the center-weighted bound gives 25/3 ≤ G(15) ≤ 433/51. Its limiting density is 1/2. At the next Boolean moment order (monomials through degree four), integer Gram certificates give per-site upper bounds below 0.471 at N=17, 0.435 at N=19, 0.404 at N=23, and **below 0.400 at N=28 and N=29** (`lab/neon_spectral_sos/`, 5-kernel verified). The standalone 18-module Lean suite `lab/neon_spectral_sos/` proves unconditional **L₂(H₃(N)) ≥ N^{2/3}/2 for all N ≥ 1000**, exact cyclic **L₂(ℤ_p) = cap₃(ℤ_p)** for all 10 primes p = 5..37, and the first prime integrality gap at p = 41 (`9 < 10.293788 ≤ L₂(ℤ_41) ≤ 10.848255`). At degree six (`Lasserre-3`), `lean/Lasserre3CyclicSOS.lean` establishes the **first pure-kernel strict L₃⁺ < L₂⁺ separation** on ℤ₁₃ (`4 ≤ L₃⁺(ℤ₁₃) ≤ 40001/10000 < 40859/10000 ≤ L₂⁺(ℤ₁₃)`, extended via Safe Rust `i128` to three-way strict separation on ℤ₂₃ and upper certification on ℤ₂₉). The exact interval limit of L₂ remains open. Every such number depends on the precise inequalities and polynomial degree in the model. [Center-cut certificate](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/astra_psd_cut/README.md) · [Order-two model and certificates](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/astra_lasserre2/README.md) · [Lasserre-3 separation](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/lasserre3_agl/README.md) · [Spectral SoS suite](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/neon_spectral_sos/README.md)

A saturated set is AP-free and cannot accept another site. Its minimum size s_k(N) measures a different extremum. At k=4, N=28 the minimum saturated size is 11 with 218 minimizers. The maximum AP-free size is 17 with four maximizers. For triples the all-length square-root order for minimum saturation follows from prior constructions by Csajbók and Nagy. Their proof supplies a small AP-free integer set covering every missing site in a longer interval by a third-point relation. Translation puts the construction in [1,N]. The interval Lean development and enumerated witnesses provide replication. At four terms and higher, `lean/PrimeBaseSaturation.lean` and `lean/SaturationEnergyGap.lean` (5-kernel verified) establish universal prime-base lifting s_k((k+1)^t) ≤ (k-1)^t, the **first infinite sub-N^{4/5} k=5 saturation bound s₅(43^t) ≤ 20^t ≈ N^{0.796483}** (`20⁵ = 3,200,000 < 3,418,801 = 43⁴`), and **super-√N separation s_k(N)/√N → ∞ for every k ≥ 4** from BSG/Freiman + Szemerédi; pinning the exact exponent for k ≥ 4 remains open. [Prior construction, section 3.2](https://arxiv.org/html/2606.30186v1#S3.SS2) · [Prime-base saturation](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/prime_base_saturation/README.md) · [Atlas four-term census](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/seats/astra-saturation4.md)

## An all-length improvement for a linear relaxation

**Theorem (5/6-kernel Lean, Q6 CLOSED EXACT through v0.19.0).** Let U(N) be the optimum of the pure linear second-round Sherali–Adams model for progression-free subsets of [1,N], with moments through degree three (`GrokU.UFull` / `SAHierarchyBlindness.SA2FullFeasible`, repairing formalization bugs E33 and E34). For positive integer N, U(N) < N/2 holds exactly when N ≥ 17 — **unconditionally proved inside zero-Mathlib Lean 4.35.0 by two independent trie verifiers** (`lean/SA2CertsKernel.lean` and `lean/SA2FullCerts.lean`) — and **P5 Tier-B Q6 is closed with zero gap: lim_{N→∞} U(N)/N = inf U(N)/N = 6/13** via two independent zero-Mathlib Lean 4.35.0 proofs (`lean/SA2ExactLimit.lean` and 5-kernel `lean/SA2ExactSixThirteenths.lean`, telescoping a 5-inequality dual over the 2D multiplicative Følner grid d = 2^a 9^b, superseding the earlier TI-dual W=36 upper bound 1137/2423 ≈ 0.469253 and finite-N benchmarks N=26 and N=40). More generally, `lean/SAHierarchyExact.lean` proves exact all-k lim SA₁(H_k(N))/N = (k-1)²/(k²-k+1), `lean/RookFolnerSA.lean` proves the universal Rook-Placement SA law with exact zero-gap lim SA₂(H₄)/N = 21/34, lim SA₂(H₅)/N = 52/73, and strict round-3 separation 8/21 ≤ liminf SA₃(H₃)/N ≤ limsup ≤ 8/19 < 6/13, and `lean/SheraliAdamsBarrier.lean`/`lean/SheraliAdamsHierarchyBarrier.lean` prove all-round linear lower barriers (settling the linear SA half of Q7; linear Ω(N) fixed-level Lasserre/SDP Q7 remains open). [Model and threshold proof](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/papers/suite/p1/src/05_thm.md) · [Exact 6/13 Q6 closure](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/sa2_exact_limit/README.md) · [Rook-Placement SA law](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lean/RookFolnerSA.lean) · [All-round SA barrier](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lean/SheraliAdamsBarrier.lean) · [Erratum E34 and symmetric 6/13 proof](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lean/SAHierarchyBlindness.lean)

For N ≤ 16 there are integral progression-free sets of size at least N/2, which lift to feasible moment assignments. On each length from 17 through 26, nonnegative rational combinations of valid inequalities give strict upper bounds. At 26 sites the 1,023-multiplier certificate gives U(26) ≤ 123,372,457/10,000,000 = 12.3372457. A separate 1,061-multiplier certificate gives U(26) ≤ 12,353,687/1,000,000. The integer verifier reconstructs the model inequalities for each. For 27 through 43 a finite list of disjoint blocks gives strictness, and adding a 17-site block preserves it by induction. Restriction to adjacent subintervals shows U(a+b) ≤ U(a)+U(b). Fekete's lemma therefore gives lim U(N)/N = inf U(N)/N ≤ U(26)/26. The two 26-site results refer to this particular linear relaxation. [Separate 26-site certificate](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/atlas_review_20261130/sa_N26.json) · [Block decompositions and small integral sets](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/atlas_review_20261130/SA_BLOCKS.md) · [Integer checker](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/neon4-dossier/lab/verify_sa_round2_certs.py) · [Eshkol checker](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/grok-dossier/tsotchke-lab/eshkol/verify_sa2.esk)

**Historical obstruction to one covering method.** The earlier proof established U(20) ≤ 1,198,211/125,000 and a limiting density at most 0.4792844. It also optimized fractional covers using only affine copies of the nine certified lengths 1, 3, 10, 12, 16, 17, 18, 19 and 20 at the costs available then. Matching rational primal and dual certificates give optimal cover costs approximately 11.106508, 11.585688, 12.167506, 12.834173 and 13.074083 for lengths 22–26. Each exceeds half its length. This obstruction applies to that restricted family and those costs. Direct duals on larger blocks subsequently established the strict inequalities above. [Primal and dual cover certificates](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/atlas_review_20261130/cover22_26.json) · [Cover verifier](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/atlas_review_20261130/verify_cover22_26.py) · [Larger-block certificates](https://github.com/0thernes/erdos-142-atlas/tree/01115d29a8b13603bfa80ed0b2f6365016a4c672/grok-dossier/tsotchke-lab/sa_r2)

## Exact controls for the COMB-042 quantum walk

At step 40, the Cantor defect pattern gives the largest probability of returning to the origin among all 20 maximum three-term-progression-free subsets of [1,40]. All 20 have 15 sites. The exact maximum is 61024094993/137438953472 (about 0.444009), and only the Cantor pattern attains it. The replay fixes the initial state, coin, phase rule and observation time and computes the amplitudes using integer numerators. The original comparison included two labels for the same Cantor pattern and random progression-free controls with only 9 and 11 sites. [Model, exhaustive census and reproducible comparison](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/comb042_replay/README.md)

The participation number measures how many position-and-coin states carry substantial probability. It equals the reciprocal of the sum of the squared probabilities of those states. Smaller values indicate greater concentration in that basis. The Cantor pattern gives 5.317265 and ranks **16th lowest of 20**. Moving the defect at site 3 to site 2 preserves maximum cardinality and gives the minimum, 2.525265 (both values rounded to six decimal places). Thus a high probability at the origin and concentration across the entire distribution select different defect patterns. [Exact control results](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/comb042_replay/README.md)

**Raw spatial second moment (`computer-assisted`).** Weighting each site probability by its squared distance from the origin gives 1639363841935/17179869184 for the Cantor pattern. Twelve supports have smaller second moment and seven have larger, placing it 13th of 20 in increasing order. Moving sites 3 and 9 to 2 and 5 gives the unique minimum, 3131033330899/34359738368. A second implementation constructs the legal supports from two 20-site halves and propagates the coin amplitudes independently. The two implementations agree on all 100 fractions. [Five observables for every support](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/comb042_replay/extremal_supports.tsv) · [Independent checker](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/comb042_replay/crosscheck.py)

Through step 40 the walk stays inside the original simulation window [-60,60]. By step 80 that window has discarded outgoing amplitudes for each of the six archived control rows. Replaying 80 steps on [-80,80] gives total probability exactly one. A phase flip preserves probability in the full walk. The long-time transport law and the proposed scattering mechanism remain open. [Boundary comparison and original source](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/comb042_replay/README.md)

## Errata and open questions

| Claim under examination | Result of checking |
|---|---|
| One deletion always suffices for 3 ≤ k ≤ N ≤ 2k−1 | When N=2k−1 and k is even, every unit-step k-window shares only the site k, while the unique step-two progression uses odd sites. Deleting k and 1 suffices, giving N−2. The remaining parameters in that range give N−1. Hence r₄(7)=5. |
| The rounded dimension of the Behrend digit model forces an order-one ripple | For g(d)=a d+2 log(N)/d, its loss at integer d relative to the real optimizer x is exactly a(d−x)²/d. Optimal rounding costs O(1/√log N). At a=log 2, 0.102015 is a safe coefficient, whereas the printed 0.102 fails at N=2^465. Oscillations of the actual extremal function remain open. |
| The known finite range resolves N=212 | r₃(100)=27, r₃(150)=35, r₃(211)=43. The reviewed record leaves r₃(212) in {43,44}. A feasible set certifies a lower bound. An accepted impossibility certificate for all branches is needed to exclude 44. |
| The constant 2.219010 is a new atlas asymptotic | 555tery's construction gives the lower bound eventually for each fixed C strictly greater than 2√ln(250/73). EHPS's preceding threshold is 2√ln(24/7). The atlas verified the external theorem with its quantifiers. |
| A clean Lean build settles the prize | Forty selected core declarations replayed without sorryAx. Two headline declarations in the patched open-problem file remain admitted. The finite prefix theorem identifies its enumeration assumptions in its type. |
| A hash match counts as a fresh proof replay | The review checked 326 feasible witnesses, reconstructed 312 SAT-input hashes and matched 312 proof digests. This review independently ran drat-trim on 238 distinct proofs. Earlier atlas logs record all 312. |

[Corrected endpoint theorem](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/seats/astra-short-intervals.md) · [Exact integer data](https://oeis.org/A003002) · [N=212 search and proof scope](https://arxiv.org/abs/2606.04016) · [555tery proof and verification](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/seats/astra-constant-replay.md) · [SAT trace register](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/astra_audit/trace-replay.tsv)

For L=(k−1)D+1, block restriction and padding with D zeros give L β_k(D) ≤ r_k(L) ≤ (L+D) β_k(D). The remaining multiplicative slack can persist as D grows. On typical logarithmic scales the atlas proves a stronger comparison. Uniform quantitative control on all large scales, or a different mechanism with the same power, is still missing. Writing G(N)=ln(N/r₃(N)) shows the required accuracy succinctly. An explicit approximation N exp(−g(N)) has relative error tending to zero exactly when G(N)−g(N) tends to zero. Even an exponent and leading constant can leave an unbounded error in the defect. The primary bounds currently constrain the liminf and limsup of log G / log log N between 1/6 and 1/2. While the pure linear round-2 Sherali–Adams limit (Q6) is now closed with zero gap at lim UFull(N)/N = 6/13 (`SA2ExactLimit.lean` and independent 5-kernel `SA2ExactSixThirteenths.lean`), the remaining open questions include the next unresolved cutoffs (D=85 for triples, D=35 for four terms, narrowing [5/9, 3/5] at five-term D=25, and [13/20, 15/23] at six-term D=11), whether fixed-level Lasserre/SDP relaxations stay Ω(N) or drop to o(N) (Q7, alongside the unconditional all-N lower barrier L₂(H₃(N)) ≥ N^{2/3}/2 and strict cyclic L₃⁺(ℤ₁₃) < L₂⁺(ℤ₁₃)), and external priority for the extended cutoff and coefficient tables. [Scale comparison](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/SCALE_COMPARISON.md) · [Raghavan, Theorem 1.4](https://arxiv.org/html/2603.27045v3#S1.Thmtheorem4)

Revision 7282a08 records the sharper D=39 upper bound 4/17 from a finite surplus inequality 17 f₃₉(n) ≤ 4n + 108. With the period-52 lower witness the remaining interval has width 1/221. Revision 104dee4 subsequently closes this interval. At cutoff 39 it certifies a maximum surplus of 85 for target 3/13, with 11,481,450 stored histories and 11,503,082 checked transitions. The 12 residues 0,1,3,7,8,10,18,32,37,38,41,43 modulo 52 pass all 2,652 start/step checks through 51. Hence every cutoff 39 through 51 has density exactly 3/13. The word fails at all 12 occupied starts at step 52. The subsequent 11/48 upper bound excludes every word attaining 3/13 at cutoff 52. [Exact certificate](https://github.com/0thernes/erdos-142-atlas/blob/104dee455f91360e21a75b4fd79f651cf8b79f4d/lab/astra_prefix_crosscheck/cutoff39.md).

The Neon revision also adds a distinct pure linear second-round Sherali–Adams calculation, with degree-three moments and no positive-semidefinite constraint. At N=17,18,19 its certified density upper bounds are approximately 0.48744, 0.48376 and 0.48062 respectively (rounded upward). The N=19 rational upper bound on the objective is 22,829,073/2,500,000. Across v0.17.0–v0.19.9 (Editions 5.1–7.2), two independent zero-Mathlib Lean 4.35.0 proofs (`SA2ExactLimit.lean` and 5-kernel `SA2ExactSixThirteenths.lean`) closed P5 Q6 with zero gap at exact lim UFull(N)/N = inf UFull(N)/N = 6/13; `SAHierarchyExact.lean` and `RookFolnerSA.lean` established exact all-k lim SA₁(H_k)/N = (k−1)²/(k²−k+1), exact Rook-Placement SA₂(H₄)/N → 21/34, SA₂(H₅)/N → 52/73, and strict 8/21 ≤ liminf SA₃(H₃)/N ≤ limsup ≤ 8/19 < 6/13; `Lasserre3CyclicSOS.lean` kernel-proved strict L₃⁺(ℤ₁₃) < L₂⁺(ℤ₁₃) (extended in Safe Rust to p=23,29); standalone 18-module 5-kernel `lab/neon_spectral_sos/` proved all-N L₂(H₃(N)) ≥ N^{2/3}/2 (N ≥ 1000), exact cyclic p=5..37, and the first prime integrality gap at p=41; `Order64CommutatorStaircase.lean` closed the 5-group Order-64 Commutator Rigidity Staircase (36 > 34 > 32, plus Q₈ × Q₈ = 28) via 112,319-step Binary-Totalizer Lean LRAT; `AvoiderEnforcerOscillation.lean` closed all-N k=3 and quadruple k=4 Avoider–Enforcer parity oscillations; and `PrimeBaseSaturation.lean` + `SaturationK4Exact.lean` proved sub-N^{4/5} s₅(43^t) ≤ 20^t, LeanLRAT s₄(1..22), and Zig-verified s₄(1..46) (30/30 LRAT) alongside the k ≥ 4 super-√N energy gap (`SaturationEnergyGap.lean`). A Hessian from Eshkol automatic differentiation and a spectral statistic from Moonlab test their specified numerical models. A Hessian at one parameter point establishes neither uniqueness over all parameter families nor a universal lower bound for the extremal problem. [Neon source and receipts](https://github.com/0thernes/erdos-142-atlas/tree/7282a08d687ebcd5d0a5a70c54d48717166b8102/neon4-dossier/tsotchke-bridge) · [Pure linear relaxation](https://github.com/0thernes/erdos-142-atlas/blob/7282a08d687ebcd5d0a5a70c54d48717166b8102/neon4-dossier/notes/SA_ROUND2_HALF_BARRIER_BREAK.md) · [Spectral/SoS preprint](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/neon_spectral_sos/paper/Donahue_2026_erdos142_spectral_sos_frontier.pdf)

## Cutoff 52 through 84 (resolved in v0.14.0–v0.15.0)

For every D from 52 through 64, the period-65 witness occupying residues 0,3,11,12,16,23,27,28,36,39,41,47,57,63 proves β₃(D) ≥ 14/65 (passing all 65 starts through step 64 and failing at step 65). Historically, Neon's initial cutoff-52 search checked 16,132,384 states and certified 48 f₅₂(n) ≤ 11n + 317 (giving 14/65 ≤ β₃(52) ≤ 11/48 < 3/13, ending the D=39..51 plateau). In v0.14.0–v0.15.0, compressed-checkpoint induction closed **β₃(52..64) = 14/65** (sharp bound 65 f_{3,D}(n) ≤ 14n + 466; `lab/cutoff52-64/`, `lean/Cutoff52Plateau.lean`), **β₃(65..68) = 14/69** (sharp bound 69 f_{3,D}(n) ≤ 14n + 530; `lean/Cutoff65Plateau.lean`), and **β₃(69..84) = 1/5** (sharp bound 5 f_{3,D}(n) ≤ n + 39; `lean/Cutoff69Plateau.lean`), tri-verified across C++20/OpenMP/BMI2 ASM, Safe Rust, and Zig `ReleaseSafe`. The next open three-term cutoff is **D=85**. [Cutoffs 52–64](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/cutoff52-64/README.md) · [Cutoffs 65–84 Lean](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lean/Cutoff69Plateau.lean) · [Historical 11/48 drop run](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/neon4-dossier/tsotchke-bridge/results/beta3_D52_strict_drop.txt) · [Direct verifier for the lower witness](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/atlas_review_20261130/verify_witnesses.py) · [Cyclic capacities](https://oeis.org/A304884)

## Longer progressions at bounded difference

**Four-term plateau at 23–26 (computer-assisted).** Four separate certificates give the same all-length inequality $27f_{4,D}(n)\le11n+166$. Already the certificate at 23, together with the period-27 word valid at 26, fixes all four densities at $11/27$. The drop from cutoff 22 is $1/351$. [Witness, digests and commands](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/cutoff23-26/README.md)

For four-term progressions the recorded strict-prefix computation gives β₄(11)=27/56, β₄(12)=β₄(13)=33/70, β₄(D)=8/17 for 14 ≤ D ≤ 16 and β₄(D)=5/11 for 17 ≤ D ≤ 21. At the next cutoff, a period-27 word of weight 11 survives through step 26. At D=22 the finite upper certificate gives 16 f₄,₂₂(n) ≤ 7n+82 for all n. Grok subsequently established 31 f₄,₂₂(n) ≤ 13n+178. The round-five certificate gives 43 f₄,₂₂(n) ≤ 18n+248. Its reported checks agree on 83,025,710 histories and 83,356,108 edges. A larger independent hash table then closed Grok's 23/55 candidate. The resulting finite bound is 55 f₄,₂₂(n) ≤ 23n+318, giving 11/27 ≤ β₄(22) ≤ 23/55. Subsequently the period-78 lower construction and the sharp all-length bound $39f_{4,22}(n)\le16n+236$ closed the interval at $\beta_4(22)=16/39$. [Exact result and replay](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/cutoff22-future/README.md) · [Earlier 23/55 proof](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/cutoff22-23-55/README.md) [Matching witnesses and interval proofs](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/neon4-dossier/tsotchke-bridge/results/beta4_D11_22_exact_cert.txt) · [Period-27 word](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/neon4-dossier/tsotchke-bridge/results/beta4_D11_24_ladder.csv) · [Stronger certificate and checks](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/grok-dossier/lab/prefix_cert/RESULTS.md)

For five-term progressions a positive-prefix certificate at cutoff 7 gives 25 f₅,₇(n) ≤ 16n+96 for every n. The period-25 word 1110110101111011110001001 has 16 ones, and its first forbidden step is 25. Monotonicity of the cutoff and this single construction give **β₅(D)=16/25 throughout 7 ≤ D ≤ 24**. This also corrects the earlier search transcript, whose period-two candidate already contains five occupied sites at step two. The additive constant 96 is sharp for every cutoff in the plateau. In [1,19] remove 5, 10 and 15. Any step from 1 through 4 visits all five residue classes modulo 5 in five terms and therefore meets a removed site. Larger steps cannot fit five terms in that interval. The remaining 16 sites realize 25·16−16·19=96. [Certificate, witness and proof](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/atlas_review_20261130/k5-cutoff7.md) · [Earlier search transcript](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/neon4-dossier/tsotchke-bridge/results/beta5_D7_10_and_k4d22.txt)

At cutoff 25 the density drops strictly. An initial enumeration of positive-prefix words gave 8 f₅,₂₅(n) ≤ 5n+42 (equality at length 94, 5/9 ≤ β₅(25) ≤ 5/8 < 16/25). In v0.14.0–v0.15.0, dual Rust+Go search (`179,812,211` visits, 0 checkpoints) plus 5-kernel Lean `Cutoff5_25.lean` tightened cutoffs 25–26 to **5/9 ≤ β₅(25..26) ≤ 3/5** (sharp finite bound 5 f₅,₂₅(n) ≤ 3n+38). The exact density at 25 inside [5/9, 3/5] remains open. [Tightened 3/5 bound](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/cutoff5-25/README.md) · [Historical 5/8 certificate](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/atlas_review_20261130/k5-cutoff25.md)

**Prior art and formal verification.** Lorenz and Stephanie Halbeisen published the cyclic capacities 16 at period 25 and 15 at period 27 in 2005. The period-27 word here is an affine copy of their displayed set. The interval upper certificates and their sharp additive constants are separate results whose external priority remains unverified. Lean 4.35 checks the weights and progression avoidance of both periodic words, and proves that the stated finite certificate conditions imply the two uniform interval inequalities. Python and C++ discharge those finite computations. [Published cyclic results](https://ems.press/content/serial-article-files/45272) · [Lean theorem statements](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/atlas_review_20261130/FiveTermCutoffs.lean)

## Reading the Tsotchke bridge

Eshkol enumerated the endpoint cases in Appendix R. Its differentiation experiment addresses another question. For the 16-digit exponential tilt by squared distance from the midpoint, the uniform-law mean is 85/4 and variance is 357. The entropy loss relative to the uniform distribution is a Kullback–Leibler divergence, which explains the minimizer in this family. Moonlab's native small-system calculations and the separately implemented NumPy/SciPy spectral statistics have different execution paths. A finite fit, a distribution of energy gaps, or a locally optimized tilt cannot determine an asymptotic extremal function. In the finite Heisenberg comparison the reported densities are 1/2 in the specified H₄ model and 3/4 in the cyclic group of order four. Holding the order at 64 gives a sharper comparison: the additive group (ℤ/4ℤ)³ has the published maximum 36, whereas the Heisenberg group has 32, and v0.18.0 completes **all 11/11 order-64 abelian 4-AP-free optima inside zero-Mathlib Lean 4.35.0** (`lean/Order64AbelianComplete.lean`, 12/12 `leanchecker` DAG, cross-checked by 345/345 CaDiCaL pure-RUP LRAT proofs in `lab/order64_lrat/`) alongside infinite non-abelian $D_{2n}/Q_{4n}/E_d^\pm$ laws and complete order-16/32 non-abelian atlases (`lab/nonabelian_atlas/`, `Q₃₂ = 8 < 9 ≤ α₃(A)`). At modulus five the odd-coordinate change makes the feasible sets equivalent. Prior projective geometry and affine restriction initially placed the maximum between 42 and 44; two independent self-contained proofs (`lean/HeisenbergH5.lean`, `lean/H5AffineCap.lean`, and dual Rust/Go/C++20 exhaustive refutations in `lab/heisenberg_h5/` and `lab/neon_frontier_chain/`) close the exact value at **α₄(H₅) = m₃(AG(3,5)) = 42**, while `lean/Exponent4GroupBound.lean` and `lean/Z4RankObstruction.lean` prove the universal exponent-4 bound 2|S| ≤ |G|+|G[2]| and the infinite sharp (ℤ/4ℤ)ⁿ dichotomy (equality iff n ∈ {1,2,3}). [Self-contained H₅=42 closure](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/heisenberg_h5/README.md) · [Order-64 Lean & LRAT](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/order64_lrat/README.md) · [Non-abelian atlases](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/nonabelian_atlas/README.md) · [Proof and primary literature](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/astra_heisenberg/five.md) · [Tsotchke bridge and native evidence](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/neon4-dossier/tsotchke-bridge/TSOTCHKE_ERDOS142_BRIDGE.md) · [Finite group comparison](https://github.com/0thernes/erdos-142-atlas/commit/facf1ea)

---

# Appendix R — Tsotchke repositories, execution and mathematical controls

<a name="atlas-appendix-r"></a>

November 30, 2026. Independent implementations are valuable when different descriptions of the same arithmetic object can fail in different ways. This appendix uses Eshkol to challenge a proposed atlas theorem by exhaustively enumerating ordinary subsets. It also identifies which projects can support larger investigations, the provenance of experiments on those projects, and the boundary between algorithmic evidence and an asymptotic proof.

The broader public inventory contains 30 repositories. GitHub identified the other three when queried for membership outside the personal account. They are mattneel/tuizr, ubernaut/obliterate and what-social-construct/homotopical-encrypt. The 27-account comparison below covers the personal and corporate repositories mirrored locally. Grok also published Eshkol and Rosette Wire certificate receipts and a native Moonlab annealing experiment. [GitHub public membership listing](https://api.github.com/users/tsotchke/repos?type=member&per_page=100) · [Expanded research report](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/grok-dossier/TSOTCHKE_MAP.md)

## An independent executable test that caught a false prediction

For fixed k, let rₖ(N) be the largest size of a subset of {1,…,N} containing no k-term arithmetic progression with positive step. An earlier atlas formula predicted rₖ(N)=N−1 throughout 3≤k≤N≤2k−1. This is a useful test input precisely because a plausible formula and a correctly computed result disagree. The companion Eshkol program visits every subset, scans all positive steps and starts and records total counts, the maximum and its multiplicity. The supplied Python checker instead forms equal-gap k-tuples, encodes them as bit masks and checks subset containment. Neither implementation uses the asserted formula in its search. [Eshkol source](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/docs/research/endpoint.esk) · [Independent Python checker](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/docs/research/verify_endpoint.py) · [Original atlas experiment](https://github.com/0thernes/erdos-142-atlas/blob/68c2e6c0ac2f3d0d9a4a2712f6a39637b607a182/lab/EXPERIMENTS_2026-11-30.md)

| N | k | Subsets visited | Admissible subsets | Maximum size | Distinct maximizers |
|---:|---:|---:|---:|---:|---:|
| 7 | 4 | 128 | 103 | 5 | 9 |
| 9 | 5 | 512 | 456 | 8 | 1 |
| 11 | 6 | 2,048 | 1,912 | 9 | 18 |
| 15 | 8 | 32,768 | 32,084 | 13 | 30 |

Across **35,456 subsets**, both implementations agreed on every row. The Eshkol run used the Windows x64 CPU compiler rebuilt from upstream commit 690b8453253b030e7abb307d2d93c65e0664e486, reporting v1.4.0-connection. It exited successfully with empty stderr. The compiler SHA-256 was 5cb026879e9833304b0d8aaf16730f2d121a564c5fead8ab21005d9dd6ad269d. The independent oracle used CPython 3.12.10. No GPU or quantum facility was requested. [Compiler source](https://github.com/tsotchke/eshkol/tree/690b8453253b030e7abb307d2d93c65e0664e486) · [Execution receipt](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/docs/research/execution.json)

**Why the discrepancy is decisive.** At N=2k−1 all unit-step k-term progressions have exactly one common site, k. The only step-two progression occupies every odd site. When k is even, deleting the center leaves that progression intact. A second deletion at 1 suffices. When k is odd the center hits every progression. At k≤N≤2k−2 there are only unit-step progressions, with nonempty intersection. Thus rₖ(N)=N−2 in the exceptional even-k equality case and N−1 elsewhere in this range. For k>N the answer is N. The general proof applies to infinitely many parameters. The experiment supplies independent finite controls for its boundary cases. The argument leaves the fixed-k, unbounded-N question open. [Erdős 142](https://www.erdosproblems.com/142)

### Reproduce the experiment

Keep the two linked source files in the same directory. Use Python 3.10 or later and a compatible native Eshkol compiler on PATH. From that directory run either of the following. The second command runs Eshkol itself and verifies all four rows. A compiler installed outside PATH can be selected with `--compiler PATH`. A separately captured UTF-8 stdout can instead be verified using `--output PATH`.

```sh
eshkol-run --no-stdlib -r endpoint.esk
python verify_endpoint.py
```

## Which tools offer leverage

| Tool | Evidence and implication for this research |
|---|---|
| **Eshkol** | First choice for an independent witness or small exhaustive checker. The same language previously reproduced the maximum of 16 occupied sites at period 59 for steps 1–27. That cyclic restricted problem differs from ordinary r₃(59). Publish the encoding, a positive and a negative case, compiler revision and expected counts with every result. [Published Eshkol checker and controls](https://github.com/0thernes/eshkol/blob/209c102368b621761d0d5cb6c84a9298a4e7c045/examples/mathematics_erdos_142_period_59.md) |
| **Moonlab** | A one-layer simulated circuit scored each subset by $S(A)=\lvert A\rvert-2T_3(A)$, where $T_3(A)$ counts the occupied triples. At $N=10$, the probability of obtaining an optimal subset was 2.34375% for uniform sampling, 6.14043% for the circuit and 69.74691% for random-order greedy insertion. The circuit angles were chosen at $N=8$. These probabilities measure solution quality. Wall-clock speed was outside the experiment. The separate Grover test supplied the optimal subsets as marked states and measured amplification. [Circuit, classical controls and results](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/astra_moonlab/circuit/README.md) · [Tested WebAssembly module](https://github.com/tsotchke/moonlab/blob/cd3b2347e3739327548708073d7e4ac710cc6a6c/docs/moonlab.wasm) · [Grover control implementation](https://github.com/tsotchke/moonlab/blob/cd3b2347e3739327548708073d7e4ac710cc6a6c/src/algorithms/grover.c) · [Public runtime](https://tsotchke.github.io/moonlab/) |
| **Quantum Geometric Tensor Library (QGTL)** | Useful if an atlas proposal makes a geometric observable explicit. In the earlier November 30 check, the native C kernels evaluated a model of all 1,024 subsets of [10]. State-dependent phase produced Berry curvature about 0.729875, and the metric/curvature entries agreed with independent rational quantities within 2.34×10⁻¹⁵. A common phase suppressed the curvature. Any inequality connecting this user-chosen state family to r₃ still needs a proof. [Tested kernel source](https://github.com/tsotchke/quantum_geometric_tensor/blob/770994aa8ddd858e6bb16eebb25250a7b9f67c96/src/quantum_geometric/distributed/differential_geometry.c) |
| **quantum_rng, classical_rng, and the corporate random-number API** | Seeded streams permit replay of shuffled candidates. The previously tested low-level quantum_rng mixer produced identical 512-byte streams in two fresh processes from the same seed. The separate corporate API labels its CHSH value as coming from simulated measurements. Source quality and statistical tests do not certify an extremal bound. Keep the seed and verify the resulting set deterministically. [Tested C implementation](https://github.com/tsotchke/quantum_rng/blob/1a77e77f803c63883349b658361c06401cd8ceb7/src/quantum_rng/quantum_rng.c) · [Software seed contract](https://github.com/tsotchke/quantum_rng/blob/1a77e77f803c63883349b658361c06401cd8ceb7/src/quantum_rng/quantum_rng.h) · [API verification](https://api.tsotchke.net/v1/qrng/verification) |
| **Rosette Wire and ULG** | Potential tools for exchanging execution evidence or inspecting models. Rosette Wire documents typed components, compositions, receipts and validators. A signed or reproducible run receipt still needs a verifier for its particular mathematical claim. ULG is a separate browser-native scientific environment. Neither was used to establish the endpoint result above. [Rosette Wire](https://github.com/tsotchke/rosette-wire) · [ULG](https://github.com/Tsotchke-Corporation/ulg) |
| **libirrep, tensorcore, PIMC, PINN and the spin model** | A representation-theory tool becomes relevant after identifying an action preserving the integer progression hypergraph; interval reflection is a genuine symmetry, while a cyclic translation generally changes boundary conditions. An Apple-specific tensor kernel needs matched hardware. Monte Carlo, differential-equation models and neural networks can propose candidates whose quality can then be measured against a bitset, greedy or SAT baseline. This appendix makes no implementation or timing claim for a #142 solver using these projects. [libirrep](https://github.com/tsotchke/libirrep) · [tensorcore](https://github.com/tsotchke/tensorcore) |

The most promising role for the ecosystem is to make a proposed extremizer portable across independent engines, or to falsify a mathematical claim before it enters a theorem registry. A lower-bound construction needs an admissible witness. An upper bound requires an exhaustive argument or a certificate bounding every candidate. A proof of an asymptotic equivalent requires both types of control with relative error tending to zero as N grows.

## Source identity, mirrors and website scope

The public owners are the GitHub individual **tsotchke** with 17 repositories and the organization **Tsotchke-Corporation** with 10. The corporation's profile links to the individual's flagship repositories. A brand appearing on both websites therefore need not imply two source implementations. Eshkol and Moonlab each have a separate Homebrew packaging repository. The standalone quantum_rng C library, the corporate Quantum-RNG-API and the Solana SDK are different packages. QGTL is the product name corresponding to quantum_geometric_tensor. Three repositories are GitHub forks, identified below. These facts were retrieved via GitHub's paginated owner listings and per-repository metadata. [Individual profile](https://github.com/tsotchke) · [Corporate profile and product links](https://github.com/Tsotchke-Corporation)

The audit matched exactly **1,596 advertised Git references across all 27 repositories**, including source, tags and pull-request references where advertised. Every canonical local mirror matched GitHub's symbolic default branch and commit. The earlier full-history check found these bare mirrors independent, non-shallow and connected. An older working-checkout collection on the same machine contained all 27 origins, 26 matching default commits and 12 shallow histories. The secondary ULG working copy was on the default branch `main`, 0 commits ahead and 70 behind. Its tracking reference, GitHub and the canonical mirror all pointed to `68093b696a`, a descendant of the checkout at `d3f7d91801`. The checkout had an unstaged change to `AGENTS.md` (+9/−239 lines). The arriving commits also change that file (+40/−4). The audit preserved the edited working copy at its original commit. GitHub reported the branch unprotected. Head comparisons apply to committed history; the workspace evidence does not equate uncommitted work, release assets or remote services with Git objects. The Eshkol project also has an independently maintained user fork (0thernes/eshkol), which contains scientific example code and sits outside the two publisher inventories. [Publisher repositories](https://github.com/orgs/Tsotchke-Corporation/repositories) · [Research fork bundle](https://github.com/0thernes/eshkol/tree/209c102368b621761d0d5cb6c84a9298a4e7c045/examples/erdos_142_periods)

All 56 Eshkol documentation pages, 30 tutorial pages and 41 embedded Run buttons were exercised in the separate public-site review on November 30. Its 117 retrieved assets matched the October 31 deployment, with 79 byte-identical to source master on November 30. The website and the current compiler therefore have distinct version evidence. The www.eshkol.ai and tsotchke.github.io/eshkol roots redirected to eshkol.ai. The browser Moonlab demo is a separate runtime; tsotchke.org publishes technical product pages, tsotchke.net hosts the desktop portal and api.tsotchke.net serves the RNG interface, while tsotchke.ai is a separate public product surface. Authenticated compute services and private repositories are outside this public inventory. [Language](https://eshkol.ai/) · [Language content manifest](https://eshkol.ai/content/pages.json) · [Corporate technology](https://tsotchke.org/technology/) · [Product portal](https://tsotchke.ai/) · [Public API](https://api.tsotchke.net/v1/openapi.json)

On December 1 a repeat HTTP check retrieved all 117 language-site URLs, each with the same SHA-256 as in the November 30 browser review. Of 17 corporate URLs, 15 returned HTTP 200. Fourteen matched their previous bytes and the contact page changed. The sitemap and the email-protection endpoint returned HTTP 404. The receipt records both digests for comparison and includes unsuccessful requests. [Per-URL receipt](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/docs/research/tsotchke-web-20261201.csv)

### Pinned inventory

A repository's presence in this table records coverage and provenance. Experimental results in this appendix identify the particular components that ran.

| Owner and repository | Default branch | Snapshot | Public Git refs | Upstream fork parent, if applicable |
|---|---|---|---:|---|
| [Tsotchke-Corporation/.github](https://github.com/Tsotchke-Corporation/.github) | main | [ea3554d93f](https://github.com/Tsotchke-Corporation/.github/commit/ea3554d93f970e6aaf1e19eaf1c3f7bb82b4b4a9) | 2 | — |
| [Tsotchke-Corporation/bonsai-fidelity-study](https://github.com/Tsotchke-Corporation/bonsai-fidelity-study) | main | [09f59af208](https://github.com/Tsotchke-Corporation/bonsai-fidelity-study/commit/09f59af208498e912c1999080feebab72191d59d) | 3 | — |
| [Tsotchke-Corporation/GeoRefine](https://github.com/Tsotchke-Corporation/GeoRefine) | release/v1.1.1 | [a7f1f701e4](https://github.com/Tsotchke-Corporation/GeoRefine/commit/a7f1f701e4a24916aa5e15e21739562ed0835b0d) | 23 | — |
| [Tsotchke-Corporation/logo-lab](https://github.com/Tsotchke-Corporation/logo-lab) | main | [19ff17fa68](https://github.com/Tsotchke-Corporation/logo-lab/commit/19ff17fa68aa9347bc6faff0e75baa887df70e44) | 1 | — |
| [Tsotchke-Corporation/OBLITERATUS](https://github.com/Tsotchke-Corporation/OBLITERATUS) | main | [a5a1ffa584](https://github.com/Tsotchke-Corporation/OBLITERATUS/commit/a5a1ffa5849b442cf188b3c03fd4de71ddf5bdcc) | 2 | elder-plinius/OBLITERATUS |
| [Tsotchke-Corporation/pq-consensus-bandwidth](https://github.com/Tsotchke-Corporation/pq-consensus-bandwidth) | main | [245c3be58e](https://github.com/Tsotchke-Corporation/pq-consensus-bandwidth/commit/245c3be58edfe600ccfe799619a7939039039617) | 3 | — |
| [Tsotchke-Corporation/quantum-quake](https://github.com/Tsotchke-Corporation/quantum-quake) | master | [904094a9c3](https://github.com/Tsotchke-Corporation/quantum-quake/commit/904094a9c37727e8b29d167c5a1c5bdcf292a872) | 5 | mrdoob/three-quake |
| [Tsotchke-Corporation/Quantum-RNG-API](https://github.com/Tsotchke-Corporation/Quantum-RNG-API) | master | [b02c7039ca](https://github.com/Tsotchke-Corporation/Quantum-RNG-API/commit/b02c7039ca40f5975cafb0c147beb4bdbc9202bc) | 5 | — |
| [Tsotchke-Corporation/SolanaQuantumFlux](https://github.com/Tsotchke-Corporation/SolanaQuantumFlux) | master | [7c951ef066](https://github.com/Tsotchke-Corporation/SolanaQuantumFlux/commit/7c951ef06640ec1a6b8da1247d25381846eed8c9) | 3 | — |
| [Tsotchke-Corporation/ulg](https://github.com/Tsotchke-Corporation/ulg) | main | [68093b696a](https://github.com/Tsotchke-Corporation/ulg/commit/68093b696a1258f600ed296d4be87ea7e48b0eac) | 7 | — |
| [tsotchke/asteroids](https://github.com/tsotchke/asteroids) | main | [a84fa1602f](https://github.com/tsotchke/asteroids/commit/a84fa1602f905914f03351c032b99c1f19b337aa) | 2 | — |
| [tsotchke/classical_rng](https://github.com/tsotchke/classical_rng) | main | [b9c2a10940](https://github.com/tsotchke/classical_rng/commit/b9c2a109401bb58b1658035e51475062c65ecc1e) | 2 | — |
| [tsotchke/eshkol](https://github.com/tsotchke/eshkol) | master | [690b845325](https://github.com/tsotchke/eshkol/commit/690b8453253b030e7abb307d2d93c65e0664e486) | 1369 | — |
| [tsotchke/gpt2-basic](https://github.com/tsotchke/gpt2-basic) | main | [f1d51a48c3](https://github.com/tsotchke/gpt2-basic/commit/f1d51a48c37309714bf63f3ebae524814fa5c40b) | 44 | — |
| [tsotchke/homebrew-eshkol](https://github.com/tsotchke/homebrew-eshkol) | main | [7cc5d130f2](https://github.com/tsotchke/homebrew-eshkol/commit/7cc5d130f296fc98065f1cde172707a5fa8f56f7) | 3 | — |
| [tsotchke/homebrew-moonlab](https://github.com/tsotchke/homebrew-moonlab) | main | [96506422cb](https://github.com/tsotchke/homebrew-moonlab/commit/96506422cb423d98b8ca9c67ad58fb5af9ca3b83) | 1 | — |
| [tsotchke/libirrep](https://github.com/tsotchke/libirrep) | master | [6c6acab796](https://github.com/tsotchke/libirrep/commit/6c6acab7960bd747d32bc841c9d1f61a0051f1b7) | 5 | — |
| [tsotchke/llm-arbitrator](https://github.com/tsotchke/llm-arbitrator) | master | [5672fbdae8](https://github.com/tsotchke/llm-arbitrator/commit/5672fbdae8deee7f26efd27b49f95fe6e4d90f2d) | 1 | — |
| [tsotchke/moonlab](https://github.com/tsotchke/moonlab) | master | [cd3b2347e3](https://github.com/tsotchke/moonlab/commit/cd3b2347e3739327548708073d7e4ac710cc6a6c) | 69 | — |
| [tsotchke/PIMC](https://github.com/tsotchke/PIMC) | main | [39222e8695](https://github.com/tsotchke/PIMC/commit/39222e8695a0cc42fedc538fd233838b34526da8) | 3 | — |
| [tsotchke/PINN](https://github.com/tsotchke/PINN) | main | [8ec293633e](https://github.com/tsotchke/PINN/commit/8ec293633e4716f7c93d04a34b573afb4032e9d4) | 1 | — |
| [tsotchke/quantum_geometric_tensor](https://github.com/tsotchke/quantum_geometric_tensor) | master | [770994aa8d](https://github.com/tsotchke/quantum_geometric_tensor/commit/770994aa8ddd858e6bb16eebb25250a7b9f67c96) | 1 | — |
| [tsotchke/quantum_rng](https://github.com/tsotchke/quantum_rng) | master | [1a77e77f80](https://github.com/tsotchke/quantum_rng/commit/1a77e77f803c63883349b658361c06401cd8ceb7) | 10 | — |
| [tsotchke/rosette-wire](https://github.com/tsotchke/rosette-wire) | main | [bb34bbe753](https://github.com/tsotchke/rosette-wire/commit/bb34bbe7536f2ea9829dc302c6a578e9fdd877a0) | 2 | RichardHoekstra/rosette-wire |
| [tsotchke/simple_mnist](https://github.com/tsotchke/simple_mnist) | master | [19824248ae](https://github.com/tsotchke/simple_mnist/commit/19824248ae9a9815b279e70a0a4850cb39643703) | 2 | — |
| [tsotchke/spin_based_neural_network](https://github.com/tsotchke/spin_based_neural_network) | main | [9e8f2d0cd5](https://github.com/tsotchke/spin_based_neural_network/commit/9e8f2d0cd5ee6eab5e297ad626e1f60aed6b0fef) | 5 | — |
| [tsotchke/tensorcore](https://github.com/tsotchke/tensorcore) | master | [553823c7c5](https://github.com/tsotchke/tensorcore/commit/553823c7c56807f70ef3f628e491ba307df43b7d) | 22 | — |

---

# Appendix S — Contributor evidence and reproducibility

<a name="atlas-appendix-s"></a>

This audit follows the research record through Git revision `056b43a42fc7aeee3c9e82894024cc8db6757b1f` on 30 November 2026, Pacific time. The December 1, 00:05 Manila briefing describes an earlier state of the same research day. Model names below identify the contributors credited in the deposited records. Authorship metadata alone cannot establish independence. A distinct implementation, a new certificate verifier, and a second run of the same program each provide different evidence. [Audited tree](https://github.com/0thernes/erdos-142-atlas/tree/056b43a42fc7aeee3c9e82894024cc8db6757b1f) · [Seat provenance](https://github.com/0thernes/erdos-142-atlas/blob/056b43a42fc7aeee3c9e82894024cc8db6757b1f/seats/PROVENANCE.md)

**Reported.** The project owner also names DeepSeek among the tools used. Attribution of a particular theorem, proof file or certificate to DeepSeek remains unverified. The seat reports identify Antigravity as a platform used for Opus and Neon work. [Contributor register](https://github.com/0thernes/erdos-142-atlas/blob/676a16add133b584d6a647f4d96c331f9a208cd2/grok-dossier/pages/contributors.json)

The unrestricted problem asks for asymptotic information on the largest subset of an interval of length $N$ avoiding *every* nonconstant $k$-term arithmetic progression. Write its cardinality as $r_k(N)$. The atlas's exact density ladder concerns a different quantifier. For a fixed step bound $D$, let $f_D(n)$ be the largest number of sites in an interval of length $n$ avoiding three-term progressions of steps 1 through $D$. The limiting density is $\beta_3(D)$. Large certified changes in this quantity can coexist with the unresolved unrestricted asymptotic. [Original problem](https://www.erdosproblems.com/142) · [Raff and Zeilberger, 2009](https://arxiv.org/abs/0907.2831)

## Contributions and checks

### MiniMax Code

The 30 November seat report identifies its runtime as M3.1-Flash. The research charter uses the label MiniMax 3.1 Pro. Attribution here follows the artifact under review. MCode supplied its own maximum-cycle-mean solver, upper-potential verifier and periodic witness checker. They reproduced 24 graph certificates and exhaustively classified all 256 subsets of the first eight differences. Exactly 54 families achieve density $4/9$ and 202 have greater density. There are 13 minimal families achieving $4/9$ and 19 maximal families above it. The lane also reported 69 interval integer-program comparisons and runs for six additional parameter choices. Several of the corresponding values already appear in Raff and Zeilberger. [Seat report](https://github.com/0thernes/erdos-142-atlas/blob/056b43a42fc7aeee3c9e82894024cc8db6757b1f/seats/mcode-report.md) · [Verifier](https://github.com/0thernes/erdos-142-atlas/blob/056b43a42fc7aeee3c9e82894024cc8db6757b1f/mcode-lab/probe/mcode_verify.py) · [Parameter results](https://github.com/0thernes/erdos-142-atlas/blob/056b43a42fc7aeee3c9e82894024cc8db6757b1f/mcode-lab/results/extended_cutoffs.json)

The one-command review run exhausted memory inside HiGHS at cutoff 8. A single-threaded component replay completed the remaining sweeps and all 48 small powerset comparisons. Searching periods up to 40 yields $6/19$ at cutoff 12, while the unrestricted-period optimum for that fixed cutoff is $56/177$. The difference $2/3363$ gives a small, explicit counterexample to inferring an optimal periodic density from that search horizon. A later MCode witness audit also split the COMB-040 numerical value from its original defective Klein-bottle witness. [MCode results](https://github.com/0thernes/erdos-142-atlas/tree/056b43a42fc7aeee3c9e82894024cc8db6757b1f/mcode-lab/results) · [Witness correction](https://github.com/0thernes/erdos-142-atlas/commit/e786f6b)

### Grok

The initial seat report classified 71 findings. A subsequent summary assembled a separate 53-row results ledger and 15 errata. For four interval registers, Grok supplied 326 lower witnesses and SAT upper-bound instances through $N=77,67,102,80$ for $k=3,4,5,6$, respectively. Astra subsequently reconstructed all 312 nontrivial negative instances and matched their input hashes. Fourteen requested thresholds exceeded the number of sites outright. The archived verification records report acceptance of all 312 proofs, of which 296 have nonempty traces. There are 66,721,254 proof lines. [Initial report](https://github.com/0thernes/erdos-142-atlas/blob/056b43a42fc7aeee3c9e82894024cc8db6757b1f/seats/grok-report.md) · [Dated results ledger](https://github.com/0thernes/erdos-142-atlas/blob/056b43a42fc7aeee3c9e82894024cc8db6757b1f/seats/grok-results-ledger.tsv) · [Encoding proof and scope](https://github.com/0thernes/erdos-142-atlas/blob/056b43a42fc7aeee3c9e82894024cc8db6757b1f/lab/astra_audit/encoding-proof.md) · [Verification receipts](https://github.com/0thernes/erdos-142-atlas/blob/056b43a42fc7aeee3c9e82894024cc8db6757b1f/lab/astra_audit/trace-replay.tsv)

The review checked all 326 witnesses, matched all 312 decompressed proof digests against the privately retained traces, and invoked the independent proof checker on 238 distinct cases. The selection favored smaller cases. The other 74 have prior checker records and fresh digest matches. Public readers can reconstruct the formula for a selected case and check a retained proof when they have its bytes. The later Grok C and Python cutoff programs replicated Astra's exact density ladder through 38 using the same strict-prefix idea and separately written implementations. [Single-case replay tool](https://github.com/0thernes/erdos-142-atlas/blob/056b43a42fc7aeee3c9e82894024cc8db6757b1f/lab/astra_audit/verify_grok_proof.py) · [Independent density replay](https://github.com/0thernes/erdos-142-atlas/blob/056b43a42fc7aeee3c9e82894024cc8db6757b1f/grok-dossier/beta_ladder/README.md)

**December 1 replay (computer-assisted).** A subsequent computation regenerated the 312 finite interval formulas and their proofs from the public source. For every case, the DIMACS, DRUP and LRAT digests matched the archived records and the independent checker accepted the LRAT. All 26 cyclic four-term cases at cutoff 22, covering periods 23 through 48, also reproduced their archived proof digests and received affirmative verdicts. Each finite instance has its own threshold and witness. [Interval replay](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/grok-dossier/lab/verified_sat/replay-2026-12-01/README.md) · [Cyclic replay](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/grok-dossier/certs/cyclic_k4_d22/independent-replay/README.md)

### Neon 4

Neon's Rust work established the plateau $\beta_3(D)=8/27$ for $19\leq D\leq 26$. The cutoff-19 upper graph has 14,273,328 vertices and 19,925,242 edges. A period-27 word of weight eight avoids every step through 26. The graph upper bound at the first cutoff and the witness at the last imply the entire plateau by monotonicity. A separately written verifier checks both components. [Neon report](https://github.com/0thernes/erdos-142-atlas/blob/056b43a42fc7aeee3c9e82894024cc8db6757b1f/seats/neon-report.md) · [Plateau reconstruction](https://github.com/0thernes/erdos-142-atlas/blob/056b43a42fc7aeee3c9e82894024cc8db6757b1f/lab/neon_plateau_replay/README.md)

The Neon Lean project formalizes constructions and finite witnesses for inclusion-maximal progression-free sets. Its exact result $s_3(16)=4$ concerns the *minimum size of a maximal set* under inclusion. A source build and axiom audit of 40 selected declarations found 11 using classical choice and none using `sorryAx`. A deliberately altered finite claim failed verification. The all-interval square-root order of the three-term saturation minimum has prior art in Csajbók and Nagy. The Lean construction, explicit witnesses and checks remain useful contributions. Neon also deposits exact rational certificates for a specified second-round Sherali–Adams relaxation on 16–19 sites. [Formal sources](https://github.com/0thernes/erdos-142-atlas/tree/056b43a42fc7aeee3c9e82894024cc8db6757b1f/neon4-dossier/lean/Neon4Erdos142) · [Finite relaxation checker](https://github.com/0thernes/erdos-142-atlas/blob/056b43a42fc7aeee3c9e82894024cc8db6757b1f/neon4-dossier/lab/verify_sa_round2_certs.py) · [Csajbók and Nagy](https://arxiv.org/abs/2401.06283)

### Astra

Astra reconstructed the SAT encoding, replayed Neon's upper graph, and replaced a provisional $384/1321$ upper bound at cutoff 27 by a matching upper certificate. Give each selected site score 5 and each unselected site score −2. Removing a prefix of nonpositive score leaves a remaining total at least as large. The exhaustive search found 79,685 admissible strictly-positive-prefix search nodes, counting the empty root, with maximum score 30. Level 63 is empty. Thus $7f_{27}(n)\leq 2n+30$ for every interval. A weight-eight period-28 word attains limiting density $2/7$. The certificate also records two maximizing periodic orbits up to translation. [Earlier bound](https://github.com/0thernes/erdos-142-atlas/blob/056b43a42fc7aeee3c9e82894024cc8db6757b1f/lab/astra_multilag/README.md) · [Upper certificate, orbit proof and witness](https://github.com/0thernes/erdos-142-atlas/blob/056b43a42fc7aeee3c9e82894024cc8db6757b1f/lab/astra_cyclic27/README.md)

Subsequent finite integer invariants certify $8/29$ at 28, $10/37$ at 29–36, and $10/39$ at 37–38. At cutoff 39 the pinned lower and upper endpoints are $3/13$ and $61/250$. The separate order-two Boolean moment calculation proves its first strict half-density improvement on an interval of length 17. That result uses degree-four moments and a positive semidefinite matrix. Its hypothesis and certificate must travel with it when it is cited alongside the Sherali–Adams calculations. [Density certificates](https://github.com/0thernes/erdos-142-atlas/blob/056b43a42fc7aeee3c9e82894024cc8db6757b1f/lab/astra_prefix_density/README.md) · [Independent C++ verification](https://github.com/0thernes/erdos-142-atlas/tree/056b43a42fc7aeee3c9e82894024cc8db6757b1f/lab/astra_prefix_crosscheck) · [Moment relaxation and rational checks](https://github.com/0thernes/erdos-142-atlas/blob/056b43a42fc7aeee3c9e82894024cc8db6757b1f/lab/astra_lasserre2/README.md)

### Claude Opus

The FO-prefixed seat report identifies Claude Opus 5.5 via Antigravity and distinguishes this work from the Fable 5.2 record. Its formal audit exhibited a vacuity in the unconstrained asymptotic-answer template and supplied a comparison between two arithmetic-progression conventions. Its quantitative bridge derives a consequence assuming the named quantitative-density theorem. A separate C branch-and-bound bundle records values for three-term progression avoidance through 152, four-term through 109, and five-term through 107. A fresh serial build reproduced all 100 three-term values through 100 and all 45 maximum-set counts through 45. At 45 there are 99 sets attaining size 16. The more expensive archived upper-bound runs were only partly rerun. [Seat report](https://github.com/0thernes/erdos-142-atlas/blob/056b43a42fc7aeee3c9e82894024cc8db6757b1f/seats/opus-report.md) · [Formal bridge](https://github.com/0thernes/erdos-142-atlas/blob/056b43a42fc7aeee3c9e82894024cc8db6757b1f/opus-dossier/lean/Opus142Bridge.lean) · [Vacuity proof](https://github.com/0thernes/erdos-142-atlas/blob/056b43a42fc7aeee3c9e82894024cc8db6757b1f/opus-dossier/lean/Opus142Vacuity.lean) · [Computation bundle](https://github.com/0thernes/erdos-142-atlas/tree/056b43a42fc7aeee3c9e82894024cc8db6757b1f/erdos142-opus-computation)

### OpenCode Go and imported research

The GLM 5.3 OpenCode Go seat coordinated the claim register, adversarial review, deduplication and white paper. Its Google AI Search dossier organizes a supplied research transcript and points to investigations, sources and corrections. A proposal in that transcript establishes a dated lead. Credit for a theorem or computation belongs with its proof or executable artifact. Identical copies of the Codex solver in another contributor's audit folder provide a reproducibility check, alongside independently implemented MCode, Neon, Astra and Grok verifiers for specifically overlapping claims. [Coordinator charter](https://github.com/0thernes/erdos-142-atlas/blob/056b43a42fc7aeee3c9e82894024cc8db6757b1f/seats/glm.md) · [Transcript digest](https://github.com/0thernes/erdos-142-atlas/blob/056b43a42fc7aeee3c9e82894024cc8db6757b1f/google-ai-search/DIGEST.md) · [Table generator](https://github.com/0thernes/erdos-142-atlas/blob/056b43a42fc7aeee3c9e82894024cc8db6757b1f/scripts/gen_tables.py) · [Opus dossier](https://github.com/0thernes/erdos-142-atlas/blob/056b43a42fc7aeee3c9e82894024cc8db6757b1f/opus-dossier/DOSSIER.md)

## Corrections, priority and limits

The Manila briefing predates the fixed-cutoff closure and its replay. The published chain runs from the earlier 53-item ledger (`24d254e`) to the errata integration (`e01a644`), the strict-prefix code (`f9178b6`), the cutoff-27 theorem record (`443fca1`), the extension through 38 (`6aa0018`), and the independent C/Python replay (`056b43a`). Later revisions can be compared against these pins without rewriting the provenance of the original claims. [Earlier briefing](https://github.com/0thernes/erdos-142-atlas/blob/056b43a42fc7aeee3c9e82894024cc8db6757b1f/seats/grok-state-of-atlas.md) · [Errata integration](https://github.com/0thernes/erdos-142-atlas/commit/e01a644) · [Cutoff-27 record](https://github.com/0thernes/erdos-142-atlas/commit/443fca1)

Raff and Zeilberger's published finite-cutoff table already reaches 17 for $k=3$ and 8 for $k=4$. OEIS A051013 contains counts of three-term-progression-free subsets through 80, A262347 contains counts of maximum sets through 140, and A304884 records the cyclic size sequence. These comparisons retract several earlier priority claims. The additional cutoff certificates have precise, reproducible statements. Establishing worldwide priority would require a larger bibliographic investigation. [Raff and Zeilberger](https://arxiv.org/abs/0907.2831) · [All subsets](https://oeis.org/A051013) · [Maximum sets](https://oeis.org/A262347) · [Cyclic sizes](https://oeis.org/A304884) · [Detailed corrections](https://github.com/0thernes/erdos-142-atlas/blob/056b43a42fc7aeee3c9e82894024cc8db6757b1f/seats/grok-state-of-atlas.md)

The `sorry`-free assertion applies to specified declarations. The patched Erdős statement at this pin has two unfinished proof sites. Likewise, the formal constant certificate for the Behrend-type lower bound has external authorship and a pinned replay. Its assumptions and numerical threshold must be cited with the claim. The ratio note relies on an unrefereed upper-bound input and proves a zero liminf for *some* adjacent pair of indices between 3 and 65. Identifying that pair, proving its ratio tends to zero, or determining an asymptotic equivalent for $r_3(N)$ would go beyond the results documented here. [Patched statement](https://github.com/0thernes/erdos-142-atlas/blob/056b43a42fc7aeee3c9e82894024cc8db6757b1f/lean/Erdos142Patched.lean) · [Constant replay](https://github.com/0thernes/erdos-142-atlas/blob/056b43a42fc7aeee3c9e82894024cc8db6757b1f/seats/astra-constant-replay.md) · [Conditional ratio argument](https://github.com/0thernes/erdos-142-atlas/blob/056b43a42fc7aeee3c9e82894024cc8db6757b1f/lab/RATIO_NOTE.md)

After the source pin, the later Neon revision sharpened the cutoff-39 upper bound to 4/17, leaving a width of 1/221 with the period-52 witness. [Later certificate](https://github.com/0thernes/erdos-142-atlas/tree/7282a08d687ebcd5d0a5a70c54d48717166b8102/neon4-dossier/tsotchke-bridge/results) Revision 104dee4 then closed the interval and certified 3/13 at every cutoff 39 through 51. [Exact result](https://github.com/0thernes/erdos-142-atlas/blob/104dee455f91360e21a75b4fd79f651cf8b79f4d/lab/astra_prefix_crosscheck/cutoff39.md).

---

# Appendix T — Proof of the thirteen-cutoff plateau

<a name="atlas-appendix-t"></a>

**APFX2 · problem · computer-assisted · fixed.** For every integer 39 ≤  D ≤ 51, the largest limiting density avoiding all arithmetic triples with differences in [1,D] equals 3/13. At D=39 the finite certificate gives 13 f₃₉(n) ≤ 3n+85 for every interval length. The proof also bounds f_D(n) throughout the plateau. The original calculation stopped at 51. The later [cutoff-52 proof](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/cutoff52-64/README.md) gives 14/65 through 64. The result concerns fixed common differences. Priority beyond the checked literature is unverified. [Published finite model](https://arxiv.org/abs/0907.2831)

## Upper certificate

The positive-prefix verifier at cutoff 39 completed with 11,481,450 histories, 11,504,656 queue visits and 11,503,082 checked transition inequalities. Its greatest label was 85. Removing nonpositive prefixes reduces verification of the global bound to the strictly positive words. For each reachable history ending in one, the labels dominate the change in surplus along every legal jump to the next one. Every admissible word thus has surplus at most 85. Division by 13n gives the upper density 3/13. [Induction and transition rule](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/astra_prefix_crosscheck/README.md) · [Integer verifier](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/astra_prefix_crosscheck/check.cpp) · [Replay output](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/astra_prefix_crosscheck/cutoff39.tsv)

## Independent upper proof by length

A second C++ implementation groups words by their exact length and final 78 bits. It appends a single bit, explicitly tests every possible prior pair at distances d,2d, and keeps the greatest positive surplus at each history. At a fixed length every continuation of a lower-scoring word is also possible from the higher-scoring representative if it keeps its score positive. Induction on length therefore preserves the maximum and the existence of every legal strictly positive continuation. The run attained surplus 85, and the entire frontier was empty at length 243. No later length can contain a positive-prefix word. At length 41 the word `11011000011011000000000000011011000011011` has 16 ones and attains surplus 85. This proves the same uniform bound by a different state enumeration and establishes sharpness of the additive constant. Both replays use the displayed mathematics and separate implementations. [All 243 levels](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/astra_prefix_crosscheck/layers39.tsv) · [Bit-by-bit verifier](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/astra_prefix_crosscheck/layers39.cpp)

~~~sh
g++ -O3 -std=c++17 layers39.cpp -o layers39
./layers39
~~~

## Periodic construction

Repeat the 12 residues 0,1,3,7,8,10,18,32,37,38,41,43 modulo 52. Checking every cyclic start and every step from 1 through 51 gives zero forbidden triples in all 2,652 comparisons. At step 52 every occupied start completes a triple. For 39 ≤  D ≤ 51 monotonicity now gives 3/13 ≤ β₃(D) ≤ β₃(39) ≤ 3/13. A different period-65 word attains the next plateau.

## Reproduction

From this directory, run the following two commands. A successful upper replay emits the data row in the receipt. A budget-limited run emits `LIMIT` and supplies no upper inequality.

~~~sh
g++ -O3 -std=c++17 check.cpp -o check
./check 39 3 13 16000000 35000000
~~~

This standard-library Python check independently verifies the lower endpoint across the entire plateau.

~~~python
A = {0, 1, 3, 7, 8, 10, 18, 32, 37, 38, 41, 43}
hits = [sum(a in A and (a+d) % 52 in A and (a+2*d) % 52 in A
            for a in range(52)) for d in range(1, 53)]
assert hits == [0] * 51 + [12]
~~~

Neon's earlier input at 4/17 and its resource-limited 7/30 run are preserved as intermediate results. [Earlier receipts](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/neon4-dossier/tsotchke-bridge/results/beta3_D39_4_over_17_receipt.tsv)

At the original certificate revision `104dee4`, the LF SHA-256 of the C++ verifier was `92ffc8f2a23798d8b9fd979e93e8ac69e0e130a5dad3d67a0134e4b55c66b769`. The LF receipt digest is `f84c0af4d13b6ee38b1351bb6553b7be9a17cac30a5b5bc963166a2ca99bc3a9`.

---

# Appendix U — Frontier results, primary benchmarks and contributor evidence

<a name="atlas-appendix-u"></a>

**6 December 2026, Pacific time (atlas release v0.22.0, Edition 10.0).** This addendum extends the record tables, novelty assessment, contributor credits and open questions of Paper I from its edition 3.0 baseline (**53faf82**, with COMB-042, COMB-043 at **02dd73e**, and the four-term cutoff-22–26 proofs from **19bda11**) through the full **v0.22.0** frontier: **complete closed half-plane Lasserre linear blindness** ($L_r^+(H_k(N)) = \Omega_{r,k}(N)$ for every $r \ge 1, k \ge \max(3, r + 1), N$ in 6-kernel `Lasserre2LinearBarrier` / `HigherOrderLasserreBarrier` / `CriticalLasserreLinearBarrier` + standalone Palomar packages `palomar_higher_lasserre` and `palomar_critical_lasserre`, plus sharp $(2, 3)$ pair-level sub-diagonal obstruction at $L_3(H_3)$), **complete 6-kernel zero-LRAT 16-orbit classification of all $102{,}942$ central-$N_8$ order-64 exponent-4 groups** (`Order64Exponent4Classification`: 35-gap impossibility, $4/4$ rank-3 bounce refuting commutator-rank monotonicity, pure-algebraic $\mathrm{Twist}_2 = 34$), **exact higher-$k$ Rook–Følner Sherali–Adams limits & cyclic closures** ($\mathrm{SA}_2(H_6) = 105/136$, $\mathrm{SA}_2(H_8) = 301/358$, $\mathrm{SA}_3(H_3) \le 848/2177 < 46/117 < 2/5$, $\mathrm{SA}_3(\mathbb{Z}_{11})=\mathrm{SA}_3(\mathbb{Z}_{13})=8/21$, $\mathrm{SA}_2(\mathbb{Z}_{11}, k=7)=186/229$ in `RookFolnerExactExt`), **100% unconditional all-$N$ strict 4-AP Avoider–Enforcer classification** (`AvoiderEnforcerK4Unconditional`, 8 reflection-reduced shards), triple-crown open cutoff plateau breaks (`CutoffFrontierV021`: $17/91\le\beta_3(85\text{--}90)\le 5/26$, $21/55\le\beta_4(35\text{--}54)\le 5/13$, $5/9\le\beta_5(25\text{--}26)\le 11/19$), universal prime-$k$ saturation $s_p(p^t)\le(p-1)^t$ + exact $s_5(1\text{--}42), s_6(1\text{--}35)$ (`HigherKSaturation`), alongside the full `v0.20.0` foundation (`β_3(1..84)`, `β_4(1..34)`, `β_6(1..10)`, `Q6 = 6/13`, `L_3^+ < L_2^+`, 11/11 order-64 abelian + 5-group staircase, `H_5 = 42`, order-16/32 atlases, `M_MF(5) = 28`, `N = 104` Q9 break, 13 single-topic journal papers in `papers/journal/`, and `134` default Lean 4.35.0 targets / `474` `.lean` files (`342` proved-tier) / `6,300` proved-tier theorems / `524` audited root axioms). Erdős #142 asks for an asymptotic equivalent for the largest progression-free subset of an interval when every positive common difference is allowed. That question remains open for each fixed progression length $k\ge3$. [Paper I, edition 10.0](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/papers/suite/E142-P1-Main-White-Paper.md) · [Single-Topic Journal Suite](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/papers/journal/INDEX.md) · [Four-Pillar Gold Standard Preprint](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/papers/four-pillar-frontier/four_pillar_frontier.pdf) · [Exact Barriers & Saturation v1.1](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/papers/exact-barriers-order64-saturation/erdos142_barriers_sat_order64.pdf) · [Edition corrections](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/papers/suite/ERRATA-v0.4.0.md) · [Baseline tree](https://github.com/0thernes/erdos-142-atlas/tree/53faf82ac127175390d4e1c64de14ea31bdd8516) · [Erdős #142](https://www.erdosproblems.com/142)

## Tables 1–2 and open questions Q3–Q4 — the cutoff records

Let $f_{k,D}(n)$ be the largest size of a subset of $[1,n]$ avoiding $k$-term progressions with step in $\{1,\ldots,D\}$. Write $\beta_k(D)=\lim_{n\to\infty} f_{k,D}(n)/n$. Raff and Zeilberger established the rationality of this limit and printed a table in their 2009 preprint, published in 2010. Their 2024 supplement separately gives three-term periodic words through $D=13$, with $D=12$ omitted. These are different benchmarks. [Printed table, p. 2](https://arxiv.org/pdf/0907.2831#page=2) · [Authors' supplement and publication details](https://sites.math.rutgers.edu/~zeilberg/mamarim/mamarimhtml/szemeredi.html)

| Progression length | Last cutoff in the printed table | Last consecutive exact cutoff in this atlas | Additional exact entries | Enclosure after the last exact cutoff |
|---:|---:|---:|---:|---|
| 3 | 17 | 84 | 67 | Exact $14/65$ ($52\text{--}64$, intercept 466), **$14/69$ ($65\text{--}68$, intercept 530)**, and **$1/5$ ($69\text{--}84$, intercept 39)** ([Cutoffs 52–64](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/cutoff52-64/README.md) · [`Cutoff65Plateau.lean`](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lean/Cutoff65Plateau.lean) · [`Cutoff69Plateau.lean`](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lean/Cutoff69Plateau.lean)); next open cutoff **$D=85$**. |
| 4 | 8 | 34 | 26 | Exact $2/5$ through $D=34$ (sharp intercept 32; [certificate and witness](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/cutoff27-34/README.md)); next open cutoff $D=35$ has period-55 lower witness $21/55$ valid through $D=54$. |
| 5 | 5 | 24 | 19 | $5/9\le\beta_5(D)\le11/19$ for $D=25,26$ (AG21B8). The [period-limited optimum](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/dflow17/k5/README.md) is $5/9$ through period 55. |
| 6 | 5 | 11 | 6 | Exact $\beta_6(5)=11/15$, $\beta_6(6)=5/7$, $\beta_6(7)=28/41$, $\beta_6(8)=277/412$, $\beta_6(9)=75/112$, $\beta_6(10)=17/26$, [earlier certificates](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/zig_dflow_frontier/README.md). [Angle 17](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/dflow17/README.md) gives $\beta_6(11)=58/89$ and $\beta_6(12)\le154/237$. |

**Finite comparison at four-term cutoff 22 (`proof-checked`).** Neon's certificate bounds $f_{4,22}(n)$ by $\lfloor(7n+82)/16\rfloor$. Grok's first certificate gives $\lfloor(13n+178)/31\rfloor$. The two affine expressions agree at $n=34$. Their integer parts still agree at $n=77$, when both are 38. At every $n\ge78$ the second integer bound is strictly smaller. For instance, at $n=78$ the two bounds are 39 and 38. Lean checks both thresholds directly. The certificate searches supply the two starting inequalities. [Lean arithmetic](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lean/CertificateGap.lean) · [Neon's certificate](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/neon4-dossier/tsotchke-bridge/results/beta4_D11_22_exact_cert.txt) · [Grok's certificate and replay record](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/grok-dossier/lab/prefix_cert/RESULTS.md)

**The third certificate (`computer-assisted`).** Grok's next search gives $43f_{4,22}(n)\le18n+248$. The saved logs report 83,025,710 histories, 83,356,108 edges and maximum label 248. Neon's checker reached the same counts. A separate program verified the exported labels. The period-27 word still gives the lower bound $11/27$. At that stage the interval had width $13/1161$. [Round-five inputs, commands and output digests](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/grok-dossier/lab/prefix_cert/RESULTS.md) · [Raw run summaries](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/grok-dossier/lab/prefix_cert/runs_k4_D22.txt)

**Proof-checked comparison of the last two integer bounds.** The difference between the unrounded third and second bounds is $(34-n)/1333$. After rounding down, the third bound is at least as strong at every length. The first strict improvement occurs at $n=65$ (32 versus 33). Both bounds equal 560 at $n=1324$. The third is strictly smaller at every length from 1325 onward. These thresholds concern two explicit upper bounds on the finite maximum. [Four Lean comparison theorems](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lean/CertificateGap.lean)


**The earlier 23/55 upper certificate (`computer-assisted`).** The earlier independent run exhausted its hash table. With $2^{28}$ slots the same Neon transition checker finished. Its 94,724,059 histories, 95,095,130 edges and maximum surplus 318 agree with Grok's label search and dump check. Positive-prefix induction gives $55f_{4,22}(n)\le23n+318$ for every $n$. The smaller upper density improves on $18/43$ by $1/2365$. The best lower construction known at that stage left a gap of $16/1485$. Worldwide priority is unverified. [Input, output, hashes and scope](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/cutoff22-23-55/README.md) · [Original search and dump verification](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/grok-dossier/lab/prefix_cert/runs_k4_D22.txt)

**Sharp additive constants (`proof-checked`).** A deposited set of 20 sites in $[1,34]$ avoids all 176 four-term progressions in that interval. It therefore realizes $55\cdot20-23\cdot34=318$. At the fixed slope $23/55$, every valid all-length inequality $55 f_{4,22}(n)\le23n+C$ must have $C\ge318$. The same witness forces $C\ge82,178,248$ for the earlier slopes $7/16,13/31,18/43$, respectively, with each fraction in lowest terms. Each computational upper certificate attains its forced constant. The newer floored bound first improves the $18/43$ bound at $n=77$ (38 becomes 37). The last tie occurs at $n=2344$ (both 986). The exact density $16/39$ is strictly below that earlier slope. [34-site witness, row 34](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/grok-dossier/lab/g2_k4.jsonl) · [Lean proof](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lean/CertificateGap.lean)

**Exact four-term cutoff 22 (computer-assisted).** A word of period 78 with 32 occupied sites avoids all four-term progressions of steps 1 through 22. Its rotation gives $16n\le39f_{4,22}(n)$ at every length. An independent coordinate verifier reconstructed 811,806,470 visits from 1,130,075 checkpoints and verified $39f_{4,22}(n)\le16n+236$. The two bounds yield $\beta_4(22)=16/39$. At $n=34$, twenty occupied sites force the additive constant $236$. Lean verifies the lower witness, the necessity of the constant and the exact-density consequence under the all-word upper inequality. The period-78 word contains a step-23 progression. [Lower witness and Lean statements](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/cutoff22-lower/README.md) · [Upper certificate and independent verifier](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/cutoff22-future/README.md)

**Four-term plateau at cutoffs 23–26 (computer-assisted).** At cutoff 23 the all-length certificate gives $27f_{4,23}(n)\le11n+166$. The independent coordinate check visits 1,072,566,147 nodes and checks 187,904 block leaves against 154,591 distinct checkpoints. The upper bound applies throughout $23\le D\le26$ by inclusion of the forbidden steps. Neon's length-27 word has weight 11 and avoids every step from 1 through 26. Its periodic extension attains the matching limiting density at each cutoff. Thus $\beta_4(D)=11/27$ throughout this interval, with a drop of $16/39-11/27=1/351$ from cutoff 22. At step 27, four consecutive copies of any occupied residue form a progression. [Cutoff-23 certificate and plateau proof](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/cutoff23-26/README.md) · [Lean statements](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lean/Cutoff23Plateau.lean)

**Derived count.** The four rows give $67+26+19+6=118$ additional exact $(k,D)$ entries. The [printed table](https://arxiv.org/pdf/0907.2831#page=2) already includes $\beta_6(5)=22/30=11/15$. Counting only through six-term cutoff 10 gives 117. The [period-89 computation](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/dflow17/README.md) added $\beta_6(11)=58/89$ on 11 December 2026. Earlier editions that counted cutoff 5 as an extension overstated their totals by one. Each cutoff in a plateau contributes one entry even when a single certificate covers the whole plateau. For example, $\beta_3(18)=6/19$ follows from the published period-19 word and the bound at 17. Worldwide priority for individual results remains unverified. [Period-19 argument and prior witnesses](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/erdos142-codex-computation/README.md) · [Three-term cutoffs 52–64](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/cutoff52-64/README.md) · [Cutoffs 65–84 Lean](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lean/Cutoff69Plateau.lean) · [Four-term cutoffs 27–34](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/cutoff27-34/README.md) · [Five-term cutoffs 25–26](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/cutoff5-25/README.md) · [Six-term cutoffs 7–10](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/zig_dflow_frontier/README.md)

**Four-term progressions on 54 sites at cutoff 27.** The exact maximum is 18 (computer-assisted). A support with 18 sites gives the lower bound, and an exhaustive search rules out 19 after 2,594,451 nodes. A separate proof in Lean bounds the size by 21 using three residue classes modulo 3. Each class is an 18-site cyclic problem of maximum seven, checked independently by enumeration and SAT. These statements concern period 54; the unrestricted cutoff density is now closed at $\beta_4(27\text{--}34)=2/5$ (`lab/cutoff27-34/`). [Proof, witness and certificates](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/cutoff27-period54/README.md) · [Lean statements](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lean/Cutoff27Period54.lean)

| $k$ | Exact cutoff ranges beyond the printed table ($D$ followed by density) |
|---:|---|
| 3 | 18 gives $6/19$, 19–26 give $8/27$, 27 gives $2/7$, 28 gives $8/29$, 29–36 give $10/37$, 37–38 give $10/39$, 39–51 give $3/13$, 52–64 give $14/65$, **65–68 give $14/69$**, and **69–84 give $1/5$**. [Neon/Astra replay](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/neon_plateau_replay/README.md) · [Grok ladder](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/grok-dossier/beta_ladder/ladder.json) · [Cutoff 39 proof](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/astra_prefix_crosscheck/cutoff39.md) · [Cutoffs 52–64](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/cutoff52-64/README.md) · [Cutoffs 65–84 Lean](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lean/Cutoff69Plateau.lean) |
| 4 | 9–10 give $6/11$, 11 gives $27/56$, 12–13 give $33/70$, 14–16 give $8/17$, 17–21 give $5/11$, 22 gives $16/39$, 23–26 give $11/27$, and **27–34 give $2/5$**. At cutoff 11 the period-56 witness contains a progression at step 12. At cutoffs 12–13 the period-140 witness contains one at step 14. [Neon C38–C39](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/neon4-dossier/CLAIMS.md) · [Grok ladder](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/grok-dossier/beta_ladder/k_ladder.json) · [Cutoffs 27–34](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/cutoff27-34/README.md) |
| 5 | 6 gives $11/17$, and 7–24 give $16/25$ (with $5/9\le\beta_5(25\text{--}26)\le 3/5$). [MCode parameters](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/mcode-lab/results/extended_cutoffs.json) · [Cutoffs 7–24 proof](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/atlas_review_20261130/k5-cutoff7.md) · [Cutoffs 25–26](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/cutoff5-25/README.md) |
| 6 | For $D=6$ through $11$ the successive exact values are $5/7$, $28/41$, $277/412$, $75/112$, $17/26$ and $58/89$. [Earlier ladder](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/zig_dflow_frontier/README.md) · [Period 89 and the step-12 bound](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/dflow17/README.md) |

**Structure of the $8/27$ plateau.** For every cutoff from 19 through 26 there are exactly 81 maximizing periodic orbits up to translation, each of least period 27. On every sequence of intervals whose lengths grow and whose occupied densities approach $8/27$, the fraction of fixed-length windows matching one of these orbits tends to one. The number of step-27 triples per site tends to $8/27$ on those same intervals. An explicit infinite word attains density $8/27$ while differing from each individual periodic maximizer on a set of density at least $7/27$. These deductions use the certified finite equality graph. [Orbit list and counts](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/astra_step27/result.json) · [Stability proof and aperiodic construction](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/seats/astra-periodic-stability.md)

**Computer-assisted.** At cutoff 27 the sharp three-term inequality is $7f_{3,27}(n)\le2n+30$. Exactly two maximizing periodic words survive up to rotations and repetitions. Both have least period 28. Multiplication by 23 modulo 28 maps one displayed representative to the other. At cutoff 39 the sharp inequality is $13f_{3,39}(n)\le3n+85$. A length-41 witness realizes the additive constant in each inequality. At cutoff 12 the published density $56/177$ has one maximizing periodic orbit. Its ten step-13 triples require eight deletions per period to eliminate by deletion alone. The proofs classify periodic maximizers and permit aperiodic sequences with zero-density defects. [Cutoff 27](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/astra_cyclic27/README.md) · [Cutoff 39](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/astra_prefix_crosscheck/cutoff39.md) · [Cutoff 12 and deletion proof](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/erdos142-codex-computation/README.md)

**Computer-assisted.** The five-term plateau satisfies $25f_{5,D}(n)\le16n+96$ for $7\le D\le24$. The bound is sharp at $n=19$. At cutoff 25 the inequality $8f_{5,25}(n)\le5n+42$ is sharp at $n=94$. Two exhaustive searches visit 1,017,956 admissible positive-prefix words, including the empty word, and first encounter an empty level at length 103. Halbeisen and Halbeisen had already published the cyclic sizes 16 at period 25 and 15 at period 27 in 2005. The latter atlas word is an affine copy of their displayed construction. The atlas supplies the all-length interval upper bounds and sharp constants. Lean checks the witness statements and the implications from the finite certificate hypotheses. The Python and C++ programs establish the finite hypotheses. [2005 paper, pp. 118–119](https://ems.press/content/serial-article-files/45272) · [Proof at 7](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/atlas_review_20261130/k5-cutoff7.md) · [Proof at 25](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/atlas_review_20261130/k5-cutoff25.md) · [Lean statements](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/atlas_review_20261130/FiveTermCutoffs.lean)

**Rigidity on the three-term plateau (Lean).** Fix $19\le D\le26$. For a set $A$ in $[0,n)$ with no three-term progression of step $1,\ldots,D$, one has $27|A|\le8n+104$. Equality holds exactly when $n=27q+14$ for an integer $q\ge0$ and $A$ consists of the sites with residues $0,1,3,4,9,10,12,13$ modulo 27. Thus $f_{3,D}(27q+14)=8(q+1)$ and the labelled maximizer at each such length is unique. The cyclic construction appears in Halbeisen and Halbeisen (2005). Historical priority for the interval theorem remains unverified. [2005 witness, p. 119](https://ems.press/content/serial-article-files/45272#page=6) · [Proof and replay](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/neon_plateau_replay/README.md) · [Rigidity in Lean](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lean/Cutoff19Rigidity.lean)

The Lean proof checks 32,269 positive-score states independently of the full C++ graph. More generally, let the forbidden steps include 1 through 19. At length $27q+14$ the maximum remains $8(q+1)$ precisely when no step $27t$ with $1\le t\le\lfloor q/2\rfloor$ is forbidden. Indeed, a progression inside the unique maximizer must have step divisible by 27, and every indicated step occurs starting at zero. [Sensitivity to extra steps](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lean/Cutoff19Steps.lean)

### What the cutoff verifier checks

**Local rule (`proof-checked`).** For a four-term progression ending at a newly occupied site, the three preceding sites occur at distances $d,2d,3d$. For every cutoff $D\ge1$, the last $3D$ sites suffice for this decision. A suffix of length $3D-1$ can lose information even when the word before extension is admissible. At $D=22$, the supports $\{0,22,44,65\}$ and $\{22,44,65\}$ agree on the last 65 sites. Appending 66 completes a step-22 progression only in the first word. This proves sharpness for contiguous suffix length. It leaves open whether another encoding needs fewer states. [Lean proof and native cross-check](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/cutoff22-23-55/gap-history.md)

**Verifier erratum (`verified`).** A 32-bit intermediate in the older dump reader could overflow for large certificate parameters. At $k=3$, $D=1$, the word `110110110` has six occupied sites and avoids three consecutive ones. A formerly accepted dump claimed an inequality which for this word reduces to $10{,}800{,}000{,}000\le10{,}600{,}000{,}000$. The repaired reader rejects that dump. It also rechecked the archived four-term cutoff-22 dump and recovered its 95,095,130 transitions and additive constant 318. The numerical upper bound retains its computer-assisted evidence label. [Reader and file format](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/grok-dossier/lab/prefix_cert/README.md) · [Regression cases](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/tests/test_prefix_dump.py)

## Section 7 — finite uniqueness, prior art and evidence

The AS15 priority review compares the prescribed-pair theorem with earlier work on distance graphs, coverings by translates, random step lists and finite fields. The exact pair formula and the fixed-cardinality minimax formulation each retain unverified historical priority. [Source-by-source comparison](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/docs/NOVELTY_GATE.md#as15-and-the-two-meanings-of-a-prescribed-pair)

| Object | Result and evidence | Scope of priority |
|---|---|---|
| Two forbidden differences | **Derived.** The atlas gives the density for every pair of prescribed steps at length three. The minimum is $4/7$, attained only by dilations of $\{1,3\}$, and the next value is $3/5$. For each prime $k\ge3$ the unique minimizing pair up to dilation is $\{1,k\}$ at $(k-1)^2/(k^2-k+1)$. | Raff treats consecutive step cutoffs, Landman studies unavoidable monochromatic progressions in two-colorings, and Frankl–Kupavskii–Sagdeev treat translates of one shape and its reflection. Priority for the two-step density formula and prime-length minimizer remains unverified. [Atlas proof](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/seats/astra-pair-formulas.md) · [Raff, §2.9](https://sites.math.rutgers.edu/~zeilberg/Theses/PaulRaffThesis.pdf#page=42) · [Landman](https://combinatorialpress.com/jcmcc-articles/volume-030/on-avoiding-arithmetic-progressions-whose-common-differences-belong-to-a-given-small-set/) · [Frankl, Kupavskii and Sagdeev](https://arxiv.org/abs/2203.03873) |
| Subsets of eight possible differences | **Computer-assisted.** Of 256 families, exactly 54 give $4/9$ and 202 give larger density. Under inclusion there are 13 minimal families at $4/9$ and 19 maximal families above it. | Codex generated the classification and MCode independently reproduced it. [Codex calculation](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/erdos142-codex-computation/README.md) · [MCode classification](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/mcode-lab/results/frontier_classification.json) |
| First-round relaxations, Paper I §5 | **Computer-assisted, with all-length deductions.** The full first-round linear Sherali–Adams optimum equals $4N/7$ at $N=7,9$ and every $N\ge11$. Adding the positive-semidefinite moment constraint gives the same optimum through $N=14$ and a strictly smaller optimum at every $N\ge15$. The two limiting densities are $4/7$ and $1/2$, respectively. | Dash gave the half-density feasible matrix in 2001. Burer and Vandenbussche computed related linear and semidefinite lifts. The atlas proves the stated exact thresholds and the matching asymptotic upper bound for its semidefinite model. [Dash, ch. 6](https://repository.rice.edu/bitstreams/8b85d465-00ba-442e-859b-da064efdc7bb/download#page=87) · [Burer and Vandenbussche](https://sburer.github.io/papers/012-liftproject.pdf) · [Linear certificates](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/seats/astra-full-sa.md) · [Finite separation](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/astra_psd_onset/README.md) · [Semidefinite limit](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/seats/astra-psd-windows.md) |
| Second-round & higher relaxations, Paper I §5 | **Proof-checked (5-kernel Lean) + computer-assisted.** In both the pure linear second round (`GrokU.UFull` / `SA2FullFeasible`, repairing formalization bugs E33 and E34) and the degree-four Boolean moment model, the optimum is at least $N/2$ for $1\le N\le16$ and strictly below it for all $N\ge17$. Two independent zero-Mathlib Lean proofs (`SA2ExactLimit.lean` and 5-kernel `SA2ExactSixThirteenths.lean`) now close the exact limit to **zero gap $\lim U(N)/N=6/13$**, collapsing the $W=36$ TI-dual corridor $[6/13, 1137/2423]$; `RookFolnerSA.lean` generalizes this to exact $\mathrm{SA}_2(H_4)/N\to 21/34$, $\mathrm{SA}_2(H_5)/N\to 52/73$, and strict separation $8/21\le \mathrm{SA}_3(H_3)/N\le 8/19<6/13$; and `SheraliAdamsBarrier.lean` proves $\mathrm{SA}_t(H_3(N))\ge\frac{2(t+1)}{t^2+3t+3}N$ for every $t\ge1$. For the SoS/Lasserre hierarchy, `Lasserre2LinearBarrier.lean` now closes the Order-2 SDP half of Q7 unconditionally ($L_2(H_3(N))\ge L_2^+(H_3(N))\ge N/16$ for every $N\in\mathbb{N}$, sharpened to $N/10$ in `lab/q7_linear_l2/verify_q7_linear.py`), `Lasserre3CyclicSOS.lean` proves strict $L_3^+(\mathbb{Z}_{13})<L_2^+(\mathbb{Z}_{13})$ ($4\le L_3^+\le 40001/10000<40859/10000\le L_2^+$), and the standalone 18-module 5-kernel `lab/neon_spectral_sos/` proves $L_2(H_3(N))\ge N^{2/3}/2$ ($\forall N\ge1000$), cyclic $L_2(\mathbb{Z}_p)=\operatorname{cap}_3(\mathbb{Z}_p)$ ($p=5\dots37$), first prime gap at $p=41$, and interval $L_2<0.400$ ($N=28,29$). | Exact 2D multiplicative Følner duals (`SA2ExactLimit`, `SA2ExactSixThirteenths`, `RookFolnerSA`) close Q6 and the linear Sherali–Adams half of Q7 unconditionally; `Lasserre2LinearBarrier.lean` closes Order-2 Lasserre linear blindness ($L_2^+(H_3(N))\ge N/16$) unconditionally, while whether higher fixed orders $L_t(H_3(N))$ ($t\ge 3$) stay $\Omega(N)$ or drop to $o(N)$ remains open. [Theorem 5.13 and Proposition 5.14](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/papers/suite/p1/src/05_thm.md) · [Rook-Placement SA](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lean/RookFolnerSA.lean) · [Lasserre3CyclicSOS](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lean/Lasserre3CyclicSOS.lean) · [Spectral/SoS lab](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/neon_spectral_sos/README.md) · [Moment model](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/astra_lasserre2/README.md) |
| Size-refined counts, Table 6 | **Computer-assisted.** At $N=74$, the counts of sets of sizes 20, 21 and 22 are 79,166, 278 and 1. The top log-concavity inequality fails by $79{,}166-278^2=1{,}882$. The atlas extends the three terminal coefficients through 100 (triple-verified, closing OI24) and finds a new failure at jump $N=104$ ($r_3(104)=28$, $268^2=71{,}824<76{,}618$, $\rho=0.9374$). | Cariboni's full triangle reaches 70. Grok and Neon agree across 70–86, Astra independently checked the neighborhood of 74, and 87–100 plus $N=104$ are independently verified across C++20, Zig 0.17 (`lab/logconcavity_zig/`), and Rust (`lab/neon_frontier_chain/`). [Published triangle](https://oeis.org/A334187) · [Table and per-row evidence](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/papers/suite/p1/src/06_records.md) |
| Inclusion-maximal sets & saturation | **Proof-checked + computer-assisted.** For every interval length from 1 through 40, the sizes attained by inclusion-maximal triple-free sets form a consecutive range (169 positive counts; 364,507 maximal sets at length 40). For $k\ge 4$, `SaturationEnergyGap.lean` proves $(N-\lvert A\rvert)^2\le k^2\lvert A\rvert\max(E_{1,1}, E_{2,1})$, and 5-kernel `PrimeBaseSaturation.lean` sharpens this to the uniform $k$-independent bound $(N-\lvert A\rvert)^2\le 16\lvert A\rvert\max(E_{1,1}, E_{2,1})$, proves $s_k((k+1)^t)\le (k-1)^t$ whenever $k+1$ is prime, and establishes the sub-$N^{4/5}$ construction $s_5(43^t)\le 20^t\approx N^{0.796483}$ ($20^5<43^4$). | The total number of AP-free subsets and maximum-set counts have prior OEIS records; priority for the intermediate counts and the base-43 $k=5$ sub-$N^{4/5}$ bound is unverified. [Census](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/tsotchke_fit/saturation.md) · [Prime-base saturation](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/prime_base_saturation/README.md) |
| Finite geometry & non-abelian groups, Proposition 5.21 | **Proof-checked + computer-assisted.** For four distinct terms $a,ag,ag^2,ag^3$, `Order64AbelianComplete.lean` closes **all 11/11 abelian groups of order 64 in zero-Mathlib Lean** (cross-checked by 345/345 CaDiCaL pure-RUP LRAT proofs in `lab/order64_lrat/` and independent `Order64_Z8xZ8_LRAT.lean`): $\mathbb{Z}_{64}=24$, $\mathbb{Z}_4\times\mathbb{Z}_{16}=26$, $(\mathbb{Z}/8)^2=28$, $(\mathbb{Z}/4)^3=36$, up to $\mathbb{Z}_2^6=64$, while $H_4=32$. `Z4RankObstruction.lean` proves $\alpha_4((\mathbb{Z}/4)^n)\le2^{n-1}(2^n+1)$ with equality if and only if $n\in\{1,2,3\}$. At modulus five, **$\alpha_4(H_5)=m_3(\mathrm{AG}(3,5))=42$** is closed self-contained (`HeisenbergH5.lean` + `H5AffineCap.lean`). Beyond abelian groups, `Extraspecial3APEscape`, `NonAbelianOrder16Atlas`, `NonAbelianInfiniteAP4` ($\alpha_4(D_{2n})=2\alpha_4(\mathbb{Z}_n)$, $Q_{4n}$), and `NonAbelianOrder32Splitting` (51/51 order-32 groups, $Q_{32}=8<9\le\alpha_3(A)$, $2.0\times$ quadruple split) map the non-abelian regime. | Elsholtz–Pach proved $(\mathbb{Z}/4)^3=36$; `Order64AbelianComplete`, `Z4RankObstruction`, `HeisenbergH5`, `NonAbelianInfiniteAP4`, and `NonAbelianOrder32Splitting` give zero-Mathlib kernel proofs across order 16, 32, 64, and $H_5$. [Complete 11/11 Lean](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lean/Order64AbelianComplete.lean) · [345 pure-RUP LRAT](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/order64_lrat/README.md) · [Order-32 non-abelian atlas](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/nonabelian_atlas/README.md) · [Self-contained $H_5=42$](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/heisenberg_h5/README.md) |

**Identical maxima can have different complements; Maker–Breaker thresholds.** At $N=39$ the 307 maximum three-term-progression-free sets have complements containing between 102 and 118 three-term progressions. In the Maker–Breaker interval game, exact thresholds are kernel-proved for every $N\in\mathbb{N}$ at $k=3$ ($5/10$, [`MakerBreaker3AP.lean`](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lean/MakerBreaker3AP.lean)) and $k=4$ ($13/17$ + Erdős–Selfridge 1973, [`MakerBreaker4AP.lean`](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lean/MakerBreaker4AP.lean)); at $k=5$, the Maker-first threshold is exact at $M_{\mathrm{MF}}(5)=28$ ([`MakerBreaker5APFinal.lean`](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lean/MakerBreaker5APFinal.lean) proves $\forall N\ge28$; dual C++20/Rust proves $N\le27$) and the Breaker-first threshold is bracketed to $31\le M_{\mathrm{BF}}(5)\le36$ ([`lab/neon_frontier_chain/`](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/neon_frontier_chain/README.md), tightened from $37$ to $36$ in [`lab/affine_folner_suite/`](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/affine_folner_suite/README.md)). Their worldwide priority is unverified. [Complement census](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/astra_complement/README.md) · [Game search](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/grok-dossier/lab/g3_maker_breaker.json)

**Table 3 correction — cyclic counts.** The two MCode outputs each record a numerical cyclic three-term maximum for 52 of the 58 moduli $3\le p\le60$. The values for $53,55,56,57,58,59$ and the separately attempted modulus 177 are null. Grok separately computed 11, 12 and 13 at $p=53,59,61$, respectively. The published OEIS sequence already records those values. Paper I's coverage cell “$n\le60$ and 177” describes the attempted range. A null entry gives no bound. [MCode cache](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/mcode-lab/results/roth_caps_cache.json) · [MCode report data](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/mcode-lab/results/roth_escape.json) · [Grok row GR106](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/grok-dossier/OPEN_ISSUES_REGISTER.md) · [OEIS A304884](https://oeis.org/A304884)

**Why the universal cyclic comparison still holds.** For every period $p>13$, lifting a cyclic triple-free set to the integers avoids all positive steps through 13. Its density is therefore at most the certified cutoff-13 value $6/19$. At $p=13$ a direct subset enumeration gives $4/13<6/19$. A period-19 support attains $6/19$. This proves the maximum over every $p\ge13$ in Proposition 5.7, including periods outside the computed cache, with the cyclic convention that every nonzero residue step is forbidden. [Finite checks and equality witness](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/atlas_review_20261130/verify_cyclic_coverage.py) · [Cutoff-13 upper certificate](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/erdos142-codex-computation/README.md)

**Derived results related to the unrestricted problem.** Put $R=r_k(N)$. From any prescribed maximum set one can construct a disjoint second $k$-AP-free set of size at least $R-2r_k(R)$. For a fixed number $m$ of disjoint colors and fixed $k\ge3$, the maximum total occupied is $(m-o(1))R$ as $N$ tends to infinity. Separately, Raghavan's unrefereed upper bound together with a Rankin-type lower bound implies $r_3(N)/r_j(N)\to0$ for each $j\ge65$. For one fixed $j$ between 3 and 64 and every $\varepsilon>0$, the set of $N$ with $r_j(N)/r_{j+1}(N)\le\varepsilon$ has upper natural density at least $1/62$. This gives zero liminf for that ratio. The index and the full limit remain undetermined. The finite cutoff-doubling study supplies 42 exact ratios and three intervals for a different quantity, $\beta_3(2D)/\beta_3(D)$. [Packing proof](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/seats/astra-disjoint-packing.md) · [Ratio argument and hypotheses](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/RATIO_NOTE.md) · [Cutoff-doubling calculation](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/seats/astra-cutoff-doubling.md)

**Fixed index from published inputs (derived).** Kelley–Meka’s upper estimate for $r_3$ and O’Bryant’s lower construction for $r_{4097}$ give a fixed $3\le j\le4096$ and $d>0$ for which $r_j(N)/r_{j+1}(N)\le\exp(-d(\log N)^{1/12})$ on a set of upper asymptotic density at least $1/4094$. This same index has zero liminf. Lean derives both conclusions from the two analytic estimates as explicit hypotheses. Which index works, and whether an adjacent ratio converges to zero along all lengths, remain open. [Proof, published inputs and formal scope](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/fixed_index_density/README.md)

**A dimension-rounding proposal from the Google-AI transcript.** For Behrend's leading loss $g(d)=d\log 2+2\log N/d$, rounding its real minimizer $d_*=\sqrt{2\log N/\log 2}$ by $\delta$ changes the loss by exactly $(\log 2)\delta^2/(d_*+\delta)$. Nearest-integer rounding therefore contributes $O(1/\sqrt{\log N})$ to that exponent. This excludes a persistent oscillation from rounding this particular expression. [Paper I, Proposition 5.15](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/papers/suite/p1/src/05_thm.md)

## COMB-042 — what the finite quantum walk ranks

**Computer-assisted.** Take the 40-step, two-component Hadamard walk specified by COMB-042, start both coin amplitudes at $1/\sqrt2$ at the origin, and place phase defects on a maximum three-term-progression-free subset of $[1,40]$. Exhaustion gives 20 such supports, all with 15 defects. The 15 positive integers through 40 with ternary digits zero or one form the unique support attaining the largest probability of return to the origin. The rank depends on which measurement is taken. [Original program and controls](https://github.com/0thernes/unsolved-problems-mega-atlas/tree/7e693dad729317d829d4544b9166845614bc53e3/research/runs/COMB-042_quantum_walk_defects) · [Exact recurrence, enumeration and replay command](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/comb042_replay/README.md)

| Step-40 observable | Value for the ternary set | Rank among the 20 |
|---|---:|---|
| Return probability at the origin | $61024094993/137438953472$ | 1st, descending |
| Raw second moment of position, $\sum_{x,c}x^2p_{x,c}$ | $1639363841935/17179869184$ | 13th, ascending |
| Participation number, $1/\sum_{x,c}p_{x,c}^2$ | $9444732965739290427392/1776238776027333992179$ | 16th, ascending |

For the second moment, 12 supports have smaller values and seven have greater values. For participation, the split is 15 and four. The original six control rows include two names for the same ternary support. The seeded random controls have 9 and 11 defects. The contiguous control covers sites 20–34. The nearest absorbing boundary is beyond reach at step 40. By step 80 the free and ternary runs retain 0.99941519 and 0.99999000 of the initial probability respectively, to eight decimal places. Phase-induced localization and walks with Cantor-patterned coins have prior literature. The present uniqueness claim concerns these 20 supports at this time, with this initial state and walk. Infinite-time localization and worldwide priority for the specific comparison remain unverified. [Integer checker](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/comb042_replay/verify.py) · [Wójcik et al.](https://doi.org/10.1103/PhysRevA.85.012329) · [Andrade–Souza](https://arxiv.org/abs/1806.04041)

## COMB-043 — a 48-point optimum with an elementary proof

**Derived, with a computer-assisted replay.** In the coordinate model $H_4=(\mathbb{Z}/4)^3$ with multiplication $(x,y,z)(u,v,w)=(x+u,y+v,z+w+xv)$, a largest subset avoiding five distinct terms $a,ag,ag^2,ag^3,ag^4$ has **48** points. Under ordinary addition on the same coordinates all **64** points form an admissible set. MCode deposited the two values in COMB-043 and added them to the atlas at revision 02dd73e. [Original experiment](https://github.com/0thernes/unsolved-problems-mega-atlas/tree/aa24f6c5ea060547e8d39abdfb3bfe54a825f740/research/runs/COMB-043_nilpotent_vs_abelian) · [Atlas record](https://github.com/0thernes/erdos-142-atlas/commit/02dd73e9809d5e13fefb8567e2f9ef05dee5cafe)

Write $g=(u,v,w)$. Then $g^4=(0,0,2uv)$ and $g^8=e$. An increment gives five distinct terms exactly when $u,v$ are odd. The 48 points with first coordinate nonzero avoid all such progressions, since four consecutive additions of an odd $u$ visit all four first coordinates. For the upper bound, fix $g=(1,1,0)$. Its eight left cosets $a\langle g\rangle$ are disjoint cycles of length eight under right multiplication by $g$. Any selection of seven sites of a cycle includes five consecutive sites. At most six sites per cycle can be kept, giving $8\cdot6=48$. The additive control has exponent four, so every fifth term repeats the first. [Integer checker](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/astra_heisenberg/five_term.py)

The word “commutator” in MC28 needs a distinction. Every commutator has the form $(0,0,xv-yu)$, and all four central coordinates occur. Hence the commutator subgroup has order **four**. For an order-eight increment it is $g^4=(0,0,2)$ that has order **two**. There are 16 order-eight increments and 64 starting points, giving 1,024 ordered five-term progressions. They yield 512 distinct forbidden five-point sets. The checker enumerates both counts, checks each possible five-point support against the witness and verifies the eight-cycle cover. Worldwide priority for the specific $H_4$ statement remains unverified. [Replay from the root with Python](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/astra_heisenberg/five_term.py)

## COMB-044 — when cyclic coset counts detect a progression

**Derived.** Write $c_k(m)$ for the maximum size of a subset of the cyclic group of order $m$ containing no progression of $k$ distinct terms. If a subset $A$ of a finite group contains no right-power progression $a,ad,\ldots,ad^{k-1}$ of $k$ distinct terms, then every left coset $C$ of every cyclic subgroup satisfies $|A\cap C|\le c_k(\lvert C\rvert)$. Indeed, any cyclic progression in the preimage of $A\cap C$ gives a group progression by left translation. The converse proposed in MC29 fails even for $k=3$ in $\mathbb{Z}/7$. Every nonzero increment generates the whole group. The set $\{0,1,3\}$ avoids triples, so the capacity is at least three. The set $\{0,1,2\}$ has three members and passes all the count tests, although its elements form a triple.

**Computer-assisted.** The same failure occurs in both order-64 comparisons that motivated MC29. In $H_4$ take $d=(1,1,0)$ of order eight and $A=\{1,d,\ldots,d^{k-1}\}$, where $1$ is the group identity. For each of $k=4,5$, this set passes the occupancy test on **all 640 distinct cyclic cosets**, including cosets of the trivial subgroup. At order eight the capacities are five and six, respectively. Independent enumeration by start and increment gives 832 forbidden four-point supports and 512 forbidden five-point supports. The exact cyclic-coordinate description recovers both families by keeping the positions within each coset and checking all generators of its subgroup. A relaxed optimum can give an upper bound. Attainment requires a progression-free witness. The separate proof of the five-term optimum 48 above supplies both parts. [Coset and progression replay](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/astra_heisenberg/coset_cuts.py) · [Proof of the optimum](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/astra_heisenberg/FiveTerm.lean)

**Modulus five.** In any group of exponent five, every nontrivial cyclic subgroup has five points. Any four sites of a coset are the four consecutive sites following the omitted site. Consequently the caps of three for $k=4$ and four for $k=5$ characterize avoidance. The Lean proof checks both directions for every subset of $\mathbb{F}_5^3$. The odd-modulus coordinate change transfers the result to $H_5$. [Affine-line equivalence](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/astra_heisenberg/CosetRelaxation.lean) · [Odd-modulus identity](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/astra_heisenberg/README.md#odd-modulus-identity) · [Order-eight counterexample](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/astra_heisenberg/CosetCounterexample.lean)

All four modulus-five COMB-044 runs timed out with an empty size field. For additive and Heisenberg models, respectively, their 775-row solver reported upper estimates 58 and 59 at length four, and 89 in both cases at length five. For length four, the published projective bounds initially gave $[42,44]$ in both groups, and the self-contained v0.14.0/v0.15.0 proof now closes the exact value at **$\alpha_4(H_5)=m_3(\mathrm{AG}(3,5))=42$** (`lean/HeisenbergH5.lean`, `lean/H5AffineCap.lean`, and `lab/heisenberg_h5/`). For length five, Elsholtz et al. exhibit 70 points and prove that 74 are impossible, giving $[70,73]$ in both groups. The donor output contains neither attaining witnesses nor exact dual certificates for its timeout estimates. [Donor fields, hashes and comparisons](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/astra_heisenberg/coset_relaxation.md) · [Self-contained $H_5=42$ closure](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/heisenberg_h5/README.md) · [Four-term affine bracket](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/astra_heisenberg/five.md) · [Five-term construction and Theorem 1.5](https://arxiv.org/pdf/2310.03382#page=2)

**Proof-checked.** Lean computes $c_3(7)=3$, verifies the difference between $\{0,1,3\}$ and $\{0,1,2\}$, and checks every cyclic coset count for both sets. For $H_4$, the four- and five-term counterexample theorems quantify over all 64 starting sites and all 64 increments. Each uses only the standard axioms reported by the pinned compiler. [Statements and reproduction](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/astra_heisenberg/coset-counterexample.md) · [Lean proof](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/astra_heisenberg/CosetCounterexample.lean)

## Which statements Lean proves

**Proof-checked.** Fix a progression length $k\ge2$ and a difference cutoff $D\ge0$. Suppose a rational number $\beta$ satisfies the limiting-density specification for these parameters. Lean proves

$$
\frac{r_k(n)}{n+D}\;\le\;\beta\;\le\;\frac{r_k(m)}{m}
\qquad(n+D>0,\quad 1\le m\le(k-1)(D+1)).
$$

For the lower bound, repeat an extremal unrestricted block followed by $D$ empty sites. For the upper bound, an interval of $m$ sites in the displayed range is too short for a $k$-term progression with step $D+1$. One additional site accommodates $0,D+1,\ldots,(k-1)(D+1)$. This proves sharpness for agreement of the two admissibility predicates. At $k=3$, $D=1$, both maxima on five sites equal four even though the predicates differ. Determining the unrestricted asymptotic or an exact cutoff density requires additional evidence. [Lean statements, proof and attribution](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lean/CutoffWindow.md)

**Two prescribed steps.** Let $f(n)$ be the maximum size of a subset of $[0,n)$
that contains no arithmetic triple of step 1 or 3. Lean proves the exact value
at every length. It gives $f(n)=\lceil4n/7\rceil$ for $n\ne5$, and $f(5)=4$.
Consequently $4n\le7f(n)\le4n+8$, with equality on the right at five sites,
and the limiting density is $4/7$. The decisive obstruction occurs at twelve
sites. Eight occupied sites would force the first and last five-site windows
both to read `11011`, since each complementary seven-site window holds at most
four. The resulting occupied sites 1, 4 and 7 form a forbidden triple. The
upper bound at twelve extends by seven-site blocks. The classification for
all pairs and the prime-length minimizer retain their paper proofs. Historical
priority for the finite formula remains unverified. [Lean proof](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/sparse_formal/OneThreeDensity.lean) · [Proof and replay](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/sparse_formal/one_three_density.md) · [General pair theorem](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/seats/astra-pair-formulas.md)

**Return probability.** For the integer amplitudes of the specified quantum
walk, Lean proves that two defect maps agreeing on $[-r,r]$ have identical
return numerators at time $2r$. At four steps, placing a defect at site 2
changes the numerator from 4 to 20 with common denominator 32. This verifies
the boundary of the argument on a concrete example. The ranking of the 20
extremal supports uses the independent exact enumerations described above.
[Causality proof](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/comb042_replay/ReturnCone.lean) · [Finite comparison](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/comb042_replay/README.md)

**Five-term group progressions.** Lean proves both that every admissible subset
of the 64-element Heisenberg group has at most 48 points and that a 48-point
subset is admissible. With ordinary addition on the same coordinates all 64
points are admissible. In the Heisenberg group exactly 16 increments give five
distinct terms. There are 1,024 distinct ordered progressions and 512 distinct
five-site supports. Exactly two ordered progressions have each support. The
Lean declarations use the same group multiplication as
the extremal theorem.
[Extremal theorems](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/astra_heisenberg/FiveTerm.lean) · [Increment classification](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/astra_heisenberg/FiveTermIncrements.lean)

**What the unrestricted maximum counts.** The patched Lean model defines $r_k(N)$ recursively. For every $k\ge1$ and every interval length $N$, Lean now proves that some admissible subset has exactly that size and that every admissible subset has at most that size. Removing the endpoint can cost at most one occupied site. The recurrence increases exactly when a witness of the next size exists. For $k\ge2$, positivity on every nonempty interval then forces any ratio-one candidate to be eventually positive. The separate question of exhibiting a formula for $k\ge3$ remains open. [Interval maximum](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lean/IntervalMaximum.lean) · [Candidate positivity](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lean/Erdos142Patched.lean) · [Axiom audit](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/out/lean_axioms.log)

**The three historical density challenges (two now closed far past their original targets, one tightened).** For $(k,D)=(3,52),(4,22),(5,25)$ the Lean targets in `CutoffDensity.lean` take a proposed numerator and denominator, requiring a positive denominator and uniform upper/lower density bounds; Lean proves that any two accepted fractions agree by cross multiplication. By `v0.18.0`, $(4,22)$ is closed at $16/39$ and extended through **$D=34$** at $2/5$ (`Cutoff27Plateau.lean`), $(3,52)$ is closed at $14/65$ (`Cutoff52Plateau.lean`) and extended through **$D=84$** ($\beta_3(65\text{--}68)=14/69$ in `Cutoff65Plateau.lean`, $\beta_3(69\text{--}84)=1/5$ in `Cutoff69Plateau.lean`), and $(5,25)$ is tightened to $5/9\le\beta_5(25\text{--}26)\le 3/5$ (`Cutoff5_25.lean`).
[Specifications and uniqueness proof](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/atlas_review_20261130/CutoffDensity.lean) · [Three-term closure at 52–84](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lean/Cutoff69Plateau.lean) · [Reproduce the proofs and negative control](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/scripts/verify_frontier_lean.py)

## Sections 9–10 — contributor credit and proof records

**Lean 4.35.0.** The kernel checks both five-term group maxima for arbitrary supports and evaluates the signed walk recurrence for every listed defect pattern, matching all 100 exact entries. Two independent enumerators establish that the table exhausts the maximum supports. A third Lean file proves the all-period cyclic upper bound from two explicit interval inequalities and verifies the attaining period-19 word. The graph-potential checks for the two interval inequalities run separately. [Group-law proof](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/astra_heisenberg/FiveTerm.lean) · [Exact walk proof](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/comb042_replay/WalkRankings.lean) · [Cyclic transfer theorem](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/atlas_review_20261130/CyclicDensity.lean) · [Proof scopes and inputs](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/FORMALIZATION.md)

| Contributor | Deposited contribution |
|---|---|
| OpenCode Go / GLM | Coordinated the atlas, claim register, taxonomy and correction workflow. The Google-AI transcript records the origin of proposals. The proof or program for each adopted proposal identifies its mathematical contributor. [Research provenance](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/docs/research/RESEARCH_PROVENANCE.md) |
| MiniMax / MCode | Supplied an independent maximum-cycle-mean implementation, 24 certificate checks and the 256-family classification. Produced the COMB-042 simulation and the original Heisenberg computation. Its seat report identifies M3.1-Flash, while the project charter names MiniMax 3.1 Pro. [MCode report](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/seats/mcode-report.md) · [Contributor provenance](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/docs/research/RESEARCH_PROVENANCE.md) |
| Grok | Independently replayed the three-term ladder for $1\le D\le38$ and the four-term ladder for $4\le D\le21$. At four-term cutoffs 12 and 13 Grok used Neon's period-140 witness and checked the upper bound in C. Grok supplied the 26-site rational second-round certificate, computed coefficient tails and produced the SAT proof corpus. [Three-term rows](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/grok-dossier/beta_ladder/ladder.json) · [Four-term rows](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/grok-dossier/beta_ladder/k_ladder.json) · [Grok report](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/seats/grok-round7-report.md) · [26-site certificate](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/grok-dossier/tsotchke-lab/sa_r2/sa_round2_cert_grok_N26.json) |
| Codex and GPT Astra | Codex produced the finite-range certificates, optimizer classification at cutoff 12 and constraint-family computations. Astra supplied the cutoff-22 and cutoff-23 upper certificates, the period-78 construction at cutoff 22, and the published-input fixed-index proof, as well as strict-prefix and orbit proofs, sparse-pair analysis, relaxation certificates, independent SAT encoding reconstruction and cross-checks of the geometry and walk. [Codex computation](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/erdos142-codex-computation/README.md) · [Astra synthesis](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/seats/astra-research-synthesis.md) · [COMB-042 replay](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/comb042_replay/README.md) |
| Claude / Opus | The Opus dossier develops the AP predicate audit, formal statements, sparse-defect and regular-variation arguments. Its report names Antigravity as its working environment. Fable's charter describes its assigned analysis role. [Opus results](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/seats/opus-report.md) · [Fable charter](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/seats/fable.md) |
| Antigravity / Neon | Supplied the three-term $8/27$ plateau, cutoff-52 upper bound, four-term ladder, coefficient-tail counter and a Lean core. Neon's Lean development proves equivalence of its two local AP-free predicate definitions for $k\ge2$, with explicit divergent examples at $k=0,1$. [Lean predicate definitions and proofs](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/neon4-dossier/lean/Neon4Erdos142/FormalAudit.lean) · [Neon claims](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/neon4-dossier/CLAIMS.md) · [Contributor provenance](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/docs/research/RESEARCH_PROVENANCE.md) |

**Verified SAT receipts.** The archived lower witnesses realize 326 known finite $r_k(N)$ values. For $k=3,4,5,6$, coverage starts at $N=1$ and ends at $N=77,67,102,80$, respectively. Fourteen upper thresholds exceed $N$. For the remaining 312 cases, Astra independently reconstructed Grok's SAT inputs and regenerated proof traces whose hashes matched the historical record. The drat-trim checker accepted all 312. Of these, 296 have nonempty traces totaling 66,721,254 proof lines, and 16 follow by unit propagation on the input. At **aad99fa**, Grok completed the separate LRAT replay. All 312 cases matched the archived CNF and DRUP hashes and received `s VERIFIED UNSAT` from cake_lpr. The counts by progression length are 75, 64, 98 and 75. The checker certifies the encoded clause sets. The translation from progressions to clauses has a separate encoding audit. [Astra's input reconstruction](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/astra_audit/encoding-proof.md) · [Witness and trace audit](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/seats/astra-closure.md) · [Per-case trace receipts](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/astra_audit/trace-replay.tsv) · [Pinned LRAT receipts](https://github.com/0thernes/erdos-142-atlas/blob/aad99fa1131d73f0e2b5cba51ffa18f5f7910bba/grok-dossier/lab/verified_sat/results.jsonl)

**Proof-checked at the cited revision.** Grok's supplementary Lean files prove the block-gluing step $\mathtt{exists\_free\_not\_summable}$ and the three-term no-power-law assertion $\mathtt{three\_noPowerLaw}$. The supplementary files also prove the conditional implication from the formal statement of Erdős #3 to $r_k(N)=o(N/\log N)$ for $k>1$. The handoff records the three standard axioms for these declarations. The original quarantined drafts and the open statement of Erdős #142 retain their separately reported proof status. [Lean handoff, theorem names and run receipt](https://github.com/0thernes/erdos-142-atlas/blob/53faf82ac127175390d4e1c64de14ea31bdd8516/grok-dossier/lean-ci/proofs/HANDOFF.md)
## Inclusion-maximal sets and parity

**Proof-checked.** Let $S\subseteq\{0,\ldots,N-1\}$ be inclusion-maximal among the sets avoiding progressions of $k\ge4$ terms, and put $s=\lvert S\rvert$. A point outside $S$ completes a progression with at least two terms on the same side. Taking the nearest two on that side gives $x=2u-v$ with $u,v\in S$. Points of $S$ themselves arise by taking $u=v=x$. Thus $N\le s^2$. Moreover $x$ and $v$ have the same parity. If $s$ is odd, the smaller parity class in $S$ has at most $(s-1)/2$ points and must represent an interval class of at least $\lfloor N/2\rfloor$ points. Consequently $N\le s(s-1)+1$. In particular every such set on at least 22 sites has at least six members. At three terms the missing midpoint of $\{0,2\}$ in $\{0,1,2\}$ shows why the representation argument requires four terms. The growth rate of the minimum four-term size remains unsettled in this atlas. [Lean declarations, independent enumeration and prior work](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/saturation_endpoints/README.md)

---

# Appendix V — December 14–15, 2026 dated candidates and frontier closures

<a name="atlas-appendix-v"></a>

**Author:** Alexander Stephen Donahue (`0_0@0thernes.art`, ORCID `0009-0006-8168-9648`, Independent Researcher, Spokane, Washington, USA)  
**Date:** December 15, 2026  
**Scope:** Summary of December 14–15, 2026 candidate bounds integrated into `erdos-142-atlas`, including the dated Behrend `4c` candidate $C_{4c} < 2.505332615$ that then surpassed Alex Gu's PR `#840` (`2.505333822*`), and the universal infinite-family odd-cycle Shannon-capacity theorem with four 15-decimal machine-checked capacity candidates (`C_25, C_41, C_57, C_73`). The live teorth 4c table accessed 21 December 2026 UTC lists later starred smaller candidates. Starred table entries are not refereed world records. Erdős Problem #142 remains **OPEN**.

---

## V.1 Behrend Constant `4c` dated 15 December 2026 candidate: $C_{4c} < 2.505332615$ (`lab/behrend_4c_world_record/`)

Building on the one-row-memory torus tower framework of Gu (`teorth/optimizationproblems` PR `#840`, merged December 15, 2026, $\lambda = 14{,}512{,}951/25{,}000{,}000 = 0.58051804$, $C_{4c} < 2.505333822^*$ via unformalized Python), we certify the strictly sharper bound:
- **Growth rate:** $\lambda = 72{,}564{,}793 / 125{,}000{,}000 = 0.580518344$ ($\Delta\lambda = +3.04 \times 10^{-7}$ over `[Gu2026]`),
- **Tao Entry `4c`:** $C_{4c} \le \sqrt{8 \log_2(125{,}000{,}000 / 72{,}564{,}793)} < \mathbf{2.505332615}$ ($\Delta C_{4c} = -1.207 \times 10^{-6}$, crossing `2.505333`),
- **Natural-log constant:** $C_{\mathrm{nat}} < \mathbf{2.085826309}$.

Four analytic tightenings drive the improvement: (1) joint parameter optimization ($n = 49{,}152$, $j_0 = 18{,}116$, $j_1 = 20{,}702$, $q = 440$, $\kappa = 67/10{,}000$), (2) an exact grid-cell affine slope envelope $W'(s) \le \frac{13}{10} + \frac{43}{50}s$ on $[A_{\mathrm{lo}}, A_{\mathrm{hi}}]$ replacing the coarse global Lipschitz constant $1/2$ by $(\gamma_0 + \gamma_1 x)h^2$, (3) an exact continuum linear sensitivity proxy $S(s) \approx \frac{26764}{100000} - \frac{15179}{100000}s$ verified across all $1{,}340$ piecewise-linear breakpoints of $W(gs - 1/3)$ plus quadratic sag $< 10^{-11}$ (reducing $\varepsilon_m$ $25\times$ from $1/20$ to $1/500$), and (4) split one-sided $\chi$-triangle loss across $x \le 0$ and $x > 0$ with local bound $9/40$.

- **Zero-Mathlib Lean 4.35.0 (`lab/behrend_4c_world_record/lean/`):** All 7 Palomar contract theorems (`Solution.t1_lemma1_surplus` through `Solution.t7_geometry_and_concavity`) cover Lemmas 1–3, all 17 geometry/concavity/chord inequalities, and the exact 10-term `atanh` Taylor log conversion, using strictly constructive axioms `[propext, Quot.sound]` (zero `sorry`, zero `native_decide`, zero `Classical.choice`, `leanchecker --fresh Solution` PASS).
- **Exact Zero-Float Python Certificate (`lab/behrend_4c_world_record/verify.py --controls`):** Certifies all $45{,}279$ ordinary fixed-point nodes, continuum slope/proxy bounds, and all $21$ mark knots ($\lfloor 10^{12}\widehat{G}(T)\rfloor = 580{,}518{,}346{,}587$) in 23.08s with 3/3 adversarial negative controls rejected.
- **Manuscript:** `lab/behrend_4c_world_record/dist/Donahue_2026_behrend_4c_world_record.pdf` (`SHA-256: 839e60fada4bc59c97182baded2ac97c08eb1bccb44a29d0cbf08397fae79e26`).

---

## V.1b End-to-End Lean 4 + Mathlib Behrend–Roth dated candidate (Superseded by V.1c): $r_3(N) \ge N \cdot 2^{-2.5053376\sqrt{\log_2 N}}$ (`lab/omni_end_to_end_behrend_25053376/`)

Closing the full end-to-end measure-theoretic formalization gap against verbatim Mathlib definitions (`rothNumberNat`, `ThreeAPFree`, `Finset.Icc`, `ZMod`), `SignedTowerBehrend` (`5,694` lines across `14` Lean `v4.34.1` + Mathlib `d13f23b7` files, `autoImplicit = false`, `0 sorry`, `0 admit`, `0 custom axiom`, `0 native_decide/bv_decide`) proves unconditionally inside the Lean 4 kernel (`18/18` audited declarations strictly in `[propext, Classical.choice, Quot.sound]`):
- **Base-2 verbatim Mathlib `rothNumberNat` (`behrend_signed_tower_rothNumberNat`, `behrend_signed_tower_Icc_ThreeAPFree`):** $r_3(N) \ge N \cdot 2^{-2.5053376\sqrt{\log_2 N}}$ for all sufficiently large $N$, with a dated comparison against the earlier end-to-end Lean 4 formalization (`dhrstrijker`, $C_2 = 2.50735$) and the earlier Python-certified $M = 32{,}000$ signed-displacement bound (`ZachL111`, $C_2 = 2.5053379476$). The live teorth 4c table accessed 21 December 2026 UTC lists later starred smaller candidates;
- **Natural-log bound (`behrend_signed_tower_natLog`):** $r_3(N) \ge N \cdot \exp(-2.0858304\sqrt{\log N})$ for all sufficiently large $N$;
- **Odd-modulus $(\mathbb{Z}/m\mathbb{Z})^n$ bound (`behrend_signed_tower_odd_modulus`):** for every odd integer $m \ge 3$ and all sufficiently large $n$, $(\mathbb{Z}/m\mathbb{Z})^n$ admits a $3$-AP-free subset of size at least $(0.580517\,m)^n$ (improving Strijker's Lean base $0.58002\,m$).

Four proof-engineering advances enable pure-kernel certification on a compact $M = 8192 = 2^{13}$ balanced binary tree (`NTree`) with zero `Nat.gcd` and zero `native_decide`: (1) seam-free shifted torus coordinates ($X = Y + 1/10 \in (0,1)$), (2) compactness-free structural induction for the quadratic $3$-AP defect potential (`exists_trimTower_potential_family`), (3) explicit linear margin stability $\operatorname{vol}(S_{d+1} \setminus S_{d+1,\delta}) \le 7(d+1)\delta$ (bypassing Dominated Convergence), and (4) derivative-free integral chord-error (`prim_chord_error`) with sharp four-regime curvature $\max \kappa \approx 0.7824 < 4/5$ ($6.25\times$ tighter than prior factor $5$). Independently re-checked by zero-float `verify_signed_tower_8192.py` (`oracle_receipt.json`, `witness_sha256: 1b74e17a03b94ed9...`). Manuscript: `lab/omni_end_to_end_behrend_25053376/paper/main.pdf` (`SHA-256: 426d87ec3e5d5626a5a9547219c7ecc583c6cc90f4bb2c9359dee2283912fa83`).

---

## V.1c End-to-End 6-Kernel Lean 4.35 + Mathlib Four-Region Row-Memory dated 15 December 2026 candidate: $r_3(N) \ge N \cdot 2^{-2.505332611\sqrt{\log_2 N}}$ (`lab/omni_end_to_end_row_memory_behrend_2505332611/`)

Eliminating the distinction between four-region Python certificates and end-to-end Mathlib proofs, `RowMemoryBehrend` (`14,905` lines across `37` Lean `v4.35.0` + Mathlib files, `autoImplicit = false`, `0 sorry`, `0 admit`, `0 custom axiom`, `0 native_decide/bv_decide`, `23/23` audited declarations strictly in `[propext, Classical.choice, Quot.sound]`) proves unconditionally on **verbatim Mathlib `rothNumberNat`, `ThreeAPFree`, `Finset.Icc`, and `ZMod`**:
- **Base-2 verbatim Mathlib `rothNumberNat` (`behrend_row_memory_rothNumberNat`, `behrend_row_memory_Icc_ThreeAPFree`):** $r_3(N) \ge N \cdot 2^{-2.505332611\sqrt{\log_2 N}}$ for all sufficiently large $N$, strictly surpassing `0TH-DISC-018` (`2.505332615*` Python), Alex Gu PR `#840` (`2.505333822*` Python), `0TH-DISC-019` (`2.5053376` Lean), `ZachL111` (`2.5053379476`), and `dhrstrijker` (`2.50735`);
- **Natural-log bound (`behrend_row_memory_natLog`):** $r_3(N) \ge N \cdot \exp(-2.085826218\sqrt{\log N})$ for all sufficiently large $N$;
- **Odd-modulus $(\mathbb{Z}/m\mathbb{Z})^n$ bound (`behrend_row_memory_odd_modulus`):** for every odd integer $m \ge 3$ and all sufficiently large $n$, $(\mathbb{Z}/m\mathbb{Z})^n$ admits a $3$-AP-free subset of size at least $(0.58051834\,m)^n$.

The formalization unifies the full four-region row-memory torus tower, compact closed $\delta$-trimmed `IsLatticeBlock (2^d)` construction, exact Haar-measure `rowOp` recursion with explicit $10(d+1)^2\delta$ trimming stability, Propositions 2A–2B, one-sided chord interpolation ($K_{\mathrm{curv}} = 5/2$), closed-form mark concavity ($\Psi'' \le -1/32$, $\Psi_\Delta'' \le 1/200$), and a 24-module zero-Mathlib pure-kernel `decide` certificate ($n = 24{,}576$, $32{,}768$-leaf depth-15 `NTree`, $58$-digit exact multipliers). During `BridgeCore.lean` formalization, the Lean kernel caught and forced the repair of a missing factor of $n = 24{,}576$ in `WitnessChecks.checkWRow` (re-verified across all `3,951/3,951` affine-slope cells). Audited **6/6 PASS** across all six operational Lean `v4.35.0` kernels (`MULTI_KERNEL_AUDIT.json`: `lean` `9.44s`, `leanchecker` `36/36` submodules `1,206.26s`, `leanchecker-paranoid` `36/36` submodules `1,506.38s`, `con-leche --verified` `44,107` decls `729.85s`, `con-ron --verified` `44,107` decls `367.17s`, Rust `nanoda_bin` `46,018` decls `1,259.46s`; honest Windows `lean4lean.exe` header probe recorded) and independently corroborated by zero-float `verify_row_memory_exact.py` (`oracle_receipt.json`, `witness_sha256: 5c4e67bbf13bf09d...`, `3/3` negative controls rejected). Manuscript: `lab/omni_end_to_end_row_memory_behrend_2505332611/paper/main.pdf` (`SHA-256: 4e1fafe94f268357310df5b9f199855def287685a30cbd13b38033ebc1508ad0`). Note: the separate companion Python-assisted certificate `0TH-DISC-051` ($C_{4c} < 2.505332603^*$) reports a smaller numerical exponent without formalizing the Haar-measure transfer end-to-end in Lean 4. The live teorth 4c table accessed 21 December 2026 UTC lists later starred smaller candidates. Starred table entries are not refereed world records.

---

## V.2 Infinite-Family Odd-Cycle Shannon-Capacity Beat ($C_{16j+9}$, $j \ge 1$) & Four dated 15 December 2026 capacity candidates (`lab/odd_cycle_infinite_family/`)

Extending the Wolfram MathWorld–cited `zero-error-torus-frontier` lineage (`0TH-2026-016`), we prove five theorems end-to-end inside standalone zero-Mathlib Lean 4.35.0 (`[propext, Classical.choice, Quot.sound]`, zero `sorry`, zero `native_decide`, `leanchecker --fresh Solution` PASS):

1. **Universal All-$j \ge 1$ Infinite Family (`Solution.t1_infinite_family_cgr_beat`):** For every integer $j \ge 1$, with $k = 2j + 1$, $n = 8k + 1 = 16j + 9$, $M_k = 4k^2 + j = (n^2 - n - 8)/16$, and $m = M_k - 2$,
   $$\alpha\!\left(C_{16j+9}^{\boxtimes 16}\right) \ge \bigl(M_k^4 + 6m^2 + 8m + 6\bigr)\, n^8 = \bigl(M_k^4 + 6M_k^2 - 16M_k + 14\bigr)\, n^8 > (M_k n^2)^4,$$
   strictly improving Codenotti–Gerace–Resta (2003) Theorem 1 across infinitely many odd cycles $C_{25}, C_{41}, C_{57}, C_{73}, C_{89}, \dots$.
2. **$C_{25}$ dated capacity candidate (`Solution.t2_c25_new_world_record`, $p = 144$, `T3c -> T3c -> C4b`):** $\Theta(C_{25}) \ge \mathbf{12.344900235675682}$ (strictly improves our November 2026 MathWorld-cited bound `12.344196091426841` by `+0.000704`).
3. **$C_{41}$ dated capacity candidate (`Solution.t3_c41_world_record`, $p = 432$, `T3c^3 -> C4b`):** $\Theta(C_{41}) \ge \mathbf{20.356925009821411}$ (`+0.007977` over CGR 2003 Table 1).
4. **$C_{57}$ dated capacity candidate (`Solution.t4_c57_world_record`, $p = 1296$, `T3c -> T3e -> T3c^2 -> C4b`):** $\Theta(C_{57}) \ge \mathbf{28.362024696562072}$ (`+0.005651` over CGR 2003 Table 1).
5. **$C_{73}$ dated capacity candidate (`Solution.t5_c73_world_record`, $p = 1296$, `T3e^2 -> T3c^2 -> C4b`):** $\Theta(C_{73}) \ge \mathbf{36.364873243254030}$ (`+0.004370` over CGR 2003 Theorem 1).

Exact last-digit tightness and 2/2 negative controls pass in `lab/odd_cycle_infinite_family/verify.py --controls`. Manuscript: `lab/odd_cycle_infinite_family/dist/Donahue_2026_odd_cycle_infinite_family.pdf` (`SHA-256: aa1cba487e622b28090c3535c2ae75def5a3a608b2ad19f66485ffb2b542f027`).

---

## V.3 Summary of Full December 14–15, 2026 Frontier Suite

In addition to Sections V.1–V.2 above, the December 14–15 expansion recorded in `FINDINGS.tsv` (`CAPSET27`, `AG3Q27F`, `B4CGU27`, `MBAND27F`, `DEC15EX`, `B4CW27`, `SHANN27`) and `BOUND_ZOO.csv` covered these studies.

**Scope correction, 20 December 2026.** The [previous wording of the December addendum](https://github.com/0thernes/erdos-142-atlas/blob/74603f472ce17aec46ce825c1aaa62d30609e37a/docs/DEC15_WORLD_RECORDS_ADDENDUM.md#L62-L67) overstated formal coverage and priority. The following qualifications apply to CAP27R, CAPSET27, AG3Q27 and AG3Q27F.

- **Ternary cap sets.** The [Lean implication](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/capset_world_record/CapSetTransfer.lean) gives $C_4 \ge 2.2297163214$ under `LuRecursiveCapSetStep` for three specified rounds. The matrix target 2.2297163382 additionally uses an [exact Python count](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/capset_world_record/verify_capset_record.py). The growth interpretation requires an analytic transfer. The [joint-score study](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/capset_packing/README.md) specifies two packing assumptions.
- **Line-free sets in affine three-space.** [Lean](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/ag3q_farkas_records/FiniteFieldBridge.lean) verifies three rational thresholds and nine finite upper bounds. At $q=19$ that proof gives 6126. On 26 December the [residue proof](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/ag3q_farkas_records/Order19.lean) verified the stronger upper bound 6125 in Lean. A [separate integer computation](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/ag3q_farkas_records/verify_ag3q_records.py) also gives 6125. The asymptotic upper-bound coefficient $0.595901\ldots$ comes from the [paper](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/ag3q_farkas_records/AG3QFarkasRecords.pdf). At $q=5$ the [orbit cover](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/h5_five/OrbitCover5.lean) is one part of the computer-assisted value 70. The [remaining formal step](https://github.com/0thernes/erdos-142-atlas/issues/15) concerns the residual refutations.
- **All-order Lasserre, Sherali–Adams, Higher-$k$, Subquarter #160, Torus Reducibility, Non-Abelian & High-Strangeness Closures:** Unconditional all-order Lasserre barrier (`lab/omni_unconditional_lasserre/`), 11-integer $SA_3$ $50/131 > 8/21$ (`lab/sa3_refutes_8_over_21/`), $SA_4(H_3) \le 0.354668$ & $SA_3(H_4) \le 49{,}818{,}634/91{,}617{,}835$, $v_3 \le 74/243$ & $v_4 \le 20/81$ + zero-Mathlib Ellenberg–Gijswijt (`lab/slice_rank_torus_decay/`, `lab/torus_cap_bridge/`), end-to-end $k = 5..8$ Lean asymptotic bounds (`lab/multiband_lifts/`) and direct $k=4$ signed-circle (`lab/four_ap_signed_circle/`), Erdős #160 $s < 1/4$ & $[3,16]$ ghost collapse (`lab/subquarter_bridges/`), all-$\beta$ planar notch (`lab/planar_notch_obstruction/`, `lab/planar_notch_blowup/`), step-3 nilpotent $UT_4(\mathbb{F}_2) = 34$ (`lab/ut4_f2_nonabelian/`), Post-Szekeres echo $260+2$ (`lab/post_szekeres_echo/`), Klein-bottle immunity, Rényi-2 splitting, $1/3$ uniform prefix, and a periodic comparison obstruction at $104/89$ with optimality open, all under zero unauthorized `sorry`/`partial_def` (`SORRY_ALLOWLIST.json`).

---

## V.4 Multi-Kernel & Global Literature Audit Closures (`lab/omni_end_to_end_behrend_25053376/audits/`)

- **6-Independent-Kernel Lean 4.35.0 Audits (`MULTI_KERNEL_AUDIT.json`):** Full **6/6 PASS** (`lean`, `leanchecker`, `leanchecker-paranoid`, `con-leche --verified`, `con-ron --verified`, Rust `nanoda_bin` with strict axioms; honest Windows `lean4lean.exe` header probe recorded) on:
  - `lab/omni_end_to_end_row_memory_behrend_2505332611/` (`RowMemoryBehrend.VerifyAxioms`: `36/36` submodules in `leanchecker` + `leanchecker-paranoid`, `44,107` decls in `con-leche` & `con-ron`, `46,018` decls in `nanoda_bin` across the full `403.8 MB` Mathlib + certificate proof closure);
  - `lab/behrend_4c_world_record/lean/` (`1,695` decls in `con-leche` & `con-ron`, `1,898` decls in `nanoda_bin`);
  - `lab/odd_cycle_infinite_family/lean/` (`2,948` decls in `con-leche` & `con-ron`, `3,206` decls in `nanoda_bin`).
- **5-Independent-Kernel Zero-Mathlib Audit (`five_kernel_audit_zero_mathlib.json`):** Breakthroughs II (`omni_ag35_concrete_drat_71`), IV (`omni_subquarter_erdos160_ratio16`), and V (`omni_class3_nilpotent_hardy142`) passed 5/5 independent Lean kernels (`lean`, `leanchecker --fresh`, `con-leche`, `con-ron`, `nanoda_bin` verifying 8,709 exported declarations with 0 errors), while Breakthroughs I & III passed `lake env leanchecker --fresh`.
- **`YaelDillies/apap` `DummyPositivity` Taint Audit:** Full local build of `APAP.FiniteField` (7,170/7,170 jobs GREEN) confirms `APAP.FiniteField.ff` depends strictly on `[propext, Classical.choice, Quot.sound]` (zero `sorryAx` taint in the compiled theorem, though 14 `sorry`-backed `@[positivity]` tactic extensions remain a latent tactic hazard in upstream source).
- **Live External Platform Audit (Dec 15, 2026):** Directly verified `CubeJerry/open-math-agents` (`261416a2`), `cairn-commons.com` (`C-58`), `prove2.me`, `theoremradar.com` (confirming `0thernes` `PALOMAR-2026-12-07-000031` LIVE VERIFIED across all 4 papers), `ulam.ai`, and `projectforty2.ai`; Software Heritage Save Code Now requests accepted 4/4 (`swh_save_receipts_dec15.json`).

---
