# ERDŐS #142 — THE JOINT FIXED POINT

**26 December 2026 · Cyclic Lasserre gaps.** At orders 23 and 29, [closed Lean proofs](lab/angle16_kernel/README.md) establish strict separation between positive levels three and two. The [paper](lab/angle16_kernel/CyclicGaps.pdf) gives integer witnesses and corrects the rounding in earlier summaries. The largest progression-free sets have sizes 6 and 8. Level two exceeds those sizes, although its floor is exact. [A separate limitation](lab/angle16_kernel/LocalLimit.lean) shows that consistent local laws on at most $M$ sites can allow expected size $n/M$. A square involving all sites rejects the example when $n>M$.

**26 December 2026 · Proof-checked upper bound in affine three-space.** A line-free set over a field of order 19 has at most **6,125** points in three dimensions. [Lean proof](lab/ag3q_farkas_records/Order19.lean) · [Paper](lab/ag3q_farkas_records/AG3QFarkasRecords.pdf) · [Reproduce the computation](lab/ag3q_farkas_records/README.md). The proof verifies a previously computational bound. It leaves equality and the interval problem open.

**Three verification studies · 20 December 2026.** The [mixed threshold proof](lab/prime_thresholds/allprime/README.md) covers every prime from five using native evaluation in four cases. The [cap-set calculation](lab/capset_packing/README.md) checks a matrix root to 15 decimal places and identifies two packing hypotheses. The [three-term review](lab/upper_comparison/README.md) compares four drafts and gives a failing test for the proposed 0.27 parameters. These results leave the integer asymptotic open.

**Five research questions · 17 December 2026.** [Proofs, papers and replay](lab/five_fronts/README.md) · The single-count digit test admits density $38/63$ with three intervals. For two intervals the optimal uniform allowance is $+1$. The [formal five-term lower bound](lab/five_fronts/concentration/SharpReal.lean) now has the factor $(\log_2 N)^{-1/3}$ with the previous exponential coefficient. The [three-term transfer draft](lab/five_fronts/transfer/README.md) and [conditional upper-bound calculation](lab/five_fronts/matching/README.md) leave the asymptotic gap open.

**All-$k$ uniform interval doubling & Cantor packing (`v0.27.0`) · proof-checked.** Six Palomar-isolated zero-Mathlib Lean 4.35.0 theorems (`lab/uniform_doubling_k/PalomarSolution.lean`, `leanchecker`-verified, strictly `[propext, Classical.choice, Quot.sound]`) establish exact integer binary-tree Cantor packing matching the universal doubling ceiling $2 - 1/\lceil k/2\rceil$ to the exact leading constant $2/k$ as $k \to \infty$, plus seven sharp all-$N$ dual-certified rational doubling bounds strictly surpassing $3/2$ for $k \ge 6, 7, 8, 9, 10, 12, 16$. [Paper](lab/uniform_doubling_k/paper/Donahue_2026_all_k_uniform_doubling.pdf) · [README](lab/uniform_doubling_k/README.md).

**All-$\beta$ planar notched-domain midpoint-potential obstruction (`v0.27.0`) · proof-checked.** Four Palomar-isolated Lean 4.37.0-rc1 + Mathlib theorems directly over $\mathbb{R} \times \mathbb{R}$ and 2D Lebesgue outer measure (`lab/planar_notch_obstruction/PalomarSolution.lean`, `leanchecker`-verified, strictly `[propext, Classical.choice, Quot.sound]`) prove full-domain impossibility, uniform-gap exponential blow-up, explicit finite dyadic grid witnesses, and the arbitrary-deletion exponential lower bound $K \ge \exp(\Omega_\beta(\delta^{-1/2}))$ across the entire continuous real interval $\beta \in (1/12, 1/8]$ (including both $\beta = 1/10$ and $\beta = 1/8$) with zero measurability assumption on $S$ or $f$. [Paper](lab/planar_notch_obstruction/paper/Donahue_2026_planar_notch_obstruction.pdf) · [README](lab/planar_notch_obstruction/README.md).

**Forensic TCB closure & vault triage (`v0.27.0`).** Eliminated `bv_decide` from `lab/torus7/Grid.lean` via a pure-kernel GMP proof; closed all five AG(3,5)/$H_5$ affine lemmas in `lab/h5_five/AffineRealization.lean`; pinned and replayed `lab/remark67`; restored four Zenodo DOIs (`10.5281/zenodo.25120419`, `25120443`, `25120511`, `25120734`, live HTTP 200 as of 2026-12-15 after earlier draft scrubbing); and rescued verified vault works `lab/endpoint_saturation_k45/`, `lab/joint_frontier_v3/`, and `lab/erdos142_sa_suite/` ([triage ledger](docs/UNMERGED_VAULT_TRIAGE.md)). Erdős #142 remains open; all preprints are unrefereed.

**Sharp density variation · proof-checked.** As $k\to\infty$, the worst relative loss at doubling over all interval lengths is asymptotic to $1/k$. [The revised paper](lab/scale_limits/GrowthII.pdf) and [Lean proof](lab/scale_limits/Sharp.lean) cover the prime number theorem input, real suprema and limits. The fixed-$k$ formula in Erdős #142 remains open. [Replay and dependencies](lab/scale_limits/README.md) · [Audit of items 8–28](lab/scale_growth/ROADMAP_08_28.md).
### Atlas v2: three renormalization flows, the defect exponent, and the 2026 correction

**Independent two-state checks.** The [symmetric-error replay](lab/two_state_audit/README.md) and the [one-sided comparison](lab/one_sided/README.md) together give [0.58050964981133, 0.580509669844] for the fixed operator under the written interpolation estimates. See the tighter [blockwise comparison](lab/two_sided_tower/README.md), the [volume bounds](lab/tower_envelope/README.md) and the [proof assumptions](lab/two_state_audit/Enclosure.pdf).

**Sharp doubling for $k\ge4$ · proof-checked.** For every positive $n$, $2r_k(2n)\ge3r_k(n)$, with equality at $k=4,n=2$. This reduces [the proposed $5/4$ bound](https://github.com/0thernes/erdos-142-atlas/issues/7) to triples. For all $k\ge3$ a five-block construction gives a uniform positive gain at every fixed dilation above $55/34$. [Paper](lab/five_blocks/Five.pdf) · [Lean proof](lab/five_blocks/Lower.lean) · [Examples and replay](lab/five_blocks/README.md).

**Prime-length progressions · computer-assisted · unrefereed.** The [paper](lab/prime_thresholds/Grid.pdf) gives an argument for Maran, Reddy, Sharma and Tripathi’s Conjecture 4.2, $w_2(p;p+2)=p(p-1)+3$ for primes $p>3$. It combines a rigidity proof for $p\ge29$ with exhaustive checks through 23. [Lean components and independent SAT replay](lab/prime_thresholds/README.md) · [Exact thresholds near primes](lab/prime_thresholds/Thresholds.pdf) · [Local curvature and counterexamples](lab/local_curvature/README.md). The fixed-length asymptotic question in Erdős #142 remains open.

**[Adjacent gaps and infinite prefixes](lab/persistent_gap/README.md) · study 1.0.0 · proof-checked.** If the gap between the three-term and four-term maxima stays bounded along a subsequence, one infinite three-free set achieves a lower limit of at least half the running maximum. The [paper](lab/persistent_gap/PersistentGap.pdf) and [Lean proof](lab/persistent_gap/PersistentGap.lean) connect SP-35 and SP-46, prove the shortest universal buffer and give an all-length lower estimate for every $k>4096$. The [combined verification](https://github.com/0thernes/erdos-142-frontier-dossier/issues/1) discharges both analytic inputs for the existential result. The triple-versus-four gap and Erdős #142 remain open.

**One-sided interpolation · 12 December 2026 · computer-assisted.** [Exact integration at 4,227,201 nodes](lab/one_sided/README.md) raises the certified rate for the fixed 555tery witness in Deldor14’s construction to 0.58050964981133. The [paper](lab/one_sided/margin.pdf) bounds the interpolation allowance by 2. Under the geometric transfer the base-two coefficient is below 2.505367111909. [Lean](lab/one_sided/Margin.lean) checks the scalar arithmetic. External review is pending and Erdős #142 remains open.

**Affine Behrend towers · 12 December 2026 · proof-checked.** A [uniform volume ceiling](lab/affine_ceiling/README.md) of 1151/2000 holds across arbitrary depths and real affine cuts in the stated recurrence. The terminal score has a strict deficit even at equality. [Paper](lab/affine_ceiling/paper.pdf) · [Lean statements](lab/affine_ceiling/Ceiling.lean) · [Exact checks](lab/affine_ceiling/checks.txt). Two-state displacement towers are outside this family. Erdős #142 remains open.

**Interval splits · 12 December 2026 · proof-checked.** For every $k\ge3$, the sum of the worst relative split losses over any block of dyadic scales lies between the logarithmic density drop $\Delta$ and $8+14\Delta$. [Lean also proves](lab/dyadic_splits/Interval.lean) that the Angle 28 three-scale test at powers of two suffices for full doubling. The test itself and Erdős #142 remain open. [Preprint](lab/dyadic_splits/paper.pdf) · [Proofs and replay](lab/dyadic_splits/README.md) · [Audit of items 8–28](lab/dyadic_splits/STATUS.md)

**17 December 2026 · Fixed-cardinality moments · proof-checked.** For fixed $k\ge3$, let $M_N(h)$ minimize $\sum_{x\in A}(2x+1)$ over progression-free $h$-sets in $[0,N)$. The [finite inequality and half-size criterion](https://github.com/0thernes/erdos-142-frontier-dossier/tree/ca65afda7535c1c9440fca720c8a6d1cc4879b2c/lab/half_triangle) give $r_k(n)M_N(h)\le nh^2$ for $n\le N$ and $1\le h\le r_k(n)$. At $h=\lceil r_k(2n)/2\rceil$, doubling is equivalent to $M_{2n}(h)\sim nh$. The [uniform extension](https://github.com/0thernes/erdos-142-frontier-dossier/tree/48bfac2acbdcc58f659a32b6af011b0de89f9b15/lab/interior_moments) proves the same doubling test in the form $r_k(n)M_n(h_n)\sim nh_n^2$ for every sequence with $1/C\le h_n/r_k(n)\le1-1/C$ eventually, for a fixed positive integer $C$. The fraction may oscillate. Under doubling, convergence is uniform up to full rank. Doubling remains open.

**12 December 2026 · Triangular weights · proof-checked.** A [finite inverse and six Lean modules](lab/triangle_criterion/README.md) show that $r_k(2n)\sim2r_k(n)$ exactly when the optimum with weights $2n-1-2x$ is asymptotic to $n r_k(n)$. At $k=3,n=9$ every weighted optimizer has four points and every largest set has five. The [paper](lab/triangle_criterion/paper.pdf) also gives an unconditional sum bound and a joint counting test. D2, E1 and Erdős #142 remain open.

**Repeated squaring · 12 December 2026 · proof-checked.** Sampling the normalized three-term logarithmic deficit at $N=2^{b2^j}$ retains at least 0.7507322285142 of its global limsup for each positive integer $b$. The exact factor is sharp for nonnegative nondecreasing subadditive sequences. The sign of the limsup and the asymptotic formula remain open. [Paper](lab/dyadic_sampling/Sampling.pdf) · [Standalone Lean proof](lab/dyadic_sampling/Sampling.lean) · [Replay](lab/dyadic_sampling/README.md) · [Roadmap update](lab/dyadic_sampling/roadmap-update.md)

**Arithmetic partitions · 12 December 2026.** A [Lean-checked theorem](lab/partition_law/README.md) bounds how often extremal sets can concentrate on short arithmetic progressions. Each scale can use a different set and partition. The [paper](lab/partition_law/paper.pdf) derives the average bound and explains why individual exceptional lengths remain possible. Erdős #142 remains open.
**Distribution for sublinear partitions · 12 December 2026 · derived.** For every $2\le H=o(k)$, the worst total variation and Pearson divergence of an extremizer across at most $H$ arithmetic progressions are each asymptotic to $1/k$. The [one-prime proof](lab/prime_windows/README.md) extends the [earlier total variation range](lab/uniform_variation/README.md) and controls very short cells. [Paper](lab/prime_windows/PrimeWindows.pdf) · [Lean 4](lab/prime_windows/PrimeWindows.lean) · [Exact checks](lab/prime_windows/check.json)

**Proof-checked · gap.** For any prime $3\le p\le k$, the two distances are at most $1/(p-1)+H/(p-1)^2$ and $1/(p-1)+6H/(p-1)^2$, respectively. At interval length $k$, isolating the omitted point gives $1/k$ and $1/(k-1)$. The limits use the prime number theorem on paper. The fixed-length asymptotic problem remains open.

**Distribution across progressions · 12 December 2026.** Among all interval lengths, all extremizers and partitions into at most $H$ arithmetic progressions, the worst total variation between the two cell distributions is asymptotic to $1/k$ for $2\le H=o(k/\log k)$. The [finite bounds](lab/uniform_variation/UniformVariation.lean) are proof-checked. The [paper](lab/uniform_variation/variation.pdf) derives the limit as $k$ grows using the prime number theorem. [Tests and proof scope](lab/uniform_variation/README.md).


**Owner:** Alex Donahue (0thernes) · **Agent:** OpenCode Go — GLM 5.3 Abliterated Max
**Interval growth · 12 December 2026 · proof-checked.** For every $k\ge3$, $137r_k(2N)\ge160r_k(N)$. A [second bound](lab/interval_growth/paper.pdf) gives uniform positive relative growth at an explicit dilation just below the golden ratio. [Standalone Lean proof](lab/interval_growth/IntervalGrowth.lean) · [Reproduction](lab/interval_growth/README.md) · [Evidence and remaining work for angles 8–28](lab/interval_growth/ROADMAP-08-28.md). The asymptotic formula remains open.

**Date:** 2026-11-29 · **Status:** working dossier, post-correction · **Prior work:** `ERDOS_142.md`, `FRONTIER.md`, `SCALE_COMPARISON.md`, `RESEARCH_ROUTES.md`, `erdos142-codex-computation/`, `opus-dossier/`, `REPORT FROM ABLITERATED GLM 5.3.txt`

> The prior dossier said the three-term frontier was 1/9. It is not. Raghavan's Mar 2026 (v1; v3 May 2026) theorem gives a lower bound on the deficit proportional to `(log N / log log N)^{1/6}`, so the exponent window is `[1/6, 1/2]`, not `[1/9, 1/2]`. The phrase "the shape is pinned down" is also too strong: the bounds allow the exponent limit not to exist. This atlas corrects both, and adds the third scale — the difference cutoff `D` — that the prior dossier did not have.

---

The modulus-five Heisenberg example leads to a problem about affine lines. A 2010 projective-cap theorem gave the interval 42–44; this atlas closes the exact value self-contained at **$\alpha_4(H_5)=m_3(\mathrm{AG}(3,5))=42$** (`lean/HeisenbergH5.lean` $+606>0$ and independent sharper `lean/H5AffineCap.lean` $+660>186$ 155-plane double counting + dual C++20/Rust/Go exhaustive pencil refutations). [Self-contained $H_5$ closure](lab/heisenberg_h5/README.md) · [Independent $H_5$ verification](lab/neon_frontier_chain/README.md) · [Prior projective analysis](lab/astra_heisenberg/five.md)

**Angle 21 · Five-term progressions in the Heisenberg group · 11 December 2026.** The maximum is **70** in both H₅ and affine three-space over 𝔽₅. The [paper](lab/h5_five/paper.pdf) rules out 54-point line blockers by a plane count and two exhaustive searches. [Code, Lean checks and results](lab/h5_five/README.md) distinguish the computer-assisted upper bound from the kernel-checked witness and incidence arithmetic. This finite result leaves Erdős #142 open. The [December 17 encoding note](lab/h5_five/Encoding.pdf) proves the five affine placements and residual clause semantics. The [input audit](lab/h5_five/README.md#what-the-input-audit-establishes) matches all 13,795 recorded CNF hash prefixes. The LRAT streams are absent from the table.

## Progression saturation and dyadic losses

**12 December 2026 · Progression saturation and dyadic losses.** For every inclusion-maximal k-AP-free set of size m in an interval of length N, Lean proves **m ≥ N^(7/12) for k ≥ 20**, with further exponents 24/41 at k ≥ 44 and 41/70 at k ≥ 92. [The saturation paper](lab/scale_windows/Slots.pdf) gives bounds starting at k = 12. The [finite inverse theorem](lab/scale_windows/Product.lean) connects progression counts to losses of extremal density. Its [counting consequences](lab/scale_windows/Windows.pdf) are paper arguments. The asymptotic formula for the maximum remains open. [Proofs and tests](lab/scale_windows/README.md) · [21-item evidence audit](lab/scale_windows/AUDIT.md)

The minimum size under inclusion-maximality and the maximum size answer different questions. At lengths k ≥ 12, 24 and 48 the minimum satisfies N + (q − 1)m ≤ q m^(1/p) with (q,p) equal to (4,7/12), (8,24/41) and (16,41/70), respectively. The [fixed-position proof](lab/scale_windows/Thin.lean) excludes multiples of three during recursion. At k ≥ 14, 30 and 62, [two offsets](lab/scale_windows/Two.lean) suffice at the corresponding exponent. At k ≥ 20, 44 and 92, [one offset](lab/scale_windows/One.lean) removes the constant. These are the first three stages of infinite families.

For the maximum, [the inverse test](lab/scale_windows/Inverse.lean) starts with a subset of an interval and an explicit upper bound on its number of progressions. The [scalar estimates](lab/scale_windows/Curvature.lean) locate a large downward step of the dyadic log loss when a short block loses substantial density. The rate hypothesis for sharp counting is open. The [Lean reports](lab/scale_windows/axioms.txt) cover this separate package.

## Density across scales · 12 December 2026

**Dyadic oscillation · 12 December 2026 · proof-checked.** The [paper](lab/dyadic_regularity/paper.pdf) compares total shell oscillation with endpoint log loss and bounds all shorter lengths simultaneously off a sparse set of shells. [Lean proofs and checks](lab/dyadic_regularity/README.md) · [21 roadmap targets](lab/dyadic_regularity/ROADMAP.md). [Dossier v2.2.0 DOI](https://doi.org/10.5281/zenodo.25120448) · [Verified archive identifiers](docs/DYADIC_REGULARITY_CITATION.md). An asymptotic formula for Erdős #142 remains open.

## Behrend 4c update · 12 December 2026

**External two-state construction · reported.** [555tery’s updated package](https://github.com/0thernes/erdos-142-atlas/issues/6#issuecomment-7586066305) proposes a base-two coefficient below 2.5053671906. Our [independent check](lab/behrend_issue6_exact/README.md) evaluates all 4,227,201 inequalities at the exact endpoints. The geometry and integer application remain under review. The one-variable product estimate below applies to a different family.

[Six-stage comparison and replay](lab/behrend_4c/README.md) · [Manuscript](lab/behrend_4c/paper.pdf) · [Transfer assumptions for Paper 15](lean/BEHREND_TRANSFER_STATEMENT_FIDELITY.md)

**Signed Behrend kernels · proof-checked.** The [Lean companion](lab/behrend_signed_radius/README.md) proves the sharp common weight 5/4 and the joint spectral radius 1/2 for the signed integral kernels. The [three-page note](lab/behrend_signed_radius/radius.pdf) explains the operator norm and scope. Integer transfer remains open.

**Behrend depth limit · 12 December 2026.** The [common norm and finite search](lab/behrend_depth_limit/README.md) bound the gain over the best depth-K rate by (125/84)(25/28)ᴷ in the specified continuous model. At K = 248 the loss is below 10⁻¹². The [proof and formal scope](lab/behrend_depth_limit/joint.pdf) leave the optimized value and Erdős #142 open. [Roadmap evidence, items 8–28](lab/behrend_depth_limit/LANES.md). [Zenodo 1.0.0](https://doi.org/10.5281/zenodo.25120437) · [All versions](https://doi.org/10.5281/zenodo.25120436) · [Software Heritage](https://archive.softwareheritage.org/swh:1:dir:5101d9a75e8ce2205771a68d7677f40cbfd284d8/).

[12 December 2026 · Reflection and doubling](docs/TOWER_COMPARISON.md). Rows CONE6A, CONE6B, DELD6, POK57 and POK61 distinguish the results of Strijker, Deldor14 and Pokulevskii (555tery). The [independent calculation](scripts/check_tw6.py) confirms the exact minimum across 4,227,201 nodal tests. The coefficient below 2.5053671906 uses a written geometric argument and a probabilistic transfer at fixed depth. These steps are outside the numerical replay.

Two integer checks give a growth rate of at least 0.5603029834 for the six-stage volume recurrence and at most 0.560302961 for Kawane’s specific v4 cuts (AS4CB1). The proposed application gives a base-two coefficient below 2.585685086003 (AS4CB2), pending review. The proof in Lean covers the continuous Green–Wolf transfer and selected arithmetic and geometric steps. An end-to-end coefficient theorem remains open. See S79 and S85–S86 for the related work by LaVerdi, Kawane and the outside replay team. The [five-stage certificate](lab/behrend_depth5/README.md) from the parallel investigation gives λ = 0.5603029833. The [five-stage upper witness](lab/behrend_depth5/COMPARISON.md) gives λ ≤ 0.560302983399, so the six-stage schedule beats these five-stage cuts by at least 10⁻¹² in growth rate. This compares fixed cuts only. The earlier conditional natural-log coefficient below 2.15549 belongs to Paper 15 (MS23B1). Erdős #142 remains open.

**Angle 14 · 20 December 2026.** The [six-ratio construction](lab/sa3-angle14/paper.pdf) gave 952/2475 and refuted the proposed interval value 8/21. The [twelve-ratio study](https://github.com/0thernes/sa3-h3-world-record-lean4/tree/eeef7a6f1018506391b1ba456a9a6e2a16aaaaf5) raises the computer-assisted lower bound to **1616/4195** using a written reduction and an integer replay. The interval upper bound **7776/20165** uses the [finite certificate and limit argument](lab/sa3-angle14/README.md). Their difference is **6736/16918435** (about 0.000398146). The exact relaxation limit and Erdős #142 remain open.

**[Roadmap 19 · Breaker-first five-term progressions](lab/mb5_boundary/README.md).** The Atlas CP20F2 computation already gives the threshold **32**. On 31 cells, once Breaker opens at 16, the smallest set of possible second moves that preserves a win has size **three**. The set {13, 15, 17} works. The [strategy checker](lab/mb5_boundary/check32.cpp) replays the 32-cell win and 31 counterstrategies ruling out all two-cell sets. The [defense search](lab/mb5_boundary/check31.cpp) checks the three-cell rule. Lean checks the reductions conditional on the finite game outcomes. This computer-assisted result leaves the asymptotic problem open.

**Angle 16 · 11 December 2026.** The [interval proof and cyclic certificates](lab/angle16/README.md) show that eight is the shortest interval with a strict gap between levels three and two. Lean proves the interval result. Exact executable checks establish positive-moment gaps at cyclic orders 23 and 29. The two closed cyclic kernel proofs remain open.

**Exact positivity order · proof-checked.** One signed functional respects every monomial bound and every identity of progression-free sets. It violates a localizing inequality and passes the square test exactly at orders below t + ⌈k/2⌉. The general construction now has a [Lean proof and replay](lab/edge_moments/README.md) and a [three-page supplement](lab/edge_moments/ExactOrder.pdf). The optimal cardinality comparison remains open.

**Sharp localizing degrees · 12 December 2026.** For a forbidden progression of length k, a test of degree t can require row degree t + ⌈k/2⌉. One consecutive progression realizes the full cost through an explicit range asymptotic to the maximum size of a progression-free set. [Paper and Lean proofs](lab/edge_transfer/README.md) · [Audit of items 8–28](lab/edge_transfer/Roadmap.md). The numerical asymptotic formula remains open.
**[A power residual for progression-free sets](lab/power_residual/README.md) · proof-checked.** For fixed k ≥ 3 and d ≥ 0, put F(n) = log(n/rₖ(n)) + d log log n. The limit 12F(n) − 3F(n⁴) − 2F(n⁹) → L is equivalent to rₖ(n) ∼ n (log n)ᵈ exp(−C√(log n) − L/7) for some C ≥ 0. Convergence of the signed averages also suffices. A tail error of e in the first statement costs at most e/7 in log scale. The [Lean proof](lab/power_residual/MeanCriterion.lean) starts with the finite interval definition. The [paper](lab/power_residual/Residual.pdf) uses published estimates to exclude this shape for k ≥ 5. Convergence for k = 3, 4 and Erdős #142 remain open.

[Reflection-doubling comparison](docs/research/REFLECTION_COEFFICIENTS.md) · Strijker, Deldor14 and Pokulevskii report stronger base-two coefficients, including C < 2.5053671906. The rational conversion is checked independently. The external geometric and spectral claims retain reported status.

**[Recovering a logarithmic exponent from two power comparisons](lab/order_criterion/README.md) · proof-checked.** The [new criterion](lab/order_criterion/Order.pdf) tests a relative asymptotic with unknown exponent and leading coefficient. It uses the lengths n, n², n³, n⁴ and n⁹. For triples, the Kelley–Meka estimate reduces this family of formulas to [two signed mean limits](lab/order_criterion/Corollary.lean). [Both limits](https://github.com/0thernes/erdos-142-frontier-dossier/issues/5) and Erdős #142 remain open. The [earlier criterion](lab/power_residual/README.md) treats the square-root exponent separately.

**[Two-state certificate](lab/behrend_issue6_exact/SHIFT.md) · computer-assisted.** Subtracting 28 from each entry of the published witness gives a certified operator rate above 0.58050965680760636. The geometric and probabilistic transfer requires a separate argument.

## 0. What changed on 2026-11-29

The [sparse-difference investigation](seats/astra-sparse-differences.md) gives a constant-factor equivalence with the unrestricted interval density and exact low-cardinality cases. The [two-step formulas](seats/astra-pair-formulas.md) cover every prime progression length. The [555tery replay](seats/astra-constant-replay.md) sharpens the recorded three-term construction coefficient to `2√ln(250/73)`. EHPS values below identify their historical construction.

1. **The frontier moved from 1/9 to 1/6.** Raghavan (arXiv 2603.27045v3, Theorem 1.4): `r_3(N) ≤ N exp(−c (log N/log log N)^{1/6})`. The 1/9 of Bloom–Sisask 2023 (an arXiv note, arXiv 2309.02353, with no journal record found; GR187) is superseded. Kıral’s S28 was withdrawn on 2 December 2026. Removing the log-log loss alone would preserve the exponent 1/6.
2. **The defect exponent is the right coordinate.** Write `G_k(N) = log(N/r_k(N))`. The four different targets — exponent limit, leading constant, bounded multiplicative estimate, relative asymptotic — are now separated. For k=3 the unconditional window is `1/6 ≤ liminf log G_3/log log N ≤ limsup ≤ 1/2`.
3. **The third scale.** The problem has three scale parameters: `N` (ambient), `D` (forbidden-difference cutoff), `k` (progression length). The density increment is the N-flow; Raff–Zeilberger's bounded-difference model is the D-flow; the Rankin/Behrend/EHPS constructions are the k-flow. Their interaction motivates experiments. The question fixes k, and the ordinary density limits in k and N disagree. [Quantifiers and diagonal examples](seats/astra-diagonal-limits.md) The bounded-difference scale comparison (prior work, `SCALE_COMPARISON.md`) is a partial commutation theorem: `δ(L_D)/β_k(D) → 1` outside a set of cutoffs of logarithmic density zero.
4. **The local-maximum game.** A new finite obstruction: committing to a locally maximum half can permanently exclude the global optimum; 9 of 50 exhaustive cases rule out every optimal left half. The ternary Cantor set explains one case and shows why the classical construction is asymptotically too sparse.
5. **The entropy bridge.** `log_2 I_k(N) = Θ_k(r_k(N))` (Morris–Ortega–Rué, July 2026) and `log_2 I_k(N)/r_k(N) → 1` on a log-density-one set (Pollard–Codex, Nov 2026). The counting function is now an alternative order parameter, with its own quantifier gap.
6. **The no-go countermodel.** An accurate leading deficit can coexist with a full interval of doubling losses. [Section 9 and the Lean proofs](lab/angle28/README.md) give the precise exclusion for formulas with vanishing doubling loss.
7. **The formal vacuity proof.** `Opus142Vacuity.lean` formalizes that the upstream `erdos_142` becomes `IsEquivalent.refl` when `answer := r`. The problem's mathematical content lives in an informal "formula must be explicit" convention that Lean does not encode.

---

### Finite interval laws and verification updates, December 1, 2026

Let $r_k(N)$ be the largest size of a subset of $N$ consecutive integers that contains no arithmetic progression of $k$ terms with positive common difference. Five Lean theorems relate these exact finite maxima (ASTINTERVAL). For $1\le k\le \ell$, every $k$-term-progression-free set also avoids an $\ell$-term progression, so $r_k(N)\le r_\ell(N)$. If $N<k$, all $N$ sites may be taken and $r_k(N)=N$. For $k\ge 1$ and $t\ge 0$ the interval bounds are

$$r_k(N)\le r_k(N+t)\le r_k(N)+t.$$

The lower bound preserves a set when the interval grows. For the upper bound, remove the last $t$ sites from an optimal set. The case $t=1$ shows that each increment is zero or one. Both values occur: $r_3(2)=r_3(3)=2$, while $r_3(4)=3$ with witness $\{1,2,4\}$. The full three-site interval contains a progression, as does the full four-site interval. [Lean proofs](lean/IntervalLaws.lean)

The finite SAT archive records 312 upper certificates. A fresh replay regenerates the encoded formula and the solver trace, checks their digests, and runs the proof checkers. Resuming a run requires that the case, input digests, and checker executable digests match the saved result (ASTSATROW). For cases where unit propagation already gives a contradiction, the historical writer stored a single line feed for an empty list of proof steps. The corrected writer reproduced the original single-byte trace for $k=3$, $N=4$. A fresh replay matched the archived formula, DRUP and LRAT digests for all 16 cases with no DRUP steps and four additional cases. The CakeML checker accepted all 20 LRAT proofs. [Replay driver and historical receipts](grok-dossier/lab/verified_sat/README.md)

The historical errata script also miscounted occurrences of the **correct** value $27^{11}=5{,}559{,}060{,}566{,}555{,}523$ as repairs and treated the next-action field of a finding as its status. ASTERR27 records the correction to both operations. The exponent and its value are unchanged by a second replay. [Errata script](scripts/apply_errata_2026-12-01.py) · [Findings register](FINDINGS.tsv)

The G2 encoding now has a proof of what a satisfying assignment means. For $k\ge 2$ and $1\le t\le N$, a choice of sites extends to a satisfying assignment exactly when it avoids every $k$-term progression and selects at least $t$ sites. In one direction, the proof constructs the counter from the number of unselected sites in each prefix. In the other direction, the clauses force a contradiction if too many sites are missing. An independent comparison recovered all 312 archived DIMACS input hashes from 111,333 progression clauses and 344,624 counter clauses. The general theorem applies to typed clauses. The comparison checks how their variables and signs were written to disk in these 312 instances. [Lean theorem](lean/G2SequentialCounter.lean) · [Archive comparison](lab/astra_audit/encoding-proof.md)

## 1. The defect exponent: the clean formulation

### An exact answer for the first Sherali–Adams relaxation

Burer and Vandenbussche studied the same first lift in 2006. Their Table 2 reports 34.2857 at 60 sites and 40.0000 at 70 sites, both agreeing with the formula below at the reported precision. Historical priority for the uniform formula and its sharp threshold remains unestablished. [Original numerical results, Table 2](https://sburer.github.io/papers/012-liftproject.pdf#page=17)

On the interval hypergraph whose edges are nonconstant three-term progressions, the full first-round Sherali–Adams upper relaxation has optimum exactly `4N/7` for every `N≥11`. The first ten lengths include exceptions, and at `N=10` the exact optimum is `166/29`. Neon supplied the uniform feasible moments and finite numerical observations. Exact rational primal and dual certificates plus partition into blocks establish the eventual equality. Thus this relaxation has a positive limiting density even though the integer optimum has density tending to zero. [Proof and sources](seats/astra-full-sa.md) · [Independent exact checker](lab/astra_sa_blocks/check.py)

When the same first lift also requires a positive semidefinite moment matrix, its limiting optimum density is exactly one half. A sum over overlapping windows gives the upper bound, and Dash furnished the half-density construction in 2001. [Window proof and boundary cases](seats/astra-psd-windows.md)

The first strict separation occurs at 15 sites and persists at every larger size. At 15 the semidefinite optimum is at most 17/2 and the linear optimum is 60/7. Positive semidefinite witnesses establish equality at every smaller positive length. A center-weighted cut tightens the 15-site interval to `25/3 ≤ G(15) ≤ 433/51` (width 8/51, from 1/2), and a modular construction gives `G(N) ≥ N/2 + N/(2q)` with `q` the least odd integer `> ⌊(N−1)/2⌋`, hence `liminf (G(N)−N/2) ≥ 1`; the upper window is still `N/2+O(√N)` and the density still 1/2. Priority of the refinements is unverified. [Exact separation proof and certificates](lab/astra_psd_onset/README.md) · [Center-weighted cut](lab/astra_psd_cut/README.md)

For the pure linear second-round Sherali–Adams model, write its optimum as U(N) (`UFull(N)` after repairing formalization bugs `E33` and `E34`). The sharp threshold is `U(N) < N/2` for every `N ≥ 17`, **unconditionally proved in zero-Mathlib Lean 4.35.0 by two independent trie verifiers** (`lean/SA2CertsKernel.lean` oct-trie and `lean/SA2FullCerts.lean` binary-trie, upgrading P1 `T5.13` to `proved`). **P5 Tier-B `Q6` is closed with zero gap: `lim_{N → ∞} UFull(N)/N = 6/13`** via two independent zero-Mathlib Lean 4.35.0 proofs (`lean/SA2ExactLimit.lean` and 5-kernel `lean/SA2ExactSixThirteenths.lean` over the 2D multiplicative Følner grid `d = 2^a 9^b`, superseding all finite-`N` and TI-dual upper bounds). Companion Lean proofs establish exact all-`k` **`lim SA_1(H_k(N))/N = (k-1)^2/(k^2-k+1)`** (`lean/SAHierarchyExact.lean`), the universal **Rook-Placement SA law** with Rook Transpose Duality `rookBoard_symm`, exact zero-gap `lim SA_2(H_4)/N = 21/34` & `lim SA_2(H_5)/N = 52/73`, and strict round-3 separation `8/21 ≤ liminf SA_3(H_3)/N ≤ limsup ≤ 8/19 < 6/13` (`lean/RookFolnerSA.lean`), alongside the all-round linear barrier (`SheraliAdamsBarrier.lean`, `SheraliAdamsHierarchyBarrier.lean`). On the SDP side, `lean/Lasserre3CyclicSOS.lean` proves the **first pure-kernel strict `L_3^+ < L_2^+` separation** on `ℤ_13` (`4 ≤ L_3^+ ≤ 40001/10000 < 40859/10000 ≤ L_2^+`; Safe Rust extends to `ℤ_23, ℤ_29`), while standalone 18-module 5-kernel `lab/neon_spectral_sos/` (`46` audited theorems) proves **`L_2(H_3(N)) ≥ N^{2/3}/2` (`∀ N ≥ 1000`)**, exact cyclic `L_2(ℤ_p) = cap_3(ℤ_p)` (`p = 5..37`), first prime integrality gap at `p = 41` (`9 < 10.293788 ≤ L_2(ℤ_41) ≤ 10.848255`), and interval `L_2(H_3(N)) < 0.400` at `N = 28, 29`; linear `Ω(N)` fixed-level Lasserre/SDP `Q7` remains open. [Exact 6/13 Q6 closure](lab/sa2_exact_limit/README.md) · [Rook-Placement SA law](lean/RookFolnerSA.lean) · [Lasserre-3 separation](lab/lasserre3_agl/README.md) · [Spectral/SoS Lasserre-2 suite](lab/neon_spectral_sos/README.md)

**Four-term cutoffs 23–26 (computer-assisted).** The exact value is $11/27$ throughout. The cutoff-23 certificate gives $27 f_{4,23}(n)\le11n+166$ at every length. A period-27 word gives the matching lower bound through step 26, and 20 sites at length 34 force the intercept. At step 27 this word first fails in a prefix of length 82; cutoffs 27–34 are now closed at $2/5$ below. [Proof, certificates and replay](lab/cutoff23-26/README.md)

**Two jumps at period 54 (proof-checked).** The largest support avoiding four-term progressions has 22 sites at cutoff 26, 18 at each cutoff from 27 through 53, and zero once the cutoff reaches 54. Step 27 forbids each opposite pair. Step 54 revisits a single site four times. A parity restriction and a repeated 27-site pattern give the first value. The second uses an 18-site witness and three affine cases that exclude 19. Lean checks all five refutations in the two finite problems. [Proof and replay](lab/cutoff27-period54/kernel/README.md) · [Paper](lab/cutoff27-period54/kernel/Cycle54.pdf)

**Four-term cutoffs 27–34 (closed at exact density `2/5`, computer-assisted + 5-kernel Lean).** For each $27\le D\le34$, the exact interval density is **$\beta_4(D)=2/5$** with sharp all-length upper bound $5 f_{4,D}(n)\le 2n+32$, closing the earlier $1/135$ bracket $[2/5, 11/27]$. The period-35 word `11101101010010100000101000100110000` (14 occupied sites in 35, first forbidden step 35) supplies the matching lower bound, and dual Rust+Go verification (`12,892` checkpoints, `2,364,977,034` visits, native Lean `ReplayBlocks27.lean`, 5-kernel `Cutoff27Plateau.lean`) closes the upper bound and sharp intercept 32. Next open four-term cutoff is $D=35$ (period-55 lower witness $21/55$ through $D=54$). [Exact closure and Lean proof](lab/cutoff27-34/README.md) · [Period-35 witness](lab/cutoff27-period35/README.md)

**Four-term cutoff 22 (computer-assisted).** In an interval of length $n$, forbidding four-term progressions of common difference at most 22 gives $39f_{4,22}(n)\le16n+236$. A 32-site word of period 78 supplies the matching lower density $16/39$. Twenty occupied sites in an interval of length 34 make the intercept sharp. [Certificate and independent reader](lab/cutoff22-future/README.md) · [Periodic construction](lab/cutoff22-lower/README.md)

**Attack 18 · Finite exclusions (computer-assisted).** Any progression-free 44-set in [212] must have at most 19 unordered pairs of distinct points at each sum. Any progression-free 65-set in [365] must meet the 64-point ternary seed in at most 48 points. The [C++](lab/attack18/halves-14.txt) and [Rust](lab/attack18/halves-14-rust-replay.txt) searches agree through 14 deletions. The separate C++ [endpoint charge search](https://github.com/0thernes/erdos-142-frontier-dossier/tree/bf25d5e9db0012b72dc66ac0d3280ca39b691421/lab/ternary365) excludes 15 deletions. A candidate must omit at least 16 seed points and add at least 17 others. Both existence questions remain open here. [Searches and replay](lab/attack18/README.md) · [Paper](lab/attack18/Attack18.pdf)

**Earlier seven-deletion census in [365] (computer-assisted).** The six-digit ternary construction with digits zero and one, translated by one, gives a three-term-progression-free set $T$ of size 64 in $[365]$. Two independent searches exhausted 704,494,193 ways to delete up to seven sites from $T$. Every one of the 4,893,284 complete 65-site candidates contained a progression. Thus a progression-free set of size 65 must share at most 56 sites with $T$. The twelve-deletion result above strengthens this bound. [Neighborhood search and reproduction](lab/szekeres365-neighborhood/README.md)

**Joint defect profiles · 12 December 2026.** On one set containing arbitrarily late power intervals the defect exponents converge for all fixed progression lengths. A separate argument gives one index from 3 to 4096 with persistent ratio decay on neighborhoods whose centers have upper double logarithmic density at least 7/26611. Lean checks the integer reductions. The density conclusion is derived and unrefereed. Erdős #142 remains open. [Paper](lab/power_profiles/Profiles.pdf) · [Proofs and checks](lab/power_profiles/README.md) · [Evidence audit for items 8–28](lab/power_profiles/ROADMAP.md)

**Adjacent ratios (derived).** The published Kelley–Meka and O’Bryant bounds give one fixed $3\le j\le4096$ and $d>0$ for which $r_j(n)/r_{j+1}(n)\le\exp(-d(\log n)^{1/12})$ throughout $[Y^{1/H},Y]$ for every fixed integer $H\ge2$ and arbitrarily large $Y$. The same good set has upper natural and upper logarithmic densities one. This strengthens the [earlier counting bound](lab/fixed_index_density/README.md). With Raghavan’s preprint the index range shrinks to $3$–$64$. Neither argument identifies the index or proves an all-length limit. [Proof and inputs](lab/adjacent_windows/README.md) · [Power intervals in Lean](lab/adjacent_windows/Windows.lean)

### The second Sherali–Adams relaxation

**Three-term step budgets · proof-checked.** For the second Sherali–Adams relaxation, one fixed set of steps meets a budget at every cutoff and attains the limiting density $6/13$ if and only if the budget tends to infinity. A bounded subsequence fails even with adaptive choices. [Proof and replay](lab/sa2_step_budget/README.md) · [Paper](lab/sa2_step_budget/StepBudget.pdf) · [Roadmap audit](lab/sa2_step_budget/Roadmap.md)

For at most $m$ step sizes through $N$, the normalized optimum on $[0,N]$ is at least

$$
\frac6{13}+\frac{1}{1300000((4m+4)100^m)^2}.
$$

[Standalone Lean 4](lab/sa2_step_budget/StepBudget.lean) proves the adaptive obstruction and both directions of the threshold for triples. The general integer extremum remains open.

For fixed $k\ge3$, the [round-two argument](lab/sa2_sparse_steps/README.md) gives

$$
\lim_{N\to\infty}\frac{\mathrm{SA}_2(H_k(N))}{N}
=\frac{(k-1)(k^2-3k+3)}{k^3-3k^2+5k-2}.
$$

The earlier [interval theorem for seven](https://github.com/0thernes/erdos-142-atlas/blob/b215cebcffe5a131b517e2074b07e4afdce244b9/lean/SA2PrimeResonanceClosure.lean) establishes $186/229$ independently of the cyclic computation. The [paper](lab/sa2_sparse_steps/IntervalRate.pdf) shows that steps with prime factors at most $4k^4$ suffice. For any prescribed budget tending to infinity, a single suitable infinite step set eventually stays under that budget while preserving the limit. All translates of each selected step are retained.

**Evidence.** The general interval and sparsity arguments are paper-only. The [grid reduction](lab/sa2_sparse_steps/Grid.lean) and [rate arithmetic](lab/sa2_sparse_steps/Rate.lean) are proof-checked under their stated hypotheses. The [finite replay](lab/sa2_sparse_steps/verify.py) verified 99 lengths and rejected 83 altered weights. The true asymptotic for $r_k(N)$ remains open.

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
- The sixth-root scale is unresolved here for 4 ≤ k ≤ 64. It is impossible for k ≥ 65 by the Rankin construction, even allowing the log-log loss. See [P9](lab/p9/HigherLengths.md).

[Roadmap 24 · P9](lab/p9/README.md) gives a [paper-only derivation](lab/p9/P9.pdf) of the three-term coefficient $2^{-22}$ for $n\ge16$ at Raghavan's scale. Lean checks the finite counterexample to the literal wording of v3 Theorem 4.9 and selected numerical inequalities. The analytic repair uses balanced differences and awaits independent review. [Higher lengths](lab/p9/HigherLengths.md) separates the OpenAI paper and Lean statements and explains the obstruction at $k=65$.

### Reducible sets on the two-dimensional torus

[Reducible sets on the torus](lab/torus7/README.md) · The [preprint](lab/torus7/Torus.pdf) proves $M(7,2)=19$ with a pure-kernel Lean 4.35.0 proof (`[propext, Classical.choice, Quot.sound]`, zero `bv_decide`). Two exhaustive C++ searches exclude the fibre sizes $(18,19,19)$. The earlier bound was $163/441$. The [three-fibre exclusion](https://github.com/0thernes/erdos-142-frontier-dossier/tree/83f49ef9086e2f248847ad813bf66282c1318aea/lab/torus55) improves it to $M(21,2)\le162$ and $v_2\le18/49$. The area argument is on paper. [Audit of roadmap angles 8–28](lab/torus7/Roadmap.md).

[Elsholtz and Roth, §7](https://arxiv.org/pdf/2611.40206v1#page=26) ask for the greatest possible area and give an upper bound of $2/5$. A translate of the 21-torsion grid has nine fibres indexed by the affine plane of order three. If a fibre has 19 points, the other eight form four pairs of total size at most 36 each. Without a full fibre the total is at most 162. Averaging the resulting bound over all translates gives the stated area estimate.

The [rigidity proof](lab/torus7/Rigidity.lean) assumes the finite size restrictions. At 163 there is either one full fibre with eight of size 18, or two full fibres and a collinear fibre of size 17 with the other six of size 18. Both patterns require a line of sizes $(19,18,18)$. Ruling out that line would imply $v_2\le162/441$. The exact area and the asymptotic equivalent of $r_3(N)$ remain open here.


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
for an explicit `F_k`. No composition of three limits has been established. For the density `r_k(N)/N` the two orders in `k,N` give 0 and 1. Grok R54 flagged the framing, and the [diagonal analysis](seats/astra-diagonal-limits.md) gives a proof and a single growing-length schedule with every density as a subsequential limit. The known partial result is the **scale comparison**:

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

**SP-34 · A numerical gain at five thirds (proof-checked).** If k ≥ 3 and 5 N ≤ 3 X, then 133 rₖ(N) ≤ 132 rₖ(X). The [paper](lab/five_thirds/Envelope.pdf) proves that linear interpolation preserves subadditivity and the two-block inequality. The [Lean proof](lab/five_thirds/Envelope.lean) verifies the comparison at every scale using [29 weighted inequalities](lab/five_thirds/README.md).

**SP-34 · Uniform doubling at every scale (12 December 2026, proof-checked).** The [paper](lab/uniform_doubling/Doubling.pdf) answers the fixed dilation question E142-G-0601. For k ≥ 3 and 777 N ≤ 391 X, the exact inequality is 15 rₖ(N) ≤ 14 rₖ(X). At X = 2N the factors for k ≥ 4, 5 and 7 improve to 6/5, 10/7 and 18/11 respectively. An optimizer at a jump must use the final position. Counting its lifted digits in the last incomplete block removes the rounding loss. [Lean proof](lab/uniform_doubling/Doubling.lean) · [Checks and provenance](lab/uniform_doubling/README.md). The [parallel interval argument](lab/interval_growth/README.md) gives a stronger general factor of 160/137 at doubling. The optimal factor, ratio convergence and the unrestricted asymptotic formula remain open here.

**Attack 25 · D2 and P3 (11 December 2026, derived).** For triples the ratio `β₃(2D)/β₃(D)` has minimum 2/3 over all positive cutoffs. The same minimum holds at `3D+2`. Equality at D = 2 establishes finite sharpness. The [updated table](lab/exceptional_cutoffs/ratios.tsv) supersedes the older enclosures at D = 26–32 and uses the collective plateau certificates through 84.

For fixed k, let `M` be the largest `log(δ(L_D)/βₖ(D))` per dyadic shell. Across any H consecutive shells the [paper](lab/exceptional_cutoffs/cutoffs.pdf) bounds the sum of `M/log(2/M)` by `Oₖ(H^α)`, with the zero term interpreted by continuity. If D2 fails, the upper natural density of starts with doubling ratio at most q must tend to at least 1/2 as q approaches one from below. Scalar examples explain why the existing logarithmic bounds still permit persistent dips. [Formal scope and reproduction](lab/exceptional_cutoffs/README.md) · D05 and D08 remain open.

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

- **Fekete obstruction (paper-only).** Fekete gives the limit of `r_k(n)/n` as its infimum. A [separate concave example](lab/angle28/Doubling.pdf) has density tending to zero and full doubling, but the logarithmic deficit divided by `√log n` has two different subsequential limits. See Q2 in [HYPOTHESES.md](HYPOTHESES.md).
- **Opposite regime (reported/derived).** If `N` is bounded in terms of `k`, `r_k(N)` is exactly computable, but the formula fractures into arithmetic casework (mod 2, mod 6, …) rather than staying smooth. Both independent models on that page found this. It is not progress on #142, but the one regime with an exact answer is arithmetically messy — a cautionary data point. See Q3.
- **Szekeres 1936 (reported).** A conjectured formula for this problem was disproven six years later; nobody has proposed a candidate formula in print since. This is the historical warning behind T5.
- **5/41 (reported, GR188).** In their September 5, 2023 preprint, Bloom and Sisask prove exponent $1/9$ in Theorem 1. On the same page they report that a more elaborate argument gives $5/41$ and refer to their discussion after Lemma 6. The note presents the proof of the $1/9$ estimate. [Bloom and Sisask, version 1, p. 1](https://arxiv.org/pdf/2309.02353v1#page=1)

The 59-block Google AI Search transcript supplies the analogies audited in `google-ai-search/FIDELITY.md`. Three proposals remain leads: variational optimization of the construction constant, a digit-weight search, and a combination of Lasserre, window and shell constraints. For the leading Behrend objective, rounding the dimension to a nearest integer costs $O(1/\sqrt{\log N})$ in the exponent. This excludes a persistent oscillation caused by that rounding mechanism. Oscillations due to other terms or in $r_3(N)$ itself remain open. GR97–98 give the calculation. Lean checks the loss identity and a uniform bound for every real offset of at most one half in absolute value. [Transcript leads](google-ai-search/IDEAS.md) · [Rounding proof](grok-dossier/lean-ci/proofs/BehrendRounding.lean)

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

Raff and Zeilberger’s printed table ends at D=17 for triples, D=8 for four terms, D=5 for five terms, and D=5 for six terms (`β_6(5) = 22/30 = 11/15`, printed on p. 2). Their four-term entries at 7 and 8 already equal 6/11. The consecutive exact cutoffs now reach **D=84** for three terms, **D=34** for four terms, **D=24** for five terms and **D=11** for six terms. The extensions contribute 67 + 26 + 19 + 6 = **118 exact entries** relative to the printed table. The earlier count of 117 stopped at six-term cutoff 10. [Angle 17](lab/dflow17/README.md) added cutoff 11 with density 58/89. A plateau contributes an entry for each cutoff. The proof and Roth-escape separation at `k=6, D=5` concern an entry already in the table. The period-19 construction extends the published triple value to 18. At 19 the drop from 6/19 to 8/27 is 10/513, exactly 295/9 times the earlier drop of 2/3363. The C++ replay checks 19,925,242 upper inequalities, and the same period-27 word works through cutoff 26. Of the 256 subsets of steps 1 through 8, exactly 54 force density 4/9, including 13 inclusion-minimal families. [Printed table, page 2](https://arxiv.org/pdf/0907.2831#page=2) · [Upper replay](lab/neon_plateau_replay/README.md) · [Frontier addendum](papers/suite/FRONTIER-ADDENDUM.md)

### 3.3 The 56/177 example

At `k=3, D=12`, `β=56/177≈0.316384`. The certificate graph has **96,847 states** and **140,840 allowed transitions**. The optimal periodic word has **177 positions**, 56 occupied. The first newly allowed progression has step 13; there are 10 step-13 starts; six occupied runs of length 3 and two of length 4; at least **8 deletions** repair the word to `48/177`. Reoptimizing at cutoff 13 gives `6/19≈0.315789`; the difference is `2/3363≈0.000595`. A tiny change in value requires a change of periodic structure (177 → 19). The tight graph has a unique directed cycle up to rotation; the period-19 word first fails at step 19.

**Cutoffs 19 through 26.** The Python runs at [19](lab/out/beta3_D19.json) and [20](lab/out/beta3_D20.json) exhausted memory. The Neon4 Rust computation and independent C++ replay give $\beta_3(D)=8/27$ throughout this range (B052). A periodic word by itself supplies only a lower bound. The [Lean proof](lean/Cutoff19Rigidity.lean) obtains the upper bound from 32,269 positive-score states. It also shows that $27|A|\le 8n+104$ is sharp, with equality precisely at $n=27q+14$ for the unique labelled set that occupies residues $0,1,3,4,9,10,12,13$ modulo 27 on $[0,n)$. See the [proof and replay guide](lab/neon_plateau_replay/README.md) for the 2005 construction and the distinction between the two certificates.

**One more site.** For three-term progressions, fix any set $S$ of forbidden positive steps containing $1,\ldots,19$. Write $f_S(n)$ for the maximum number of occupied sites. The [second score theorem](papers/cutoff19-rigidity/SecondLayer.pdf) gives $27f_S(n)\le8n+96$ whenever $n\not\equiv14\pmod{27}$. The gap between 96 and 104 follows from the four possible terminal patterns at score at least 96. Removing a forced block of 27 sites preserves the score and reduces the classification to shorter intervals.

At length $27q+15$ the maximum is $8(q+1)$ exactly when $S$ contains no $27t$ with $1\le2t\le q$ and $t$ integral. When that size survives, the [Lean enumeration](lean/Cutoff19LayerFull.lean) gives four maximizers for $q=0,1$. For $q\ge2$ there are three persistent words and up to $q$ further words, each obtained by stretching one internal gap. The [step spectrum](lean/Cutoff19LayerSpectrum.lean) determines whether all, just the central one, or none of these further words survive. With ordinary cutoffs 19 through 22 the count is $q+3$. With cutoffs 23 through 26 it is three.

For example, on 96 sites there are six maximizers of size 32 when $S=\{1,\ldots,19\}$. Adding just step 40 preserves all six. Adding just step 41 leaves four, and adding just step 32 leaves three. Adding step 27 lowers the maximum itself. The [SAT replay](lab/neon_plateau_replay/check_second_layer.py) checks these finite examples independently. The classification leaves open the new optimum after a drop in general, and it does not determine the asymptotic growth of $r_3(n)$.

**Cutoff 27 is exact (2026-12-01).** `β₃(27)=2/7`, not merely `2/7 ≤ β ≤ 384/1321`. The proof is a strict-prefix weight argument: give each 1 weight 5 and each 0 weight −2; every legal word on steps 1..27 has `7|w|₁ − 2|w| ≤ 30`, and the period-28 word with occupied residues `{0,1,3,4,9,10,12,13}` attains equality and density 2/7. The level enumeration has 79,685 words and dies at length 63; the independent C++ checker agrees. The two maximizing period-28 orbits are `0000000000000011011000011011` and `0000010001100010000010100101`; multiplication by 23 mod 28 relates them, and every maximizing shift-invariant measure is a convex combination of their uniform measures. Priority of the cutoff value and the orbit classification is unverified. This closes the D=27 rung; it does not measure the decay. [`lab/astra_cyclic27`](lab/astra_cyclic27/README.md)

[Angle 17](lab/dflow17/README.md) closes the six-term cutoff at $D=11$ with density $58/89$. A single period-89 orbit attains it. At $D=12$ the upper bound is $154/237$. For three, four and five terms the original intervals remain open, with improving periods excluded through 105, 73 and 55 respectively. The finite searches are computer-assisted. Lean verifies the construction and the reduction to the explicit finite check. [Paper](lab/dflow17/cutoff89.pdf) · [Code and transcripts](lab/dflow17/README.md)

**The exact ladder reaches 84 for three terms, 34 for four terms, 24 for five terms and 11 for six terms (11 December 2026).** For three terms, cutoff 28 has density 8/29, cutoffs 29–36 have density 10/37, cutoffs 37–38 have density 10/39, cutoffs 39–51 have density 3/13 ($13f_{3,39}(n)\le3n+85$, 11,503,082 transition inequalities), cutoffs 52–64 have exact density 14/65 ($65f_{3,D}(n)\le14n+466$, `Cutoff52Plateau.lean`), **cutoffs 65–68 have exact density 14/69** ($69f_{3,D}(n)\le14n+530$, `Cutoff65Plateau.lean`), and **cutoffs 69–84 have exact density 1/5** ($5f_{3,D}(n)\le n+39$, `Cutoff69Plateau.lean`; tri-verified C++20/OpenMP/BMI2 ASM + Safe Rust + Zig `ReleaseSafe`; next open cutoff $D=85$). For four terms, **cutoffs 27–34 have exact density 2/5** ($5f_{4,D}(n)\le2n+32$, dual Rust+Go 12,892 checkpoints / 2,364,977,034 raw 81-bit visits + native Lean `ReplayBlocks27.lean` + 5-kernel `Cutoff27Plateau.lean`; next open cutoff $D=35$, period-55 lower witness $21/55$ through $D=54$). For five terms, cutoffs 7–24 equal 16/25 and the interval at 25–26 is $[5/9,11/19]$ (AG21B8). For six terms, **$\beta_6(5)=11/15$, $\beta_6(6)=5/7$, $\beta_6(7)=28/41$, $\beta_6(8)=277/412$** (minimal period $\ge 412$ via `CutoffFrontierExt.lean`), **$\beta_6(9)=75/112$, $\beta_6(10)=17/26$** and [**$\beta_6(11)=58/89$**](lab/dflow17/README.md). Earlier results include a constructive all-period cyclic ceiling $\sup_{P\ge 8}\operatorname{cap}_6(\mathbb{Z}_P)/P \le 2/3$ in `RothEscapeCascade.lean`, `K6RothEscape.lean`, `GeneralCompression.lean`, `HigherCutoffsFrontier.lean`, and 4-language ASM/C++20/Safe Rust/Zig verification. Companion v0.18.0 5-kernel closures resolve **all 11/11 order-64 abelian optima in Lean** (`Order64AbelianComplete.lean` + 345/345 LRAT), infinite non-abelian $D_{2n}/Q_{4n}/E_d^\pm$ and complete order-16/32 atlases ($Q_{32}=8<9\le\alpha_3(A)$), sub-$N^{4/5}$ prime-base saturation $s_5(43^t)\le 20^t$ + super-$\sqrt{N}$ $s_k(N)/\sqrt{N}\to\infty$, and the general $k$-AP Erdős–Selfridge Potential Theorem. Global priority is unverified. [Cutoffs 52–64](lab/cutoff52-64/README.md) · [Cutoffs 65–84 Lean](lean/Cutoff69Plateau.lean) · [Cutoffs 27–34](lab/cutoff27-34/README.md) · [Cutoffs 5-term 25–26](lab/cutoff5-25/README.md) · [Six-term frontier](lab/zig_dflow_frontier/README.md) · [Frontier-chain lab](lab/neon_frontier_chain/README.md)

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
2. **Observed graph sizes.** The full-history graph has 7,207,773 states at D=18 and 14,273,328 at D=19. Strict-prefix enumeration uses a different state space. Its counts measure the cost of that method and cannot be substituted for I₃(2D). [Full graph at 19](lab/neon_plateau_replay/README.md) · [Strict-prefix certificate at 39](lab/astra_prefix_crosscheck/cutoff39.md)
3. **The D-flow decay is locked to the N-flow**: the sandwich gives `|log(1/β_k(D)) − G_k(L_D)| ≤ log(k/(k−1))` — an additive constant. So the D-flow cannot independently reveal the exponent; its independent value is the **certificate structure** (periods, unique cycles, exceptional cutoffs), not the decay rate. The small-D power-law fit (slope ≈ 0.34, R² ≈ 0.87) is the pre-asymptotic shape of `G_3` at `N ≈ 2D ≤ 32`, nothing more.
4. **Slow variation.** The doubling ratios β₃(2D)/β₃(D) are exact through D=42. The ratio falls from 81/104 at D=25 to 189/260 at D=26. At D=42 it is 13/15, followed by a drop of at least 1/30. Each ratio at D=43–45 lies in [17/21, 5/6]. Finite ratios do not decide whether the limit equals one. [Calculation, enclosures and proof](seats/astra-cutoff-doubling.md)

**Finite interval verification.** For the ordinary interval, r₃(N) is 17 at N = 51–53, 18 at 54–57 and 19 at 58–59. An independent [Lean proof by minimum diameter](lab/angle23/README.md) checks these known values from scratch. The finite counts give no asymptotic equivalent.

The atlas recomputed total counts I₃(N) through N=60. Totals through 80 and maximum-set counts through 140 were already public. At N=58 the three highest coefficients are 34,226, 187 and 2, giving 187² < 34,226 × 2. The failures at 58, 59, 63, 64 and 65 can all be read from Cariboni’s published triangle. Beyond that triangle, at N=74 the coefficients 79,166, 278 and 1 violate the same inequality by 1,882. The top three coefficients have been tabulated through N=92. Two independent programs agree throughout 70–86. The final six rows have one deposited implementation. These restricted counts leave open whether log-concavity fails infinitely often. [Published totals](https://oeis.org/A051013) · [Maximum-set counts](https://oeis.org/A262347) · [Size-refined triangle](https://oeis.org/A334187) · [Methods and checks](docs/research/SCIENTIFIC_REVIEW.md#a-failure-of-log-concavity-beyond-the-published-triangle)

### 3.6 The Roth escape: the D-flow is a local shadow (added 2026-11-30)

A cutoff extremizer may admit larger steps. For cyclic comparisons the atlas forbids each nonzero step, including a half-turn at even period. MCode’s deposited outputs contain 52 numeric values among the 58 periods 3–60. Periods 53, 55–59 and the extra attempt at 177 have null entries. Other computations and OEIS give values for some of these cases. [Cyclic output](mcode-lab/results/roth_caps_cache.json) · [Coverage check](lab/atlas_review_20261130/verify_cyclic_coverage.py) · [OEIS A304884](https://oeis.org/A304884)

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

For p > 13, a fully progression-free residue set lifts periodically to an integer set avoiding each step 1 through 13. Its density therefore cannot exceed β₃(13)=6/19. At p=13 exhaustive enumeration gives 4/13 < 6/19. The cyclically admissible six-site witness at p=19 attains 6/19, so the maximum over **all** p ≥ 13 follows even with gaps in the cyclic sweep. [Two boundary witnesses and exhaustion at 13](lab/atlas_review_20261130/verify_cyclic_coverage.py) · [Cutoff-13 upper certificate](erdos142-codex-computation/certificates.json)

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

**SP-46 · proof-checked.** A single infinite 3-AP-free set can preserve any legal finite prefix and attain every normalized cluster value in $[0,1]$ along each member of a prescribed countable family of unbounded length sets. The earlier uniform construction attains liminf exactly $1/4$. The [strict quarter theorem](lab/strict_quarter/README.md) gives a different set with $(q+1)r_3(N)\le4q A(N)$ for one integer $q>0$ and all $N$, without a doubling hypothesis. The optimal liminf and Erdős #142 remain open. [Paper](lab/prefix_profiles/Prefixes.pdf) · [Source and replay](lab/prefix_profiles/README.md)

For any target sequence in the unit interval one can select increasing permitted lengths at which the normalized counts follow those targets within $2/(i+1)$. The length sets are fixed before the infinite set. The proof charges each crossing triple to one translation. The uniform construction instead controls how much of an extremal block remains unseen. See the [companion dossier](https://github.com/0thernes/erdos-142-frontier-dossier/tree/main/lab/prefix_profiles).

### 4.1 The sequence

| Year | Bound | Method |
|---|---|---|
| 1953 | `O(N/log log N)` | Roth density increment |
| 2011 | `O(N(log log N)^6/log N)` | Sanders (the paper prints exponent 5; a calculation error in that paper, [B006R](BOUND_ZOO.csv)) |
| 2016 | `O(N(log log N)^4/log N)` | Bloom, quantitative improvement for Roth's theorem ([B051](BOUND_ZOO.csv)) |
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

**SP-35 · proof-checked.** For some fixed $3\le k\le4096$, the additive gap $r_{k+1}(N)-r_k(N)$ tends to infinity as $N\to\infty$. The [original deduction](lab/adjacent_persistence/Gaps.pdf) uses two external estimates. The [joint Lean proof](https://github.com/0thernes/erdos-142-frontier-dossier/blob/6958c638ed21d557625695d7704b870787885a2b/lab/persistent_gap_km/Complete.lean#L11-L27) discharges both. Its [axiom audit](https://github.com/0thernes/erdos-142-frontier-dossier/blob/6958c638ed21d557625695d7704b870787885a2b/lab/persistent_gap_km/verification.txt) records only the three standard Lean axioms for both final theorems. The proof does not identify the index or establish that $r_k(N)/r_{k+1}(N)$ tends to zero. The case $k=3$ and Erdős #142 remain open. [Original sources and replay](lab/adjacent_persistence/README.md)

**Correction to IU-G-017 in Opus note 26b.** For $N\ge 2L-1$ the buffered construction of SP-06 and subadditivity give $r_{k+1}(N)-r_k(N)\ge r_{k+1}(L)-r_k(2L-1)$. The cost controls every burst of increments over that terminal interval. A finite chain forces an unbounded surplus at a recurrent index. This answers the existential question in note 91, SP-35. See [the earlier ratio windows](lab/adjacent_windows/README.md) and [the Dossier](https://github.com/0thernes/erdos-142-frontier-dossier/tree/main/lab/adjacent_persistence).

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
| [555tery on Deldor14’s two-state construction](lab/behrend_issue6_exact/README.md), reported | < 2.5053671906 | < 2.085855008 |
| [Same witness with signed curvature](lab/one_sided/README.md), conditional | < 2.505367111909 | < 2.085854941663 |
| Lower bound on c_3 | — | ≥ ? |

The constant is not known to be optimal. The EHPS torus building block has area approaching 7/24; the finite search is not the asymptotic. The "constant problem" is a separate, tractable research lane. *Update 2026-12-01:* Elsholtz and Roth (arXiv:2611.40206v1, submitted 30 November 2026, unrefereed, not replayed here) build a tower of reducible sets with $(\operatorname{vol}T_d)^{1/d}\to r_\infty\in[0.55499308,0.55499309]$. This gives the base-2 constant $C=2\sqrt{\log_2 r_\infty^{-2}}<2.60685$ and the natural-log constant $C\sqrt{\ln 2}<2.17035$. Their two-dimensional set of area about $0.294313>7/24$ already gives $C\sqrt{\ln2}<2.21189$, below 555tery's $2.219010$. The Elsholtz–Roth values are labeled `reported`; See the issue 6 comparison for later constructions and their verification scopes.

### 5.3 The staircase tests

[12 December 2026 · Five terms and density stability](lab/scale_stability/README.md). Fixing a common label count lets us retain three fifths of the digit alphabet. [Five.five_bound](lab/scale_stability/Bound.lean) proves the finite inequality including the count. The [optimization](lab/scale_stability/FiveTerms.pdf) reduces the leading binary coefficient to 5.419597 with the exponent still 1/3. [Stability.slow_iff_stable](lab/scale_stability/Equivalence.lean) gives an equivalent distribution test for slow variation and a quantitative converse via initial intervals. Pointwise decay remains open. [Roadmap 8–28 review](lab/scale_stability/audit.md).

[Roadmap 11 · 11 December 2026](lab/p11_staircase/README.md) compares 182 explicit construction bounds with 686 finite optima computed using two SAT solvers. With one coefficient per k, held-out relative RMS error is 1.19% on the constructed bounds and 17.58% on finite optima. A linear function of log N scores 12.41% on the latter. Pooling a single coefficient per step is a stronger hypothesis than O-C1. Neither fit decides the extremal asymptotic.

The [digit-lift paper](lab/p11_staircase/paper.pdf) obtains a five-term binary loss coefficient of 6(log₂(12/7))^(1/3) ≈ 5.517446 against O’Bryant’s 6. Hunter previously announced a constant saving. The new comparison claims no priority. Lean checks the finite five-term exclusion and a four-term obstruction. The counts and limits are derived in prose.

### 5.4 The nilmanifold tower: a first finite rung (2026-12-01)

The atlas's informal obstruction tower (Fourier → Bohr → Heisenberg → k-step nilmanifold) had never been tested. MCode COMB-041 reports 32 of 64 at modulus four for right-power progressions. An independent parity exhaustion verifies the optimum. The equally large abelian group has known maximum 36. Their density difference is exactly 1/16. At odd modulus, a change of the central coordinate identifies the two progression hypergraphs. The SU(2) numerical checks performed by libirrep are separate from both the finite maximum and the algebraic identity. [Matched controls](lab/astra_heisenberg/README.md) · [Published abelian value](https://doi.org/10.1007/s10623-020-00769-0)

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

- **Log-concavity fails.** At `N=58`, `c17=34,226`, `c18=187`, `c19=2`, so `c18²=34,969 < c17c19=68,452`; at `N=59`, `250,000 < 340,448`. Two implementations agree (Neon's Rust and Astra's C++); universal log-concavity of the 3-AP-free independence polynomial is refuted. Unimodality is not decided. [Replay](lab/astra_entropy_tail/README.md)

### 7.3 The quantifier gap

`log I_k(N) = (1+o(1)) r_k(N)` at almost every log scale does not give an all-N formula; the exceptional lengths can be infinite. The Pollard–Codex log-density-one result and the Morris–Ortega–Rué all-N Θ result are different strengths. The #142 formula needs the all-N (or all-large-N) relative error.

### 7.4 Random samples and the effective interval length (11 December 2026)

**SP-42, status refuted in the working proof.** For $k=3$, set $p=n^{-c}$ with $0<c<1/2$. The prediction $r_3([n]_p)\sim p r_3(n)$ fails along deterministic windows of lengths. For every fixed threshold, the ratio exceeds it on a set of upper logarithmic density at least $2c$ almost surely. This uses the Bloom–Sisask estimate (S10). The stronger rate using Raghavan (S09) is separate and conditional.

**Derived, unrefereed.** Let $\rho_k(v)=r_k(v)/v$ and $m=\max(1,\lfloor np^{k-1}\rfloor)$. For fixed $k\ge3$ and $np\to\infty$, the maximum and the base-two logarithm of the count of progression-free subsets of the random sample are both of order $pn\rho_k(m)$ with high probability. Residues modulo $2m$ give the lower estimate. A weighted iteration of Campos–Samotij gives the upper estimate. At $p=1$ the order estimate recovers Morris–Ortega–Rué (S25).

**SP-43 and E1 remain open.** The draft also proves a ratio-one result on typical lengths under slower thinning, building on Pollard and OpenAI Codex (S26), and quantifies [Yang’s bounded-degree reduction, Proposition 5.3](https://tianchi-yang.github.io/papers/counting-sets-without-arithmetic-progressions.pdf). The unrestricted equivalent for $r_k(n)$ is still unknown. [Working paper](lab/entropy_transfer/random-hosts.pdf) · [Theorems, tests and Lean scope](lab/entropy_transfer/README.md) · [Source audit and related rounding result](seats/codex-sp42.md)

### 7.5 How much does a degree cap cost? (11 December 2026)

**SP-43 · paper-only.** Let $M_n(D)$ be the largest base-two log count of progression-free subsets in any induced host inside $[n]$ where each point lies in at most $D$ progressions. The [companion paper, Theorem 1](lab/entropy_transfer/degree-transfer.pdf) sharpens the power in §7.4’s working paper from $-1/k+\varepsilon$ to $-1/(k-1)+\varepsilon$ in the error relative to $r_k(n)$. It builds on the qualitative reduction in Yang’s Proposition 5.3 (S58).

$$
0\le\log_2 I_k([n])-M_n(D)\ll_{k,\varepsilon} r_k(n)D^{-1/(k-1)+\varepsilon}.
$$

**Remaining question.** Must every set of size at least $(1+\eta)r_k(n)$ span a diverging number of progressions per point for each fixed $\eta>0$? Theorem 2 and Corollary 3 identify this condition with sharp random maxima and sharp random log counts at every fixed retention probability. It would imply sharp deterministic counting. The converse from deterministic counting alone is unproved.

A separate necessary test for triples optimizes $|B|-\log_2(8/7)e(B)$ over hosts of maximum degree at most five. A positive fractional excess over $r_3(n)$ along unbounded lengths would refute SP-43. No such sequence is established. [Finite proof and checks](lab/entropy_transfer/README.md#sp-43-and-degree-caps) · [Lean charge lemma](lab/entropy_transfer/Peeling.lean)

### 7.6 Sharp counting correction from vertex deletions (11 December 2026)

**Proof-checked · item 26, SP-43.** Let $m$ be the number of edges in a $k$-uniform hypergraph and $t$ the fewest vertices whose deletion leaves the surviving edges pairwise disjoint. Deleting a vertex discards all incident edges. For independent sampling at rational probability $0<q<1$, write $A=1-q^k$. Then $2t\le m$ and

$$
\Pr(\text{no edge survives})\ge A^{m-2t}\big(A^2+q^{2k-1}(1-q)\big)^t.
$$

Equality holds exactly for vertex-disjoint components consisting of single edges or two edges meeting in one vertex, with isolated vertices allowed. The first $k$ nonnegative integers together with their multiples by $2k$ attain the correction for every $k\ge3$. For triples the factor over the product estimate is $(50/49)^t$. The five integers 0, 1, 2, 6 and 12 have exactly 25 independent subsets.

The theorem sharpens a finite test in §7.5. It does not supply a sequence of hosts refuting sharp counting. [Paper](lab/entropy_stability/sharp-avoidance.pdf) · [Standalone Lean proof](lab/entropy_stability/SharpAvoidance.lean) · [Replay and scope](lab/entropy_stability/README.md)

### 7.7 When saving a progression loses independent sets (12 December 2026)

**Proof-checked · item 26, SP-43.** For a triple host $B$ the corrected lower bound is $\Psi(B)=2^{|B|}(7/8)^m(50/49)^t$ with $t$ as in §7.6. Its maximizers have maximum degree at most five. Replacing at most six points while preserving size and saving at least one edge always increases the score. Seven is sharp even on two hosts where the bound is exact.

The true count can already fall after one replacement. Swap 10 for 9 in $\{1,2,3,4,6,7,8,10\}$. The progression count falls from nine to eight and the score rises, yet the number of independent subsets falls from 125 to 124. Both hosts have independence number five. The number of maximum sets falls from seven to four.

Using $d=r_3(n)$ progression-free block labels and spacing 19 in $[19n]$ gives count ratio $(125/124)^d$ and maximum-set ratio $(7/4)^d$. The inequality $19d\ge r_3(19n)$ puts the logarithmic loss on the extremal scale. This disproves the proposed local comparison for actual counts. Both the sharp interval count and Erdős #142 remain open.

[Paper](lab/entropy_exchange/exchange.pdf) · [Lean proof](lab/entropy_exchange/ExchangeBounds.lean) · [Proof scope and search](lab/entropy_exchange/README.md) · [Items 8–28 audit](lab/partition_law/coverage.md)

---

### Cap-set capacity, frontier 4a (11 December 2026)

**Computer-assisted, conditional on Lu’s filling inputs.** The [32-step construction](lab/capacity32/README.md) gives a candidate $\Lambda > 2.22965686417$ for the exponential growth of caps in $\mathbb F_3^n$. The two score tests force incompatible totals of 64 against 63 and 98 against 99. The [paper](lab/capacity32/paper.pdf) derives the spectral transfer and the [integer verifier](lab/capacity32/verify_walk.py) starts at 2. The improvement over the decimal in S81 is 0.00000725827. The result depends on S62, especially Lemma 5.1 and Proposition 5.2. See C32B1 and C32F1. Priority is unverified and the interval problem remains open.

### Strict capacity for reducible sets

**Proof-checked, 12 December 2026.** For a nontrivial finite abelian group $H$ with injective doubling, let $\rho(H)$ be the supremum of the progression-free rates on its powers. Any non-midpoint reducible set of size $m$ in $H^d$, $d>0$, has $m^{1/d}<\rho(H)$. The reflection construction gives a reducible set of size $m^3+1$ in $H^{3d}$. Some actual progression-free power beats the original rate. The example over $\mathbb F_3$ rules out a universal square improvement. [Paper](lab/strict_cube/Cube.pdf) · [Lean proof and checks](lab/strict_cube/README.md) · [Question, Remark 7.4](https://arxiv.org/pdf/2611.40206v1#page=26). No new numerical cap-set record is inferred.

### Where the Behrend comparisons stand

See the [source-by-source comparison for issue 6](lab/tower_update/README.md) and entries TWR6B1 through TWR6B5. Deldor14 supplies the two-state displacement geometry. Danil Pokulevskii reports a parameter refinement with growth at least 0.58050963. The [rational checks](lab/tower_update/results.txt) verify the coefficient conversion to a base-two upper bound of 2.5053671906 for that input. The interval conclusion remains conditional on the spectral and geometric steps.

### Filling a missing fibre

For an abelian group of odd order $q>1$ let $M(d)$ be the largest size of a reducible set in its $d$th power. When $M(d)<q^a$ and $1≤a≤d$, the [projection theorem](lab/fibre_growth/Fibres.pdf) gives $M(d+2e)≥M(d)M(e)^2+M(d-a)$ for any $e≥1$. In particular, for any reducible input of size $m<q^a$ the [formal construction](lab/fibre_growth/Amplify.lean) gives $m^3+2^{d-a}$ points in triple dimension. The [same supplement](lab/fibre_growth/README.md) proves the strict upper comparison for the augmented cube and verifies the interval plateau and spacing for words of unrelated periods.

### Finite witnesses for exact cutoffs

A [finite proof](lab/finite_windows/Finite.pdf) now passes directly from near-saturation on sufficiently long prefixes to an exact periodic witness. The Lean theorems [limit_plateau and limit_spacing](lab/finite_windows/Finite.lean) allow different words at different lengths.

### Two-scale restriction on exact interval matches

**Proof-checked finite inequalities, 12 December 2026.** Write $s_D=r_k(2D+1)-(2D+1)\beta_k(D)$ and $q=\lfloor k/2\rfloor$. For $1\le D<E\le2D$,

$$
 (1+q(2D+1))s_D+s_E\ge\frac{\beta_k(E)}{k-1}.
$$

If $s_D=0$ then $\beta_k(E)=\beta_k(D)$ and $s_E>0$. The [paper](lab/period_transfer/PeriodTransfer.pdf) passes from the [finite periodic inequalities](lab/period_transfer/README.md) to the optimal density. For triples this window is the full comparison length. Slow variation and Erdős #142 remain open.

## 8. The saturation dual and the hitting set

### 8.1 Saturation

**Power lower bounds for every interval (item 20, proof-checked).** Let $m$ be the size of a maximal $k$-term progression-free subset of an interval of length $N$. A missing point completes a progression. Keeping track of its position gives the following integer inequalities.

| Range | Lean 4.35.0 theorem | Lower exponent for $s_k(N)$ |
| --- | --- | --- |
| $k\ge4$ | $N^{12}\le2^{55}m^{23}$ | $12/23$ |
| $k=5$ | $N^{10}\le3^{10}2^{24}m^{19}$ | $10/19$ |
| $k\ge6$ | $N^4\le3^4 2^9 m^7$ | $4/7$ |

The written entropy proof gives smaller constants (paper-only). These exponents leave gaps to the constructions. The exact finite tables and the question about the maximum $r_k(N)$ are unchanged. [Paper](lab/saturation_powers/Saturation.pdf) · [Lean proofs and replay](lab/saturation_powers/README.md) · [Companion dossier](https://github.com/0thernes/erdos-142-frontier-dossier/tree/main/lab/saturation_powers)

**Lemma (proof-checked).** Let $A\subseteq[1,N]$ contain no $k$-term arithmetic progression with positive common difference, where $k\ge3$. Suppose $A$ is **saturated**, meaning that adjoining any missing site creates such a progression. Write $s=|A|$. Then
$$
 (k-2)(N-s)\le k\binom{s}{2}.
$$
For every $x\notin A$, choose one progression $P_x$ in $A\cup\{x\}$ containing $x$. Its other $k-1$ sites supply $\binom{k-1}{2}$ occupied pairs. For a fixed occupied pair $u<v$ and two positions $i<j$ in the ordered progression, the step must be $(v-u)/(j-i)$, and the start is then fixed. If that progression occurs among the chosen witnesses, it has exactly one site outside $A$, which determines $x$. A pair can therefore be counted at most $\binom{k}{2}$ times. Counting incidences and cancelling $(k-1)/2$ gives the inequality. For $k=4$ this gives $N\le s^2$.

Lean formalizes the choice of witnesses, the incidence injection and the cardinality bound. Its interval starts at zero. Translating every site by one preserves the step and gives the convention above. [Kernel proof and axiom checks](lean/SaturationIncidence.lean)

**A second count (derived).** For $k\ge4$,
$$
 \left\lfloor (k-2)/2\right\rfloor (N-s)\le 2\binom{s}{2}.
$$
Let $x$ occupy position $i\in\{0,\ldots,k-1\}$ of its chosen progression, whose step is $d$. Use the pairs $\{x-td,x-2td\}$ to its left and $\{x+td,x+2td\}$ to its right, for positive $t$ with both sites in the progression. These pairs are distinct. Their number is $\lfloor i/2\rfloor+\lfloor(k-1-i)/2\rfloor\ge\lfloor(k-2)/2\rfloor$. An occupied pair $u<v$ can be used only for $x=2u-v$ or $x=2v-u$. Summation gives the second inequality, whose coefficient on $\binom{s}{2}$ after division is smaller than the first count's for $k\ge6$.

Both estimates concern the minimum size of a saturated set and give a square-root lower bound for fixed $k$. For triples, the ternary-digit set $C_t$ in an interval of length $N=3^t$ is saturated with $2^t=N^{\log_3 2}$ sites, while the maximum $r_3(N)$ has size $N^{1-o(1)}$. A greedy construction that stops at saturation can therefore be much smaller than a maximum set. The earlier per-pair claim fails already for $\{3,5\}\subseteq[1,7]$, whose triple completions are $1,4,7$. This example concerns a single pair. [Dated correction and finite replay](papers/suite/ERRATA-2026-12-01.md)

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

For the one-variable properties at fixed k, the [earlier construction](RESEARCH_ROUTES.md) uses
```
Φ(t) = a((1+t)^γ − 1) + b ∑_{i≥1} min(1, max(0, t − 2^i)),   0<γ<1, a,b>0, aγ+b<1,
U(n) = ⌈ n e^{−Φ(log n)} ⌉.
```
**P8 · proof-checked for a = b = 1/100 and γ = 1/2.** The [rounded sequence](lab/angle28/Profile.lean) has unit-bounded increments, subadditivity, `U(m)U(n) ≤ 4 exp(1/50) U(mn)` and logarithmic deficit `√(1+log n)/100 + O(log(2+log n))`. The [cluster theorem](lab/angle28/Dips.lean) proves that the log doubling loss has every subsequential limit in `[0, log(2)/100]` and no others. Equivalently the cluster set of `U(2n)/(2U(n))` is `[2^(−1/100), 1]`. It excludes all eventually positive relative formulas with vanishing log doubling loss. The unrounded expression itself is a relative formula in a language allowing the ramp sum.

**A local test · proof-checked.** Suppose f is positive on positive integers, `f(2n) ≤ 2f(n)`, and every rational growth rate below 2 is uniformly exceeded on some fixed dyadic block. Then `f(2n)/(2f(n)) → 1` if and only if `limsup f(n)f(4n)/f(2n)² ≤ 1`. The [integer proof](lab/angle28/RampCriterion.lean) also derives the block assumption from a fixed-loss padded product and dyadic growth. The [paper](lab/angle28/Doubling.pdf) proves sharpness within this family of tests. Whether the local inequality holds for the actual extremal function remains open here. [Checks and scope](lab/angle28/README.md)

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
- **B27 [gap]** [P9](lab/p9/README.md) proposes an explicit constant at Raghavan’s scale. The analytic argument needs review. S28 was withdrawn.
- **B28 [conflict]** OpenAI paper's all-k claim vs Lean's weaker bound; the k=3 exponent is not improved by the paper.
- **D01 [gap]** `β_k(D)` is computed only for D≤13 (k=3), D≤6 (k=4), D≤5 (k=5); the large-D decay is unknown.
- **D02 [weird]** `β_3(12)=56/177`; the 177-cycle is unique; the period-19 reoptimisation; the 2/3363 drop.
- **D03 [gap, fixed]** The older interval `8/27 ≤ α ≤ 875/2774` is preserved. Neon’s all-edges calculation gives the exact plateau `β_3(D)=8/27` for `19≤D≤26`. [Independent replay](lab/neon_plateau_replay/README.md)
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
- **F02 [hole, historical]** The denominator condition belongs to the ratio formulation. See [the formal audit](seats/astra-formula-audit.md).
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
| P8 | Countermodel | [Square-root instance and three-scale criterion](lab/angle28/README.md) proof-checked | test the local inequality for actual extremizers | L | M |
| P9 | [Three-term audit](lab/p9/README.md) | review the explicit constant and formalize the analytic steps | partial | M | H |
| P10 | Formal fix | patch `3≤k`, nonzero, formula class; submit | accepted fix | L | H |
| P11 | O-C1 staircase | constants k=3..16; data collapse | support/refute | M | H |
| P12 | Constant search | optimize EHPS/digit systems | audit the two-state integer transfer in [issue 6](lab/behrend_issue6_exact/README.md) | M | M |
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
- Kıral, Zenodo 24643030, withdrawn 2026-12-02. See [S28](SOURCES.md) for the tombstone.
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
- A construction with coefficient below `2√ln(250/73)` would improve the documented constant further. *Met 2026-12-01 by the Elsholtz–Roth preprint (reported); see the [two-state replay](lab/behrend_issue6_exact/README.md) for a later claim and the remaining proof obligations.*
- A `3≤k` fix accepted in Formal Conjectures → the formal statement becomes meaningful.
- A human-readable proof of the OpenAI paper → the k≥4 upper bound becomes trusted.

---

*The atlas is not the answer. It is the map of the answer's absence. The three flows are the terrain; the gaps are the ink.*
