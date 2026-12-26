# Invariant core, rational spectral brackets, and adaptive finite approximation

Exact finite graph diagnostics for the correlated quantized geometry of sibling Dot-4c-QuantizedCorrelatedGraph-2026-12-26, not a general bound or new 4c record.

## 1. Prune exterior states without volume loss

Take the exact prior 4608-state graph; an edge is positive when an admissible raw child interval overlaps the interior of its quantization bin with positive length. Because low/high integer tail maps preserve Haar measure, graph edge weights equal corresponding row lengths. Compute image of all states by exact interval-bin overlap and retain it; repeat until stable. For a finite graph, repeated images are decreasing. At fixed point core C, all outgoing positive edges from C stay in C; vertices removed at step h cannot have incoming paths of length h from the full graph, and the discarded subgraph is nilpotent. Hence the full matrix has block triangular form with zero spectral radius on discarded vertices and unchanged spectral radius on core. No volume rate is lost by taking any positive-weight initial core state.

In this actual graph a SINGLE image step gives exactly the contiguous indices325..3957 =3633 states, and the next image equals that core. Core domain J=[-1211/3072,1211/1536]. Exact independent verification enumerates all positive child-bin ranges for all states and for core states, checks both images equal core. This explains why many boundary triples in full-band quantization constraints can never be generated.

For subsequent new caps or lower selectors, constrain raw child to J rather than original I. Seed and low-propagation rounding arguments still use the same cell centers, grid Delta and sum tolerance E=9Delta/5; negative carry proof unaffected. Impose forbidden cap only on approximate zero-sum triples of core centers. Deleted exterior states no longer impose constraints. Clipping to J prevents every newly created edge from leaving the core. All original core edges were already inside J and hence unaffected.

## 2. Safe cap and lower-selector exploration

Using original rational caps, compute for each core state maximum available slack over all forbidden triples containing it (minimum triple slack). Increasing each cap by one third of its nonnegative minimum slack preserves every triple bound: each of three increases ≤ one third of that triple's slack. Effective upper cap clipped at l+3/4 and1. This safely increased 690 actual core caps, maximum increase 1190551/28800000000. No claim maximality.

With this expanded cap vector, l_i may be independently changed while keeping l_i≥0, seam l_i+1/2, upper min(b_i,l_i+3/4,1); forbidden all-low cap proof and negative carry proof continue unchanged. A finite grid policy optimization of l_i with positive weight vector discovered lower-optimized.json. This is numerical discovery only; exact verifier independently checks final l, cap inequality and all row actions. There is also an exact finite local optimizer in principle: for fixed W, row action versus l is piecewise affine because all low/high interval endpoints are affine functions of l combined by min/max, and W is stepwise constant. Breakpoints are endpoint-to-edge switches and crossings of quantizer bin bounds or each other. Evaluate these finite rational breakpoints to optimize each row exactly. No claim that the finite numerical exploration achieves that optimum.

## 3. Exact rational lower AND upper spectral witnesses

For each configuration (baseline core, expanded caps, lower-selector variant), use positive integer vector W from discovery. The exact rational matrix action is computed via Fraction integrals over raw child intervals using step prefix sums, low factor1/2 and high1/4. Verify every approximate triple cap in core via pair-diagonal max convolution and all 3633 state rows. For any nonnegative finite matrix M and positive W, if aW≤MW≤bW then a≤rho(M)≤b (iterate inequalities and norm bounds, no irreducibility required). The verified bounds are therefore actual spectral brackets, not just heuristic PF eigenvalues or only lower volume rates.

Exact result.json records rational endpoints, approximately:
 - baseline core: [0.5804113259991085,0.5804113259992768]
 - expanded caps: [0.5804113553399546,0.5804113553401201]
 - lower-selector variant: [0.5804134173054828,0.5804134173056398].
Every upper endpoint is strictly below exact benchmark target tau=4535301/7812500=0.580518528. These are only three specific finite matrices; no upper bound for arbitrary correlated geometry or even all core cap/l choices.

New core configurations still satisfy actual forbidden-relation model and weak midpoint tube (proved in prior source packet) and all-N volume transfer, with positive subeigen witnesses. Numerically they are weaker than benchmark. Core pruning gives a structural boundary simplification, but these safe uniform slack expansions and l grid search do not close the gap.

## 4. General proof-level adaptive approximation theorem

Suppose a continuous scalar-state geometry on fixed I containing0 has the preceding affine low/high child maps with |g|<1, common tau=1/2, nonnegative finite step lower l, piecewise-linear Lipschitz cap b (constant M), and exact zero-sum triple cap sum b≤3/2. Suppose a positive finite step weight phi has all-state volume inequality L_vol phi≥lambda0 phi. Choose any finite nonuniform refinement with cells aligned to ALL old l and phi discontinuities (boundary convention fixed). Let delta be its maximum cell width, quantize raw child to each cell center, so error ≤delta/2. Use forbidden relation |sum center states|≤E=3delta/(2(1-|g|)). As in quantized graph, negative seed raw sum0, low forbidden raw sum g times previous sum, and rounding error ≤3delta/2, hence R is closed.

For any approximate triple of centers in I, adjust them to exact sum zero with total absolute adjustment equal to the magnitude of their sum: if sum positive decrease coordinates within I until zero, possible since 3 inf I≤0; if negative increase similarly. Lipschitz bound implies original cap sum ≤3/2+M E on approximate tuples. Shrink each center cap by epsilon=M E/3 (and retain original lower/seam). Then all approximate cap inequalities hold. At a fixed state center, reducing b by epsilon can remove at most epsilon of representative-row length, including both low/high combined, because one cap truncates a single interval and branch partition is disjoint. Weighted row action loss ≤epsilon max phi. Quantized child inherits exactly the same step weight as raw child's old cell because refinement aligns old discontinuities; boundaries are null or deterministic. Therefore new finite graph has positive step vector with
 lambda ≥ lambda0 - (M E/3)*(max phi/min phi).
This gives rigorous convergence from below to every certified continuous source rate lambda0 as max cell width tends0. It is not convergence to an unproved optimum or to a stronger benchmark. The same argument accepts a known invariant subdomain containing0 when all original child maps remain in it: on a core restrict intervals first, preserving original volume.

For tighter adaptive caps, compute actual approximate-triple maxima on the finite nonuniform center set and shrink only enough to satisfy those constraints, or verify a smaller reachable relation. The uniform Lipschitz bound is sufficient, not necessary. One cannot simply replace global rounding error by local child radius unless propagation of parent error is also bounded; actual interval reachability tests are the safe replacement. Core pruning and this approximation theorem thus provide a proof-level finite model retaining a certified source rate while releasing avoidable exterior constraints.

Replay: verify.py independent exact core and spectral / cap checks; core.py, expand.py, eigen*.py, optimize-l.py are discovery scripts, not proof dependencies beyond exact candidate data. No new record, global closure or Lean claim.
