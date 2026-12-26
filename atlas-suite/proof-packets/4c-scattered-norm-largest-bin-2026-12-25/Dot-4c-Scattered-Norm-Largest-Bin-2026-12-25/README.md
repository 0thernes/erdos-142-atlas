# Scattered-support largest/central norm-bin contamination and strict rate gap

25 December 2026 UTC. Private analytic proof and exact arithmetic evidence, no external novelty or unrestricted 4c claim.

## Main theorem and scope
Even B→∞, arbitrary scattered S⊂[0,B) with |S|/B→α∈(1/2,1), any integer center M_B∈[0,B), and n→∞ with liminf (n/log B) log(α/(1−α))>1. Let μ_B be the law of (d−M_B)^2 on uniform S. A length-four carried equal-histogram AP trade exists; choose it within the dominant square-residue class mod3 when applicable. Uniform Fourier comparison |μ^n(Q)−μ^(n−4)(Q−Q0)|=O(B^−2/n). Thus a safe FULL norm bin has mass O(B^−2/n), and every largest bin is contaminated (max mass ≥c/(B²sqrt n)).

The tilted local-limit extension establishes an actual linear central-window contamination theorem: there are δ,c,C>0, depending on strict density/aspect margins, such that every nonempty full bin with |Q/(nB²)−E[(d−M_B)^2/B²]|≤δ is contaminated. Every AP-free full bin has mass ≤C exp(−cn)/(B²sqrt n). This is an exponential-in-n penalty for this selected-bin architecture, not just a √n relative loss.

A two-square representation bound via primitive roots of −1 and divisor subpower estimate gives baseline loss ≥n log(1/α)+2 log B−o(log B). At its optimizing aspect ratio the Fourier margin is α³>(1−α)². Thus for every fixed α satisfying this, safe full norm bins have a strictly positive asymptotic gap above the naive density-based coefficient. A qualitative target-density neighborhood corollary follows; constants are existential and not numerically optimized. This does NOT prove every such architecture lies above the actual incumbent 4c coefficient, and does not bound unrestricted r3(N), arbitrary proper subselections, unions, two-feature scores or odd radices lacking a suitable short carry trade.

## Proof mechanisms
Self-contained elementary quadratic sum localization: Dirichlet denominator≤B^(3/2), differencing/spacing, Gauss orthogonality and Riemann approximation isolate bounded denominator/offset arcs. Dense residue-measure compactness forces near-unit phase only at q=1 or3, u=0. Gaussian small arcs, Parseval minor arcs and mod3 dominant-trade selection prove uniform comparison. Small exponential tilts preserve the strict minor margin, local CLT handles main arcs, and conditioning on 0,1,2 minority digits gives compatible residual representation when mod3 mass concentrates. A fixed-sign tilt yields the exponential tail mass bound.

## Reproduce
- py -3.12 -B verify.py
- lean +leanprover/lean4:v4.36.0 -o ScatteredNormLargestBin.olean ScatteredNormLargestBin.lean
- LEAN_PATH=this directory; leanchecker +leanprover/lean4:v4.36.0 --fresh ScatteredNormLargestBin
- tectonic --keep-logs paper.tex

Exact finite replay: 48 integer convolution instances (including shifted centers), all 48 largest bins padded-contaminated; 12,634 of 12,639 small finite central targets padded by one chosen trade (five finite misses retained explicitly in replay.json; the theorem is asymptotic, and a padding miss is not proof of AP-freedom). 999 residue-fibre controls, 5,022 Gauss orthogonality checks, 87,024 rational spacing checks, 4,911 primitive-root controls, 2,940 two-square count controls. No numerical sampling is used as proof of the asymptotic statements.

Seven Lean arithmetic declarations compile and independently fresh-check EXIT0: four axiom-free (mod-nine residue and rational threshold comparisons), three standard-axiom (parity, carry trade, affine padding). The analytic localization, compactness, convolution/local CLT and rate arguments are ordinary proofs in paper.tex, not asserted fully Lean-formalized. AMS PDF clean with only host Fontconfig notice.
