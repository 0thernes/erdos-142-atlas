# Exact reset-transducer score circulation and scalable return-block trades

25 December 2026 UTC. Scoped mathematical verification; no novelty or unrestricted 4c claim.

## Results
* Exact finite all-length decision for equal-feature marked APs in a reset digit transducer: use the triple-state integer carry multigraph with weight g_X(x)+g_Z(z)−2g_Y(y). A zero-weight rational nonnegative circulation with marked edge and root-connected support is necessary and sufficient; scale to an Euler walk and append endpoint-swapped copy. An iterative live-edge/root-SCC support filtration provides an exact decision framework. Disconnected zero circulations alone are insufficient.
* Feature range budget: normalized parent growth λ, k actual-value feature ranges whose radix exponents sum η, and universal no-carried-AP certificate plus ordinary norm give largest-bin coefficient 2√(log₂(1/λ)(η+2)) under stated interpolation hypotheses. If all proper APs are excluded, replace η+2 by η. This is a sufficient averaged-bin construction bound, not a lower bound on best bins.
* B=20+36k, k≥0, central even digits C in (B/4,3B/4), full odd T. Any run-reset graph allowing C and TC return blocks (including dense runs≤L≥2) admits an 18-digit proper AP with identical entire return-block histogram, explicit symbolic digits and carries.
* B=20+44k, even-tail-run DFA (C singleton, TT pair) with limiting normalized growth λ≈.640388, admits a 10-digit proper AP with identical entire return-block histogram, also explicit symbolic digits and carries. Any score depending only on the complete block histogram, including arbitrary per-transition actual-value and nonlinear intra-block features, fails the universal all-fibre specification along these radix progressions.
* Neither countertrade proves contamination of a particular selected score bin, density bound for partial bins, nor obstruction to scores coupling actual values across reset boundaries. Radices outside the displayed progressions are not covered by these two families.

## Replay
- py -3.12 -B verify.py
- lean +leanprover/lean4:v4.36.0 -o EdgeFeatureCirculation.olean EdgeFeatureCirculation.lean
- LEAN_PATH=this directory; elan run leanprover/lean4:v4.36.0 leanchecker --fresh EdgeFeatureCirculation
- tectonic --keep-logs paper.tex

Exact Python replay passed 2,006 parametric instances (including k=10^6 and 10^12), 28,084 aggregate word positions per endpoint, all exact digits/carries and full block/edge histograms. A separate supplied B32 finite even-run circulation has 16 positive support edges, connected zero edge-hist balance and a 32-digit equal-edge-hist proper AP. The finite B32 fixture is an edge-digit trade, not claimed to balance entire TT blocks. Two abstract connectivity controls and one integer rate comparison pass.

Eight Lean arithmetic declarations standard axioms only, independent fresh checker exits 0. They prove parametric integer equalities, carry sequences, support inequalities, swapping and concatenation. The Euler/support filtration and rate proof are ordinary mathematical proofs, not Lean-formalized in entirety. AMS PDF compiles without TeX warnings (machine Fontconfig notice only).

Unmanifested files are exploratory diagnostics, not theorem evidence. Floating LP on dense run automata with per-edge linear/quadratic energy and carry potentials, plus 1,160 shifted/truncated even-run partial interval profiles, yielded no positive slack. This is not an exact infeasibility classification. MILP was used to discover finite witnesses; the manifested exact oracle independently checks the B32 fixture. One separate exploratory rational reconstruction failed and is not used.
