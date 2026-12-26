# Exact selected-fibre zero-defect repair budget

25 December 2026 UTC. Private research; no public update or global 4c claim.

For a particular selected bin A, if each midpoint has at most K ordered proper endpoint pairs in that bin, unique midpoint/two orientations give H≤|A|K/2 unordered AP edges. Sampling p=min(1,sqrt(2/(3K))) and deleting at most one vertex per retained AP gives at least (2/3)p|A|. If K=0 no deletion. With parent normalized growth λ, score bin exponent η, and uniform selected-bin K≤poly(n)B^v κ^n, the certified all-N construction coefficient is 2√[(log₂(1/λ)+½log₂κ)(η+v/2)] under actual scale interpolation. This is a sufficient construction bound, not an unrestricted optimum.

For nonnegative exact local defects with telescoping state potential, equal-score reset APs have only zero-defect transitions. One can bound ordered endpoint paths for each actual midpoint word by its product of zero-step count matrices (proper-endpoint flag and c0=cn=0), via a common positive vector. For fixed midpoint digit/edge, endpoint edge choices and carries, nonzero quadratic coefficient on the remaining digit variable gives at most two zero roots. Sum over state choices; do not equate two local roots with a global degree bound.

Actual positive repair fixture: lower-half radix digits selected by squared norm, one free top ternary digit. Each selected bin is disjoint AP triples, exact K=2, and optimal retention 2/3 (top 0,2). Constant deletion factor preserves baseline all-N √8 coefficient, not an improvement.

Dense even-tail-run reset graph: the scalable equal-block-hist carry trade has last position a diagonal central same-edge nontrivial AP. Any additive per-transition quadratic score with nonnegative local defects and telescoping potential must have zero quadratic coefficient on central self-edge. An explicit affine-score all-central bin then has at least (2floor((B−1)/8)+1)^(n/2)−1 ordered proper endpoint pairs about its constant midpoint, via paired opposite even deviations. Hence uniform-all-bin polynomial-B/constant-root degree repair fails for this untrimmed score architecture, not necessarily a different selected bin with additional non-affine features.

Exact replay: 8,000 rational alteration inequalities, 211 actual mixed-radix selected score bins, 70,446 endpoint pairs, 1,270 exact disjoint AP hyperedges, 23 parametric equal-block-trade checks, 2,760 central affine-degree samples, 1,350 quadratic root controls. All pass. Four Lean arithmetic declarations compile and independent fresh checker EXIT0, standard axioms only. They verify scaled alteration algebra, same-edge quadratic identity, central deviation and at-most-two-roots arithmetic. Probabilistic existence, matrix path counting and asymptotic theorem are ordinary proofs in paper.tex, not claimed completely Lean-formalized. AMS PDF clean.

Run py -3.12 -B verify.py; lean +leanprover/lean4:v4.36.0 -o ZeroDefectRepair.olean ZeroDefectRepair.lean; LEAN_PATH=this directory; leanchecker +leanprover/lean4:v4.36.0 --fresh ZeroDefectRepair; tectonic --keep-logs paper.tex.

Exploratory curvature-search.py/log (1,160 shifted interval profiles) are not manifested and gave no positive min-curvature sample. Floating outcome is not a proof of infeasibility. No improved higher-density all-length profile established here.
