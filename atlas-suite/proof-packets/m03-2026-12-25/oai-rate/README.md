# M03 benchmark statement mismatch: exact invariant and exponent trace

25 December 2026. Pin OpenAI math adc7f1241b42e322a6451854ab7e4b4c146bf78a. No independent replay of the full external dependency graph, no allegation of invalidity or novelty, no publication. Main source checkpoint 25d68c071b4859f800ddbe07a3d51f37830104d2 has same Model definition.

## 1. Actual endpoint
Paper Theorem 1.1 claims C N exp(-c(log N)^epsilon). The literal Lean Model QuantitativeDensityBound instead requires C N exp(-c(log(log N))^(1+eta)). Both are summable on dyadic scales; both imply o(N/log N). The second is weaker than a genuine stretched-log estimate: for fixed eta,c,epsilon>0, (log log N)^(1+eta)=o((log N)^epsilon). An arbitrary function exactly attaining the weaker envelope need not satisfy the stronger envelope for ANY fixed positive epsilon. This comparison is about functions, not a construction of AP-free sets or a disproof of the paper.

## 2. Trace the actual proof, not just the definition
Conclusions.lean manuscriptQuantitativeDensityTheorem <- manuscript_main_theorems <- manuscript_targets_of_uniform_relative_lifting (UniformRelativePatchSource.lean) <- quantitative_density_bound_of_uniform_relative_lifting <- quantitative_density_of_patch_source <- quantitative_density_of_no_invariant (DensityBoundFromInvariant.lean).

The last lemma proves the literal QuantitativeDensityBound from a no-invariant hypothesis:
  For every APFreeInterval S, NOT [A * S.parameter^beta + C0 <= log(log S.length)],
  where 0 < beta < 1. 
RelativeSourceDensityParameter defines p(alpha)=max(2,log(2/alpha)). For density alpha in [0,1], alpha<=exp(2-p). This gives the actual exponent 1+eta=1/beta and c=(1/(2A))^(1/beta). A prefactor exp(2) holds after an eventual threshold; the all-N extension inflates C by a finite sum. The logarithm is genuinely nested in the descent invariant, including the new length in quantitative_density_of_patch_source, not merely misspelled in the final declaration.

## 3. Exact source-parametric k=4 target
Specialize s=k-2=2. The source's exists_subquadratic_patch_source_of_uniform_relative_lifting chooses K=E+1, with natural E>=2, q=1, A0=1. AmplificationFinalCostGrowth defines levelCoefficient(K)=1/(4 log K), gainExponent(K)=levelCoefficient(K) log 2. Hence for q=1:
  mu = levelCoefficient(K) log 1 = 0
  nu = log 2 / (4 log K)
  beta = 1 - nu/2 = 1 - 1/(8 log2 K)
  eta = 1/beta - 1 = 1/(8 log2 K - 1).
This is the exact parameter dependence of this selected formal route. It is not an independently extracted numeric E_4, which remains existential in the source. K>=3, so this formula cannot output eta>1/(8 log2 3-1), approximately 0.0856186374. This is NOT a universal barrier to improving bounds or modifying the proof. Pure Lean arithmetic checks establish 3^12>2^19 and 2^1584<3^1000<2^1585. Thus eta<=3/35 and at K=3, 1000/11680<eta<1000/11672. Proof of real logarithmic bridge is analytic and elementary by strict monotonicity of exp/log; Lean checks the integer/rational inequalities, not the full external proof.

At K=3 (optimistic minimum), beta≈0.92113378, exponent 1+eta≈1.08561864. K=4 -> eta=1/15, K=8 ->1/23, K=16 ->1/31, K=32 ->1/39, K=64 ->1/47. This isolates the quantitative extraction of E_4 as a specific task. Neither eta nor beta is the paper's epsilon on log N.

## 4. The precise new proof gate and a hard negative control
To get the paper-type conclusion, prove a different all-N invariant failure:
  log S.length < A * p(S.density)^P + C0,
with positive P and A and all other thresholds proved. Then for large N, log N >= 2 C0, we get p >= (log N/(2A))^(1/P), so density <= exp(2) exp(-(log N/(2A))^(1/P)). This yields epsilon_4=1/P, c_4=(1/(2A))^(1/P) and finite-prefactor inflation. This is a sufficient bridge, not a proof of it.

Do NOT simply replace log(log length) by log length using the same subquadratic beta: Behrend's known 3AP-free lower construction gives 4AP-free examples of density >= exp(-O(sqrt(log N))) for arbitrarily large N; their p <= O(sqrt(log N)). Any such universal log-length invariant with P<2 is impossible because A*p^P+C0=o(log N). The proposed log-length threshold needs at least quadratic exponent P=2. Target P=64,32,16,8,4,2, then sharpen the fixed constants. These are stretch outcomes, not achieved results. This shows why the paper proof's preservation of polynomial log-length budgets must be audited independently of the selected Lean proof's amplification path.

## 5. Priority order
(a) Locate actual stronger paper Sections 2 and 10 source proof correspondence, if any; verify exact complete theorem/axioms. (b) Extract k=4 E and initial gain constants for the weaker checked formal route. (c) Repair rank-adaptive mixing with full rank/precision/size costs in the actual integer structured cells, aiming P>=2. (d) Match lower constructions. #142 main asymptotic equivalent remains open.

Source credits: OpenAI, Quasipolynomial Bounds for Arithmetic Progressions, 23 September 2026, Theorem 1.1; Green–Tao 2017, arXiv:1705.01703; Behrend-type lower as in Elkin arXiv:0801.4310. Exact proof text excerpts are stored as the public repository source artifacts, not redistributed anonymously.

## Published packet replay
See [packet index](../README.md) for the normalized source bundle. Historical references to ZIPs, PDF, build logs and third-party snapshots refer to the original research receipt, not files distributed here. Original source hashes and normalized publication hashes are separate.
