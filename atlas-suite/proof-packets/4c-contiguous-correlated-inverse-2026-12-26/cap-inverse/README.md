# Exact inverse cap feasibility and fixed-weight optimum

This is an optimization theorem for the finite correlated reachability graph in sibling Dot-4c-CorrelatedReachability-2026-12-26 (manifest 26395bf62467c0ee517e0bf4b35e7bcb22545d1787800bd73ede0c5567e93ccb). It is independent of any numerical optimizer. It does not optimize the state relation, lower selectors or W jointly, and is not a new 4c record.

## 1. Exact cap inverse theorem

Fix finite state labels, lower selectors l, seam h=l+1/2, positive state weights W, safe upper bounds U_i verified to preserve negative root seed inclusion and low forbidden closure in a relation R. For each state i, choose a cap b_i≤U_i. Define its positive volume transfer action
 G_i(b_i) = integral_{allowed low w≤b_i} W_(quantized low child) dw
          + integral_{allowed high w≤b_i} W_(quantized high child) dw.
This uses the same state admissibility and tail maps as the previous graph proof. Low raw child increases affinely in w, high child decreases affinely in w. Partition the full representative domain of state i (using cap U_i) into intervals obtained by intersecting physical low/high range, seam, state admissibility and each quantization-bin preimage. On each interval the weight W is constant and positive. Taking a smaller cap b simply truncates each interval at its top endpoint, regardless of whether the raw child map increases or decreases. This includes clipping at state boundaries, gaps, empty intervals and seam crossing. Thus G_i is nondecreasing, continuous, rational piecewise-affine in b_i.

For positive rational lambda, if total row mass G_i(U_i)<lambda W_i, no cap can satisfy the subeigen inequality. Otherwise, scan sorted intervals [a_j,c_j], with constant mass density W_j, and find first j where prefix mass through j reaches lambda W_i. If prior mass is M, required cap beta_i=a_j+(lambda W_i-M)/W_j is the exact smallest b_i with G_i(b_i)≥lambda W_i. Plateaus are handled by the first crossing rule; boundary endpoints are null and do not change mass.

Claim: there exists a valid cap vector b with all row inequalities G_i(b_i)≥lambda W_i and all forbidden caps sum b_i+b_j+b_k≤3/2 iff every beta_i exists and every R triple satisfies beta_i+beta_j+beta_k≤3/2. Necessity follows b_i≥beta_i and positive cap coefficients. Sufficiency by b=beta. This preserves the trust-region reachability proof because b_i≤U_i and smaller row ranges can only remove seed or propagation possibilities. Consequently any failed row or violated triple is an exact infeasibility certificate for the fixed weights, not a heuristic.

The function lambda→beta_i is nondecreasing piecewise-affine with possible jumps across zero-mass gaps; the exact feasibility criterion remains valid. An upper bound on the optimum is min_i G_i(U_i)/W_i. If all beta values exist at this row bound and satisfy every cap inequality, that bound is attained exactly. Otherwise the active constraint is some forbidden tuple or row; finite rational segments permit exact search.

## 2. Exact application

Use the sealed N96 states, R of2066 triples, l, prior candidate b and W. Safe upper bounds U_i=min(l_i+3/4,1,b_prior_i+1/100) already validated against all forbidden seeds and closure in that packet. Build exact representative segments by inverting the raw-state affine maps through each quantizer-bin interval: 8961 total segments. All sorted disjoint interiors verified. Invert using Fraction arithmetic and independently recompute actual truncated mass at each beta.

The exact maximum for this fixed W is

 lambda* = 211712309355044417 / 367614752850000000
         approximately 0.5759080877840358.

Upper bound: state6 has maximum ratio exactly lambda*, U_6=22911743/100000000, W_6=2450765019. For any cap vector in the trust domain and this W, its state6 inequality implies lambda≤lambda*. At lambda* the minimal caps beta are all feasible and beta_6=U_6, giving actual attainment. Tightest reachable triple (14,41,41) has cap slack exactly
  10119300132129891417352910023 / 69180878253419926549440994789200000000
  approximately 1.46273e-10.
Hence both a trust-row bottleneck and a near-active correlated constraint are identified. The independently checked decimal grid bracket is lambda=0.575908087 feasible and 0.575908088 impossible (state6). Exact beta tuple is in result.json.

Because R remains closed for the entire trust region, the analytic weak height/tube and volume-to-all-N transfer of the source packet apply to the new ratio if desired. The numerical result is still inferior to current benchmark, and the exact fixed-W optimum does not exclude improved W, l, expanded safe reachable regions or different geometry. This is a rigorous design and bottleneck diagnostic, not a global bound.

Replay: python verify.py (pure Python Fraction). It reads only the cited sibling's reachable-local.json, candidate-local.json and candidate.json.
