# Optimal two-row profile rigidity

Exact theorem. Unique scalar maximizing profiles f=min(1/2,1/6+u), g=min(1/2,2/3−2v) a.e. for every optimal actual two-row block, all initial counts, arbitrary sheets and dynamic local-negative shifts. Equality in the exact affine cover fixes plateaus and H+g=1. F/G adjacent low subprofiles satisfy mixed midpoint inequality. Common-shift mollification rigorously gives concave representatives differing by constant; diagonal constraints force constant half-interval increment, hence affinity; boundary inequalities determine slope1 and intercept1/6. No regularity imposed on original Borel/measurable profiles.

For zero initial high count only, actual optimal Y satisfies |Y+Y|≥5/6: repeated low and high midpoint negative first AP prohibits A_v+A_v intersect 2B_v, but their lower measures sum exactly1 over 1/12<v<1/4. Other saturated high/low fibres cover first sums (0,1/6) and (2/3,1). Thus any cross midpoint suffix with two identical optimal endpoints has measure≤1/6. Distinct arbitrary optimizers, nonzero initial count arbitrary sheets, and full saturation all optimizers NOT asserted. Qualitative near-optimal liminf≥5/6 follows by weak-star compactness, integrated constraints and unique limit profiles. No explicit stability modulus or global 4c claim.

Replay python verify.py vs result.json: 2485 exact scalar conditions,23 saturated diagonal cases,119 affine equalities, rational boundary solution and 5/6 coverage, four previous manifests. Proof analytic, tests sanity only. No Lean or new global claim.

Portable replay uses retained predecessor manifest fingerprints; archived predecessor bytes are not reopened.
