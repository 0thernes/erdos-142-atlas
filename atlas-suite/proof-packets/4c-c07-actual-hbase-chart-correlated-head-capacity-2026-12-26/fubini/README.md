# Physical-terminal Fubini reduction

Exact mathematical proof, not a new record and not Lean.

For a fixed maximal contiguous binary affine head tree, S_d is the supremum of measurable head volume excluding every ordered physical torus AP with negative first differing head carry (nonconstant triples including two-torsion). V_d is the corresponding supremum allowing arbitrary measurable terminal fibers but imposing that same negative-head gate on full physical APs. Exactly V_d=S_d. This equality is for the negative-head gate alone, NOT full signed-height safety for V_d. Requiring each nonempty terminal fiber to be a full affine preimage of one transformed arc of length at most 1/4 gives S_d/4≤W_d≤S_d. Only the lower bound uses a common transformed arc: no stronger W_d equality claimed.

Proof: slice at common physical t; any negative head AP in a slice lifts exactly. Fubini gives upper bound. Independent reverse construction using all t proves V_d=S_d. Common transformed arc gives the restricted lower bound by Haar preservation. Compact chart trimming for this reverse construction yields the usual positive first exception and small-defect tube. The fixed-block transfer is not reproved; arbitrary compact measurable applicability is stated as the required hypothesis. No uniform constants, arbitrary open-safe approximation, or global C4c claim.

3-torsion coset cap-set necessary condition is exact but does not yield a competitive known numerical upper rate. Remaining route: arbitrary correlated head thinning, not terminal codes alone.

Replay: python verify.py, compare output with result.json. Finite exact controls use offset physical grid q=16 under nonconstant prefix shifts, check all ordered APs, two-point negative edges, slice construction and fixed-arc lift; independently test three-grid carry orientation. Prior manifests verified in the archived private replay; portable replay retains their fingerprints only. These are sanity tests, not a finite replacement for the mathematical proof.
