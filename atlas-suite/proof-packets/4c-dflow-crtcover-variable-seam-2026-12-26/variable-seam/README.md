# Variable seams for the nonlinear state-cap construction

Analytic extension, exact finite volume certificate, no new record and no Lean claim. Source: sibling Dot-4c-NonlinearCapCertified-2026-12-25/README.md, sections 1–4 (proof of the base construction); exact underlying rational source lower-cert.json SHA256 9b773016f1684ee8f4f226c6607d028fab7c1b81c32e13a44572e9bf6a30d89c.

## Theorem and quantified assumptions

Let I=[L,U] contain 0, let 0<tau<1, g real, and choose l:I→[0,1], H:I→(0,1/2], b:I→R. Assume, for all triples z1,z2,z3 in I summing to zero,
  sum b(zi) ≤ 1+tau,
  H(zi)+sum l(zj) ≥ tau for each i.
Define u(z)=min(b(z),l(z)+(1+H(z))/2,1), h(z)=l(z)+H(z).
The low row has representative w in (l,min(h,u)), child state gz+2w-2tau/3, unchanged tail. The high row has w in (h,u), child state -2gz-4w+2+4tau/3, transformed tail tau_vec-2X. Both child states must lie in I. Empty rows are permitted. Terminal row is (tau/3,(1+tau)/3). Assume finite step l,H and piecewise linear b with deterministic boundary convention.

Then the original nonlinear-cap forbidden-sum invariant, negative root carry exclusion, compact trimmed weak height and tube, and all-N volume-to-constant transfer apply with this new seam.

## Proof

Forbidden sum for three different states summing to zero: their representatives are strictly positive with sum strictly below 1+tau. A sum congruent to tau is therefore exactly tau (since tau<1). Any high row would have w_i>l_i+H_i, all other w_j>l_j, contradicting the assumed H_i+sum l≥tau. Hence all low, child states sum g*0+2*tau-2*tau=0, and tails unchanged. Induction from the terminal open interval proves the invariant at every dimension.

For a torus progression inside one state z, root defect x+z_endpoint-2y is in {-1,0,1}, since all representatives lie in [0,1) in an interval of width ≤3/4. Suppose defect -1. If midpoint y low, 2y-1<2l+2H-1≤2l, impossible because endpoint sum>2l. If any endpoint high, endpoint sum>2l+H, whereas 2y-1<2u-1≤2l+H. Thus endpoints low and midpoint high. Their child states sum 2(x+z_endpoint-2y)+2=0; transformed tails sum tau_vec by the torus progression relation. Forbidden-sum invariant excludes this case. All inequalities are strict on row intervals even if the original cap or seam premise holds at equality.

The remaining argument of the pinned base construction is unchanged. For clarity, finite piecewise affine charts permit compact trimming of representative/seam/cell boundaries with arbitrarily small volume loss. Later state-bin boundaries are null because the preceding representative has nonzero coefficient in the child state; fixed root 0 uses its specified boundary convention. For each retained torus progression, use row defects D_i=w_i(x)^2+w_i(z)^2-2w_i(y)^2. Before the first exception to a same-branch real-midpoint row, D_i≥0. If all prior D_i vanish, the three states and prior representatives coincide. The first exception must be positive carry or an ordinary midpoint with distinct representatives in different branches; it has positive square defect. On each compact fixed-chart/carry family, the maximum of the defects through the first exception is bounded away from zero. There are finitely many such families; write c0>0 for the common bound. Choose geometric weights 1,r,... with 2r/(1-r)<c0. Since later defects have magnitude ≤2 and preceding defects are nonnegative, the weighted sum is positive for each exceptional progression and nonnegative for all other progressions.

For fixed midpoint and sufficiently small total defect v, every row is ordinary and each row endpoint difference is bounded by sqrt(2v/r^(d-1)). This difference is congruent modulo 1 to 2m_i times physical step coordinate, where m_i is a nonzero integer product of earlier common branch multipliers determined by the midpoint. Haar preservation gives product step-volume bound O(v^(d/2)), uniformly in the midpoint; larger v are covered by enlarging the constant. This allows proper zero-defect progressions under even folding, but the tube remains valid.

If volume in dimension d is mu, the pinned base transfer (also derivable by independent affine-line sampling and deleting each monochromatic AP) yields C4c≤sqrt(8 log2(1/mu)/d): with j copies and bin width proportional to N^(-2/(dj)), expected retained count N mu^j and AP deletion cost ≤N mu^j/2; a largest bin loses a factor O(j N^(2/(dj))). Optimize j near sqrt(2 log2 N/(d log2(1/mu))), take N→infinity then trim loss to zero. A certified common lower volume eigenrate lambda gives C4c≤sqrt(8 log2(1/lambda)) as d→infinity.

## Exact finite certificate

Use prior rational state grid I=[-1/2,1], 4608 closed equal cells of width 1/3072 (overlapping endpoints intentionally included), g=-1/6, tau=1/2, old l and PL b. Closed cell triple indices i,j,k may contain a zero-sum state triple iff i+j+k belongs to {4605,4606,4607,4608}. Hence for every cell i compute the minimum total lower selector slack l_i+min(l_j+l_k) over this index range. This remains sufficient at any boundary convention and any real state triple. All pair diagonals are enumerated in exact scaled integers; the candidate H_i is rational interpolation between max(0,tau-slack_i) and tau. The verifier checks positivity and the exact inequality on every cell.

The independent verifier computes PL b triple sums at 1801 exact grid triples; on each box intersected with the zero-sum plane the affine sum reaches its maximum at a vertex whose third coordinate is a grid point when two box bounds are active. This verifies the inequality on the whole state domain including boundary faces.

For each current closed cell, the common admitted low child interval uses the strongest lower and upper bounds over both endpoints, with all affine constraints expanded individually; similarly for high child. The exact integrals of the positive integer step weight W against these intervals have multipliers 1/2 and 1/4, respectively, by the child-state variable change. Every true pointwise operator ratio is bounded below by the exact checked common-interval ratio. The verifier uses Fraction arithmetic for all final inequalities, no floating optimization in proof. Positivity gives uniform terminal domination and iteration, since terminal volume 1/3 dominates W/(3 max W).

Result: PASS all 4608 cells, 9215 pair diagonals, 1801 cap grid triples, 21 distinct seams (20 actual changed cells). Minimum exact ratio 5549792534996209973/9562136146560000000. Certified lambda=580392545131/10^12 exactly, C4c≤sqrt(8 log2(10^12/580392545131)) = approximately 2.5058317678603924.

This very slightly improves the old exact common-interval lower ratio for the private nonlinear-cap implementation but remains inferior to the existing modern benchmark near 0.580518. No new record, no general impossibility, no claim of optimal variable seams, no global lower bound for 4c. The finite numerical optimizer only searched 129 seam choices per cell with fixed l,b; changing them jointly is not ruled out. The generalized theorem also permits tau>1/2 when the lower-selector slack compensates, but there is no numerical certificate claimed for such a regime.

Replay: python verify.py, with NumPy for bounded exact int64 pair-diagonal arithmetic (denominator and source hash checked). optimize.py is discovery only; source_hash in candidate corrected to actual SHA256 after discovery.
