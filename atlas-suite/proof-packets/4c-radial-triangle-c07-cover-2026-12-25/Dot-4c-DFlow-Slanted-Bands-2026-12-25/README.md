# Slanted affine-strip obstruction and exact two-band search
25 December 2026 UTC. Scoped research note.

Under the prior affine-circle height theorem (piecewise positive
definite quadratic torus height gives every rational affine circle
occupied parameter measure≤1/2), any single affine strip
w in interval width W, v-alpha*w-beta mod1 in arc width L,
has volume W*L≤1/4. Vertical slice gives L≤1/2. If W>.5,
L>.25, choose nearest integer m to alpha and circle v=mw+gamma
aligned to centres; occupied root segment length
min(W,L/|m-alpha|)>.5, contradiction. Open endpoints immaterial.

Exact finite two-band class tested:
(W1,W2,L)=(7/20,7/20,1/2),(3/8,3/8,9/20),(2/5,2/5,17/40),
root1 starts0, root2 starts W1+gap, gap in{1/20,1/10,1/5},
retain total root intervals within [0,1]. Slope1 in{0,1/4,1/2},
slope2 in{-2,-1,-1/2,0,1/2,1,2}, first intercept0,
second k/8 k=0..7. Distinct 1512 shapes; respective areas
.35,.3375,.34, above current lambda^2. EVERY candidate rejected
by an explicit integer circle direction (1,m), m=-4..4,
rational gamma with occupied length>1/2. Smallest witness
241/480. circle-witnesses.json complete; verify.py independently
reconstructs class and exact interval intersections, no floats.
The open-arc constant-slope check uses strict membership, not
boundary allowance. No LP needed for these shapes.

This is a theorem for the exact bounded shape class, not all
two-band models, nonlinear strips, or arbitrary piecewise
measurable heights. Prior torus affine-circle theorem:
Dot-4c-DFlow-Torus-Box-Height-2026-12-25,
manifest 1c8188774e8565597d436d9bbd7645ed215a10527613d404c5b78b1b53325ea9.
AMS paper compiled; exact independent replay PASS.
No Lean claim, no unrestricted 4c bound or priority claim.
