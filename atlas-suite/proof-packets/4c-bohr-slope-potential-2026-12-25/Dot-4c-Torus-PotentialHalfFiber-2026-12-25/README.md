# Continuous torus potentials: common convex cube barrier and exact half-fiber lift

Analytic theorem with finite group controls. No global 4c bound, no coefficient gain, no Lean. This complements finite potential capacity equality and the independent offset carry-free obstruction.

A proper AP in T^n=R^n/Z^n means x+z=2y and x!=z. Thus a step of order2 is excluded (repeated endpoints). Let U be open and F:U→R continuous, with F(x)+F(z)>2F(y) for each proper AP in U.

## 1. Half-period equality

If x,y in U satisfy 2x=2y, then F(x)=F(y). Indeed if x!=y choose arbitrarily small nonzero h with x+-h,y+-h in U and all the projected endpoints distinct. The endpoints x+-h and center y form a proper AP, hence F(x-h)+F(x+h)>2F(y); reverse x,y. Take h→0 by continuity to obtain both nonstrict comparisons. This is not strict inequality with a repeated endpoint; only proper APs have been used.

## 2. Full common cubes with additive label/local potential

Fix odd q and labels A subset (Z/q)^n. Consider open cells (a+(-r,r)^n)/q, 1/4<r≤1/2, U their union, with
 F((a+v)/q)=f(a)+phi(v)
for a common continuous local function phi. Each cell individually contains every ordinary proper AP among its points, so phi is strictly midpoint convex on the open cube. Continuity implies strict convexity along any nontrivial line segment: midpoint convex plus continuity gives convexity, and equality at any interior convex combination would imply affinity on the whole segment, contradicting strict midpoint convexity.

Suppose distinct a,b satisfy 2(a-b)=k mod q for k in {-1,0,1}^n. Because q is odd, k!=0. There is a nonempty open cube intersection of offsets v,w with v-w=-k/2, since every coordinate shift magnitude ≤1/2 and 2r>1/2. Then x=(a+v)/q and y=(b+w)/q satisfy 2x=2y in T^n, and are distinct since their open cells are disjoint. By half-period equality,
 phi(v)-phi(v+k/2)=f(b)-f(a)
for all v in that open intersection. But vary v along the nonzero direction k on a small open segment. For a strictly convex real function along a line, increments over any fixed positive distance are strictly increasing whenever both endpoints remain in the interval. This follows directly from strict chord-slope inequalities (or by subtracting secant comparisons in the overlapping case). Therefore the displayed difference cannot be constant on an open line segment. Contradiction.

Thus the doubled label set 2A is independent in the king-difference graph: distinct points may not differ by a vector in {-1,0,1}^n. Every translate of {0,1}^n contains at most one 2A point. Count incidences across all q^n translates: each selected point occurs exactly 2^n times, hence |A|2^n≤q^n. Total U volume = |A|(2r)^n/q^n ≤r^n≤2^-n. This applies even when label f is arbitrary nonseparable and actual carry APs are considered. For r≤1/4 the trivial cell density ≤(2r)^n≤2^-n, so changing common full cube width cannot beat the 2^-n volume ceiling with this additive common local potential architecture. No assertion for label-dependent phi, noncube shapes, or proper partial cells.

## 3. Exact half-fiber quotient mechanism

For general U open and F as first paragraph, let pi be doubling, K=ker(pi)=(Z/2)^n, V=pi(U). Half-period equality makes G(z)=F(x) well-defined for z in V and any x in U with pi(x)=z. It is continuous by local inverse charts of the finite covering, and locally strictly midpoint convex on V because on a sufficiently small neighborhood choose a single inverse chart into U.

For each z choose one lift l_z in T^n (not necessarily in U), and define the nonempty support E_z={k in K:l_z+k in U}. If z1,z2,z3 form a proper quotient AP, t=l_z1+l_z3-2l_z2 lies in K. The AP admits lifts in U iff
 t in E_z1 + E_z3
because 2E_z2={0} and K has exponent2. The lift has distinct endpoints because quotient endpoints are distinct. Whenever a lift exists, G has positive midpoint defect there.

If both endpoint supports have more than |K|/2 elements, their sum is all K (for every t, E_z1 intersects t-E_z3). Thus the region V_heavy={z:|E_z|>|K|/2} is itself potential-realizable with G, regardless of its midpoint support. Measurable volume obeys
 |U| = integral_{T^n} |E_z|/2^n dz ≤ (1/2)(1-|V_heavy|)+|V_heavy|,
hence |V_heavy|≥max(0,2|U|-1). This only constrains density >1/2 and is not sufficient for an exponential-rate bound in n.

Conversely if V admits a continuous strict proper-AP potential G, its entire preimage under doubling admits G∘pi: a proper AP cannot project constantly because that would force its step to have order2 and its endpoints to coincide. Since quotient doubling preserves Haar measure, full preimages give no volume gain by themselves.

The exact constructive remaining branch is partial support design E_z preventing lifts of troublesome quotient APs via the specified defect t, whilst retaining large average support. A fixed common subspace K0 subset K and all support fibers exactly one full K0 coset merely factors through the torus quotient T^n/K0: retaining entire preimages preserves Haar density, and the potential descends by the same half-period equality. More complicated varying/correlated supports remain open; no claimed construction.
