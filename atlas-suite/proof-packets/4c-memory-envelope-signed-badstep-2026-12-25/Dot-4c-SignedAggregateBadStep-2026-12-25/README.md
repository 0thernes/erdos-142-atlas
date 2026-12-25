# Integrated bad-step obstruction for signed scalar product-height alteration

Analytic route-specific theorem. No global 4c result, no no-go for arbitrary signed potentials or alternative selection/deletion, no Lean.

Let K subset T^d be measurable with Haar measure mu>0, and F:K→R a bounded measurable scalar height. Let nu be the subprobability law on R² obtained by taking independent Haar-uniform midpoint Y and step h in T^d, retaining the triple only when all Y-h,Y,Y+h in K, and mapping to increments
 A=F(Y-h)-F(Y), B=F(Y+h)-F(Y).
Thus total mass ≤mu. The law is invariant under coordinate swap (h→-h).

Assume there are p,q in R², constants c,r>0, with p_1+p_2=D_+>0 and q_1+q_2=D_-<0, such that nu dominates c times planar Lebesgue measure on each square p+[-r,r]^2 and q+[-r,r]^2. By swap symmetry it also dominates on the swapped squares. This is a genuine nondegeneracy hypothesis on the integrated increment law, not just existence of signed defects. A sufficient common smooth circumstance is a rank-two C¹ increment map at one open retained triple of positive total defect and one of negative total defect: the submersion theorem supplies local charts and a positive-volume transverse neighborhood, producing the square domination. The theorem does not assume all signed heights satisfy it.

## 1. Explicit convolution lower bound

Let j=2m be even. Choose n nearest integer to m*(-D_-)/(D_+-D_-), so 0≤n≤m. Take n pairs of increment-square centers (p,swap(p)) and m-n pairs (q,swap(q)). Their j-vector sum is a diagonal residual W=(w,w), where w=n D_+ +(m-n)D_-, and |w|≤ (D_+-D_-)/2 =R.

Assume j≥4R/r. Shift every selected square center by -W/j, obtaining centers a_1,...,a_j with sum zero, each within sup norm r/4 of its original center. Take first j-1 increments within the smaller squares a_i+[-r/(8j),r/(8j)]². Their cumulative deviation from centers has sup norm <r/8. Each such square is inside its original domination square. Its measure is r²/(16j²), so independence gives probability at least [c*r²/(16j²)]^(j-1) of those first choices, in the subprobability retained-triple law.

For 0<eta≤r, after those choices take the last increment in the square centered at minus their sum, with sup radius eta/4. That square is contained in the last original domination square: its center differs from a_j by <r/8, a_j differs from its original center by ≤r/4, and its radius ≤r/4, total <r. Its measure is eta²/4, so conditional mass ≥c eta²/4. All j increments now sum to a vector with both absolute coordinate values ≤eta/4.

Consequently
 nu^{*j}([-eta/4,eta/4]²)
 ≥ [c*r²/(16j²)]^(j-1) * c*eta²/4.
This is a lower bound on the actual integrated same-small-increment event; the product subprobability already includes all j retained AP triples. No uniform midpoint/tube assumption is made.

## 2. Random layer offset and first moment

Aggregate the j scalar heights by summation. On the small-increment event, the three aggregate heights (endpoint, midpoint, endpoint) lie in an interval of length ≤eta/2: each endpoint differs from midpoint by at most eta/4. Partition real heights into half-open bins of width eta with a common independent uniform random offset modulo eta. Conditional on any such triple, the probability all three are in the same bin is at least 1-(interval length)/eta≥1/2. Boundary coincidences are null in the offset. Thus the probability of retaining a monochromatic AP, averaged over the independent offset and product midpoint-step law, is at least
 (1/2)[c*r²/(16j²)]^(j-1)*c*eta²/4.

Apply this to the usual random affine line n→n*theta+xi in the product torus. For every proper integer AP, midpoint and step are independent Haar, with independent copies across coordinates. There are floor((N-1)^2/4) positive-step APs in [1,N], at least N²/8 when N≥4. Expected retained points is N*mu^j. Expected monochromatic AP count is at least N²/8 times the preceding lower bound.

For j even comparable to sqrt(log N) and eta comparable to N^(-2/(d*j)) (fixed positive constants allowed), the log of the ratio of this EXPECTED AP lower bound to expected retained count is at least
 log N - O(j log j) + 2 log eta - j log mu,
which tends to +infinity because j log j and |log eta| are o(log N). Therefore the elementary first-moment estimate 'retained count minus one deletion per monochromatic AP' is vacuous at this width: its expected-count difference is negative eventually.

This is NOT a proof no large progression-free subset can be extracted, nor a bound on optimal deletion, nor a failure of every particular affine line or layer offset. It rules out the direct Gu-style aggregate scalar first-moment counting mechanism under the stated domination assumptions and independent random layer offset. Singular increment laws, genuinely one-sided defects, highly correlated products, selective subfibers, multi-score methods or other alterations are not constrained.

## 3. Exact controls

The finite checker validates balancing centers, shifted-square containment, residual sums, and rational layer-offset safe-length calculation across many exact rational choices. The asymptotic inequality is the analytic proof above, not inferred from finite experiments.
