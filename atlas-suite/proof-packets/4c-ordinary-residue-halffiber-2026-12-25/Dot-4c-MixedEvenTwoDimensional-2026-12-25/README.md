# Explicit mixed-even 2D construction: area 127/448 and rigorous all-N transfer

Constructive analytic theorem with exact finite controls. Independently yields a Behrend-type coefficient better than the classical 2*sqrt(2), but weaker than the current Gu continuous construction benchmark. No record or novelty-priority claim; no Lean.

## 1. Actual open set and exact area

Use coordinates (x,v) on T², root representative 0<x<3/4. Choose b=7/12, a=(1-b)/2=5/24.

Low branch (0<x<1/2): retain v in the ordinary circle interval I_x centered 0 of length ell(x)=a+b*x. Let w be the centered real representative of v, so |w|<ell(x)/2≤1/4.

High branch (x=1/2+u, 0<u<1/4): retain v whenever 2v mod1 belongs to the circle interval J_u centered 1/2 of length H(u)=min(1/2,b*(1-2u)). Let w be the representative of 2v in (1/4,3/4). This high fiber is the FULL preimage under doubling, not one inverse branch; Haar measure equals H(u).

The resulting K is open. Its exact area is
 low integral = a/2+b/8 =17/96;
 high threshold u0=(1-1/(2b))/2=1/14;
 high integral = integral_0^(1/14) 1/2 du + integral_(1/14)^(1/4) b*(1-2u) du =143/1344.
Thus |K|=381/1344=127/448.

For the same family b in [1/2,1], a=(1-b)/2, the exact total area is 1/2-(3b+1/b)/16 with optimum b=1/sqrt(3), value 1/2-sqrt(3)/8. This is an elementary continuous parameter family; the rational choice is used for exact receipts.

## 2. All negative root carries excluded

Suppose X,Z,Y in K form a torus midpoint relation X+Z=2Y. Their root representatives x,z,y in (0,3/4) give integer k=x+z-2y in {-1,0,1}. If k=-1, y=1/2+u is high, and x+z=2u<1/2 implies both endpoints low. Their tail torus sum lies in the open interval centered0 of length
 ell(x)+ell(z)=2a+2bu=1-b+2bu.
Indeed the two low real reps lie in the half-length intervals and their sum lies strictly within the corresponding open interval. The doubled midpoint tail lies in J_u centered1/2 of length H(u)≤b-2bu=1-(ell(x)+ell(z)). These two open circle intervals are disjoint even in the equality case: half-lengths sum≤1/2 and centers are opposite. This contradicts midpoint relation in the tail. Thus k=-1 impossible, including repeated root coordinate endpoints (actual tail relation still excluded).

## 3. Trimmed global height and all AP cases

Fix small epsilon>0. Trim the root intervals by epsilon at each endpoint and seam, and trim each allowed tail representative interval by epsilon at its endpoints. Denote compact retained set K_epsilon (using nonstrict trimmed inequalities); the high branch includes both preimages of its trimmed doubled interval. For epsilon sufficiently small it has positive area mu_epsilon, and mu_epsilon → |K| as epsilon→0 by monotone exhaustion. The root boundaries and tail interval endpoints are finitely many graphs, hence null; no loss of positive area in the limit.

Define nonnegative bounded height F(X)=x(X)^2+rho*w(X)^2 with rho=epsilon^2/2 for epsilon≤1/16. For any torus AP X,Y,Z in K_epsilon, write D_x=x(X)^2+x(Z)^2-2x(Y)^2 and D_w similarly. All w are in (-1/4,3/4); hence D_w≥-9/8.

- Positive root carry k=1: writing m=(x+z)/2=y+1/2 gives D_x=2y+1/2+(x-z)^2/2≥1/2. Thus D= D_x+rho D_w ≥1/2-9epsilon^2/16>epsilon^2.
- Ordinary root k=0, but branches not all same: endpoints must lie in different branches, because an ordinary midpoint between two points in a single root interval remains in that interval. Trim separation gives |x-z|≥2epsilon, hence D_x=(x-z)^2/2≥2epsilon^2. Thus D≥ (2-9/16)epsilon^2>epsilon^2.
- Ordinary root and all same branch: their tail torus AP remains a torus AP after applying the common integer multiplier m=1 (low), m=2 (high). All three representatives w lie in ONE interval of width at most 1/2 (low centered0, high centered1/2), and actually strictly less at trimmed boundaries. Thus the integer w_X+w_Z-2w_Y in (-1,1) equals zero. Then D=(x-z)^2/2+rho*(w_X-w_Z)^2/2≥0. If D=0, all three representatives coincide in root and transformed tail, since both real midpoint relations hold. In the low branch the original endpoints coincide. In the high branch 2h_2=0 modulo1 and h_1=0, where h is the original torus step, so again X=Z (the step may have order2, but the proper-AP definition excludes repeated endpoints). Hence every proper AP has STRICT positive defect. The tube estimate below nevertheless counts all near-zero step preimages without assuming injectivity.

Thus every proper AP has strictly positive height defect globally, with uniform gap epsilon² on positive-carry or mixed-branch exceptions. This checks both exceptional types, not just same-branch local convexity. Within each retained branch chart the Hessian is positive-definite diag(2,2rho*m²).

## 4. Uniform fixed-midpoint step-volume estimate

Fix Y in K_epsilon. For 0<v<epsilon², D_Y(h)≤v implies only the ordinary same-branch case, and
 |x(Y-h)-x(Y+h)|≤sqrt(2v),
 |w(Y-h)-w(Y+h)|≤sqrt(2v/rho).
The first difference is congruent to -2h_1 modulo1. The second to -2m h_2 modulo1 where m is the branch of Y (1 or2). These multipliers preserve Haar measure on the circle in the preimage sense. For any bound s>0, probability that an integer-multiple circle coordinate has some representative of absolute value≤s is ≤min(1,2s)≤2s. The two coordinate conditions therefore bound the step volume by 8v/sqrt(rho). This counts the possible high-branch half-period zero steps correctly; volume bound does not require injectivity.

For v≥epsilon² use total measure1 ≤ v/epsilon². Hence for every v>0 and every Y, the sublevel step volume is ≤ C_epsilon v, with C_epsilon=max(8/sqrt(rho),1/epsilon²). This is the d/2 exponent for d=2.

## 5. Rigorous all-N transfer (fixed-block height method)

For fixed epsilon, write mu=|K_epsilon| and H0=sup F, C=max(C_epsilon,1). For N positive and j product copies of K_epsilon, choose theta,xi independently Haar-uniform in T^(2j); map n to n*theta+xi. Retain n in [1,N] if its image is in K_epsilon^j. Expected retained count N*mu^j. Sort by sum of j heights into half-open bins of width eta=(4C)^(-1) N^(-1/j). For each proper integer AP n-r,n,n+r, the image midpoint and step r*theta are independent Haar (translation xi and nonzero integer multiplication preserve Haar). If all three images retained in one bin, total height defect ≤2eta, each copy nonnegative and hence ≤2eta. The probability is bounded by mu^j [C*2eta]^j = mu^j*2^(-j)/N.

There are at most N² such APs. Delete one vertex from each monochromatic AP (deleting cannot create new APs); expected surviving total ≥ N*mu^j*(1-2^(-j)) ≥ N*mu^j/2 for j≥1. Some choice attains this, and one of at most 1+jH0/eta bins contains at least N*mu^j/[2(1+jH0/eta)] points and is AP-free. Thus for every sufficiently large N, choose j nearest positive integer to sqrt(log2 N / log2(1/mu)), obtaining
 log2(N/r3(N)) ≤ 2 sqrt(log2(1/mu)*log2 N) + O_epsilon(log log N).
The limsup as N→infinity, then epsilon→0, gives the unconditional bound
 C4c ≤ 2 sqrt(log2(448/127)).
This uses the fixed-block affine-line / layer alteration mechanism appearing in Gu's source proof, with a different explicit simple block. Source: https://github.com/FireflySentinel/optimization-constants-llm-experiment/blob/313f0c257094b1c48ebd01b0a9d8598ae73de5a9/behrend-constant/PROOF.md (Sections 6–7). The proof above is self-contained.

The coefficient is strictly below 2 sqrt(2) since 127/448>1/4, but above Gu's approximately 2.5053 because sqrt(127/448)<0.58051804. This is a real all-N construction, not a new best result or a sub2 bound. It shows concretely that the even-folding mechanism can beat the odd-only volume ceiling in small dimension. Any further gain needs more powerful correlated geometry or higher-dimensional recursive state.
