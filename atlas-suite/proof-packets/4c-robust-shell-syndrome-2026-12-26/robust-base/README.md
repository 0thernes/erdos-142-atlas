# Constant-fraction AP repair obstruction in central full digit norm shells

26 December 2026 UTC, private analytic research. This addresses ARBITRARY proper subsets of a central complete full-digit norm shell, rather than only existence of one carried AP or selected extra-score fibre. It does NOT give exponential density loss, a new global C4c bound, or immunity to substantial proper thinning.

## Main statement

Let B→∞ through even integers, n/log B→τ∈(0,∞), integer center m∈[0,B), and uniform normalized digit score F_B(x)=(x−m)^2/B², mean μ_B. Fix K<∞ and integer Q with

 |Q/B²−n μ_B| ≤ K sqrt(n).

Let A be the full centred norm shell of n base-B digits, interpreted as ordinary integers in [0,B^n). There is δ=δ(τ,K)>0 such that, for all sufficiently large B under these limit hypotheses, every 3AP-free subset of A has cardinality ≤(1−δ)|A|. Constants can be chosen uniformly in varying center m. No selected rare norm layer, scattered support, arbitrary parity score, or unrestricted AP-free family is claimed.

We prove lower proper AP count Ω(B^(2n−6) n^(−3/2)) and upper summed squared degrees O(B^(3n−10) n^(−5/2)), then Cauchy–Schwarz. All main estimates below analytic under stated aspect hypotheses; independent finite controls check actual ordinary carry counts and moment identities, not local-limit asymptotics.

## 1. Exact signed carry matrices

Write all digits least significant first. For ordinary AP X+Z=2Y, digit relation is x_i+z_i−2y_i=B c_(i+1)−c_i, with initial and terminal carry c_0=c_n=0. If input c∈{−1,0,1} and free digits x,y uniform independently in [0,B), define z as the representative 2y−x−c mod B and d=(x+z−2y+c)/B. Then d∈{−1,0,1} (2y−x−c lies in [−B,2B−1]) and relation exact. Conversely any AP has this unique sequence by induction. Thus T0, the number of ordered triples (including X=Y=Z), all with exact norm Q, is

 T0 = B^(2n) ∫_[0,1]^3 e(−Q(t1+t2+t3)) [M_B(t)^n]_(0,0) dt,

where e(t)=exp(2πit) and M_B(c,d;t)=B^(−2) sum over free x,y with outgoing carry d of e(t1(x−m)^2+t2(y−m)^2+t3(z−m)^2). At t=0 the 3×3 matrix P_B is row stochastic; entrywise |M_B(t)|≤P_B. All transitions become positive as B grows. The limit P has identical rows π=(1/4,1/2,1/4) indexed d=−1,0,1: with free normalized x,y∈[0,1], d=+1 if 2y−x<0, d=−1 if 2y−x>1, each triangular region has area1/4. Boundary lines have zero measure, c/B tends0. Hence P_B primitive for large B; unique stationary row π_B→π, eigenvalue1 simple and remaining eigenvalues tend0.

For squared degree counts, use TWO such APs sharing a vertex. State is pair of signed carries with initial/final pair (0,0). For shared midpoint the three independent free digits are y,x,x', and z=2y−x−c+Bd, z'=2y−x'−c'+Bd'. For shared first endpoint the free digits are x,y,y', with z=2y−x−c+Bd, z'=2y'−x−c'+Bd'. In either case the 9×9 transition matrix M_B^(2)(t) uses normalization B^−3 and the five character frequencies of the five distinct role-variables (they may coincide as actual integer words; the roles remain separately scored). Its row sums at zero equal one: every triple of free digits determines both next carries uniquely. Fourier coefficient with all five target scores Q counts all ordered pairs of APs sharing that role, including identical APs, swapped endpoints, or trivial APs. There is no distinctness restriction in this UPPER bound. We do not assert that all nine pair transitions have positive limiting mass: in particular shared midpoint cannot have opposite nonzero outgoing carries on an open cell. We need only outgoing pair (0,0), which from every input has a common open feasible subset, explicitly every free digit in [3B/8,5B/8] gives 2y−x−c∈[B/8−1,7B/8+1]⊂[0,B) for B≥16, simultaneously for both pair configurations and every input carry. Each such integer digit interval has at least B/4−1≥3B/16 points, so outgoing zero-zero probability ≥(3/16)^3. This is a uniform positive lower bound without pair irreducibility.

## 2. Uniform finite rational localization, any fixed aspect τ>0

Here is an elementary multivariable localization with constants depending on a fixed amplitude threshold, not on B or m. It applies to the matrices just defined (and scalar uniform single-square law). Any transition region in free normalized variables is cut out by one or two affine strip constraints 0≤z<B (or z'), with slopes bounded absolutely. Divide each free digit interval into K0 comparable grid intervals, with K0 fixed sufficiently large depending on ε. Lattice points in boxes touching transition boundary planes have total normalized mass O(1/K0)+O_{K0}(1/B), uniformly in carry constants; each plane with a nonzero bounded coordinate coefficient meets O(K0^(d−1)) boxes, d≤3. Thus if an entry has modulus≥ε, some fully contained grid box has normalized phase average at least ε/2 (after choosing K0; box side lengths comparable B). Its phase is a quadratic polynomial in d free integer coordinates with arbitrary linear/constant coefficients.

For a rectangular multivariate quadratic phase with normalized sum magnitude≥ε', every diagonal coefficient a and cross coefficient b localizes to a rational with bounded denominator and scaled distance O(B^−2). To see this, fix all but one coordinate (diagonal) or two coordinates (cross) by triangle inequality preserving at least ε' average in a slice. In one dimension differencing the quadratic (linear term irrelevant) bounds squared normalized modulus by a constant times

  B^−1 + B^−2 sum_{h=1}^{O(B)} min(B, 1/(2||2 a h||)).

For a two-dimensional slice with side lengths L1,L2 comparable B, apply Cauchy–Schwarz in first variable, expand the square in second, and sum the resulting geometric progression in first. The bound is

  L2^−1 + (2/(L1 L2)) sum_{h=1}^{L2−1} min(L1,1/(2||b h||)).

It depends on b only, not the diagonal terms. If either displayed nontrivial sum divided by B² stays bounded below, Dirichlet approximation of its coefficient θ with q≤B^(3/2) and |β|=|θ−p/q|≤1/(q floor(B^(3/2))) forces bounded q. Indeed in blocks of ≤floor(q/4)+1 successive h the fractional parts θh have separation ≥1/(2q) for large B (coprime rational separation minus approximation error); summing distance shells and O(1+B/q) blocks gives normalized O(q^−1+log(2q)/B+q log(2q)/B²), which tends0 for q→∞ in this range. For q bounded, nonmultiples of q have distance bounded below uniformly because |β|B→0. Multiples h=q j yield |β|q j without wrap for large B; if L=|β|B²→∞, their normalized sum is O((1+log L)/L) by splitting at j≈B/(q L) and summing the harmonic tail. This tends0. Thus q and L both bounded. For diagonal a, localize 2a and divide by2 modulo1; denominator remains bounded.

The transition quadratic coefficient maps are full rank over rationals, independently of incoming/outgoing carries and m. For single AP use free coordinates x,y and z=2y−x+k0: coefficients (t_x+t_z,t_y+4t_z,−4t_z) of x²,y²,xy (invertible map). Shared midpoint use free x,x',y and coefficients
 (t_x+t_z, t_x'+t_z', t_y+4t_z+4t_z', −4t_z, −4t_z')
of x²,x'²,y²,xy,x'y. Shared endpoint use free y,y',x and coefficients
 (t_y+4t_z, t_y'+4t_z', t_x+t_z+t_z', −4t_z, −4t_z')
of y²,y'²,x²,xy,xy'. Both invertible over Q; no xx' or yy' cross term needed. No invertibility modulo even denominators is assumed: rational recovery has finitely many preimages, and the major-arc covariance uses continuous full rank. For scalar single square coefficient map is identity. Thus any matrix entry of magnitude≥ε forces the entire frequency vector within O(B^−2) of one rational vector from a FINITE set (take common denominators and solve the full-rank systems including finitely many bounded integer lifts on the unit torus).

Consequently for any fixed ρ>0 we can choose finite rational frequency centers and scaled radius U such that outside these O(B^−2) coordinate arcs the maximum row sum of absolute entries is ≤ρ for each matrix. Choose ρ sufficiently small that τ log(1/ρ)>11 (larger than maximal frequency dimension factor 2*5=10). Since n/log B→τ, the entire minor-arc integral in each dimension p≤5 is O(ρ^n)=o(B^(−2p) n^(−p/2)). No density-complement bound or stronger aspect condition is used: full-digit rectangular sums allow arbitrarily low fixed threshold with finite localization constants. All arcs, once B large, are mutually disjoint after merging duplicate rational centers.

## 3. Uniform major-arc upper bounds (including pair matrices)

Consider any rational vector t0 with common denominator q fixed, and t=t0+u/B², |u|≤U. For a transition of positive limiting volume, function vector F=(normalized centered squares of the role-digits) on its normalized open region has positive definite covariance. Indeed for any nonzero coefficient vector v, polynomial v·F cannot be constant on any open region since the quadratic coefficient maps just displayed have full rank. For the scalar law same nonconstant quadratic fact applies. Covariance lower bound is uniform over center m/B∈[0,1] by compactness and the finite fixed limit regions. Restrict attention to outgoing d=0 for single AP or (0,0) for each paired AP; this region has fixed positive open volume from every input. (For scalar law use entire interval.) The restriction avoids needing any covariance claim for vanishing pair transitions.

On this one transition, let W,W' be independent uniform free lattice points in the region. Its probability is bounded below independent of B. Its character average is C(t)=E e(phase); the identity 1−|C|²=E[1−cos(2π(phase(W)−phase(W')))] has nonnegative integrand. Restrict to W,W' agreeing mod q in each free coordinate, so rational phase differences cancel EXACTLY (m and all carry constants integers). Each fixed residue grid converges after normalization to the same region law, uniformly along subsequences of m/B, input, and q in the finite set. Therefore these within-residue pairs have

 E[1_same-residue (u·(F(W)−F(W')))^2] ≥ c_q ||u||²

for large B, by uniform positive-definite covariance and positive probability of same residues. For sufficiently small |u|, the bounded score range ensures 1−cos ≥ constant times squared argument, giving |C(t)|≤1−c'_q||u||². Every OTHER matrix entry is simply bounded by its transition probability. Thus ROW norm of entire matrix ≤1−c''||u||² since the selected transition has positive probability. This holds for all input rows, for all rational centers in finite localization, without needing any unit-eigenvalue classification for upper bounds.

For scaled offset u in compact annulus u0≤||u||≤U, the same selected entry has a uniform gap in normalized modulus: otherwise pass along subsequence with m/B, u, and integer residues m,B modq fixed/convergent. The limiting phase average within a positive-mass residue class would have unit modulus. The continuous polynomial u·F is nonconstant on an open region by full rank, and cannot have constant phase there (continuous polynomial with phase constant on open set must itself be constant there). Contradiction by triangle equality. Thus row norm≤1−c on this annulus. Integrate matrix powers over arcs in p dimensions; scaled u has Jacobian B^(−2p). Small arc bound exp(−c n||u||²) and annulus exponentially small give total major upper O(B^(−2p)n^(−p/2)); minor already negligible. Constants uniform center and all t. This proves

  |A|=O(B^(n−2)n^(−1/2))              (scalar p=1),
  T0=O(B^(2n−6)n^(−3/2))              (single p=3),
  paired midpoint and endpoint counts each O(B^(3n−10)n^(−5/2)) (p=5),

without asserting every score target has positive probability.

## 4. Single AP lower bound: no extra unit-gauge rational centers in even radix

Fix a rational major center t0, pass to subsequence with B,m modulo common denominator q fixed. At u=0 the limiting single-AP matrix L(t0) has entries π_d times the average of its rational polynomial phase over all free-digit residue pairs modq, equally weighted by equidistribution in each open transition polygon. Thus |L_(c,d)|≤π_d. If spectral radius=1, take eigenvector h with max coordinate modulus1 and eigenvalue modulus1. Triangle equality in a max row forces all |h_d|=1 and |L_(c,d)|=π_d, since π_d strictly positive. Repeating in every row forces EVERY rational phase average unit modulus (indeed phase gauge λ h_c/h_d). Hence each transition's rational phase constant on ALL x,y residues, equivalently on all integer x,y.

Write x'=x−m,y'=y−m,z'=2y'−x'+k0 with k0=Bd−c. The polynomial modulo 1 is

  (t1+t3)x'^2+(t2+4t3)y'^2−4t3 x'y'−2t3 k0 x'+4t3 k0 y'+t3 k0².

At c=d=0 (k0=0), varying x'=0,1, y'=0,1 gives t1+t3∈Z, t2+4t3∈Z, 4t3∈Z. At c=−1,d=0 (k0=1), first-x difference forces 2t3∈Z. Modulo the integer torus the only possibilities are origin or t0=(1/2,0,1/2). At the latter all nonconstant polynomial terms are integers and constant phase is (−1)^k0=(−1)^c since B even. Thus L has rows (−1)^c π, rank1 with sole possible nonzero eigenvalue sum π_c (−1)^c =0. Spectral radius0. Therefore origin is the ONLY possible rational major center with spectral radius1 for even bases. No omitted parity phase survives.

For every nonorigin center there are finitely many possible limiting matrices (integer residues finite), each spectral radius<1. By finite-dimensional power convergence choose a fixed integer power and uniform strict infinity-norm contraction for each, or take a common larger power for the finite list. Continuity and discrete convergence ensure the same for actual matrices in sufficiently small scaled neighborhoods u. Thus products exponentially small there; remaining annulus handled §3. Nonorigin contributions are o(B^−6 n^−3/2), with no hidden cancellation assumption.

## 5. Origin spectral expansion and exact positive Gaussian local limit

Use normalized square scores F_B∈[0,1] and center the matrix by
 C_B(u)=e(−μ_B(u1+u2+u3)) M_B(u/B²).
At zero C_B=P_B. Because P_B→rank-one positive P with eigenvalue1 simple and other eigenvalues0, for a fixed sufficiently small complex neighborhood of u=0 there is a simple analytic leading eigenvalue λ_B(u), λ_B(0)=1, and spectral projector Π_B(u), uniformly bounded derivatives of both and uniformly contracting complementary powers. These elementary finite-dimensional perturbation facts follow by resolvent contours around disjoint disks containing 1 and 0: matrix entries and derivatives converge at zero and are uniformly bounded on a complex neighborhood since scores bounded. Choose fixed radii less than1/3, and for u sufficiently small all spectra remain within the disks by continuity and uniform resolvent bounds. Matrix powers equal λ^n Π plus a contour-bounded O(r^n) with fixed r<1 on complementary spectrum.

Conditional on each input carry c, the free x,y are independently uniform on [0,B). For each y, x↦z modulo B is a permutation, so z also uniform and (y,z) independent. Thus all three marginal centered scores have mean zero EXACTLY for every state. Consequently first matrix derivative C'_B(0)1=0 in any direction. With stationary row π_B and right eigenvector h_B(0)=1 normalized π_B h_B(u)=1, eigenvalue first derivative is zero, and differentiating eigenvector equation gives (I−P_B)h'_B(0)=0, π_B h'_B=0, hence h'_B=0. Second directional derivative is therefore

 λ''_B(0)[v,v] = π_B C''_B(0)[v,v] 1
              = −4π² E_{stationary}[(v·(F−μ_B))²].

This is within-step covariance Σ_B. No independence across carry states assumed; exact conditional means make temporal covariance correction vanish in this derivative. Uniform variance of normalized centered square bounded away from zero for m/B∈[0,1] by ordinary uniform digit convergence to continuous uniform law. x,y independent and y,z independent conditionally. For x,z conditional on x,c, as uniform y varies, z covers exactly the parity class z≡−x−c mod2 with equal weights (B even). Each parity conditional normalized-square mean differs from μ_B by O(1/B), uniformly in center, by adjacent-pair Lipschitz or Riemann estimate. Thus Cov(x-square,z-square)=O(1/B). It follows Σ_B=v_B I+O(1/B) off-diagonal, uniformly positive definite for large B, with v_B varying continuously in the center limit.

Uniform third derivatives give
 λ_B(u)=1−2π² u^T Σ_B u+O(||u||³),
 and |λ_B(u)|≤exp(−c||u||²) for sufficiently small real u. In the coefficient integral substitute u=v/sqrt(n), factor e(−(Q/B²−nμ_B)(u1+u2+u3)). Along any subsequence, extract limits m/B and (Q/B²−n μ_B)/sqrt(n)∈[−K,K]. The integrand of scaled leading term converges to

 π_0 exp(−2π² v^T Σ_* v) e(−v·D_*),

where π_0=1/2 and D_* is the three-vector of the limiting normalized target deviations. Domination by exp(−c||v||²) from the leading eigenvalue bound, uniform projector control, and negligible complementary powers gives origin integral asymptotic to

 B^(−6) n^(−3/2) π_0 (2π)^(−3/2) (det Σ_*)^(−1/2) exp(−D_*^T Σ_*^(−1) D_*/2).

This is strictly positive, bounded away from zero over the compact center/deviation limits with uniformly PD Σ_*. Thus a uniform lower Ω(B^−6 n^−3/2) follows by subsequence contradiction. Combining minor and nonorigin bounds establishes actual ordered count

 T0 ≥ c_K B^(2n−6)n^(−3/2).

This is not a heuristic Gaussian approximation: each rational center, exact parity obstruction, initial/final carry state and minor arc is accounted for. Uniformity in K finite and τ positive fixed follows from the above compactness and threshold choices.

## 6. Proper thinning by second degree moment

Trivial triples X=Y=Z number exactly |A|=O(B^(n−2)n^−1/2), negligible versus T0 by ratio O(n B^(4−n))→0. Every nontrivial integer 3AP has unique midpoint and two ordered endpoint orientations, so unordered proper count T≥c B^(2n−6)n^−3/2.

Let m_y count ordered APs centered at y and e_x ordered APs with first endpoint x, excluding diagonals. For unordered hypergraph vertex degree d_x=m_x/2+e_x. The two paired transfer upper counts INCLUDE all overlaps and identical/diagonal APs, so dominate the required squared sums:
 sum m_y², sum e_x² ≤ C B^(3n−10)n^−5/2.
Therefore sum d_x² ≤ C' B^(3n−10)n^−5/2.

If deletion set D0⊂A destroys every AP, then T≤sum_{x∈D0} d_x. Cauchy–Schwarz gives T²≤|D0| sum_A d_x². Inserting the lower T and upper degree moment yields |D0|≥c' B^(n−2)n^−1/2. Comparing with the scalar upper |A|≤C B^(n−2)n^−1/2 proves |D0|/|A|≥δ>0. Equivalently no subset retaining >1−δ of central shell is AP-free.

This robustness theorem is for arbitrary deletions, not just deleting whole parity fibres, and counts all proper APs rather than the rare rectangle family. Nevertheless δ is a constant, not exponential loss; it does not improve an asymptotic Behrend coefficient or resolve existence of a substantial AP-free partial shell. Iterating over many subblocks is not justified at the relevant n proportional to log B, since the local-limit argument explicitly needs block length comparable to log radix. No such amplification is claimed.

## Evidence scope

All analytic steps above are independent of the exact finite diagnostic. verify.py checks ordinary carry transitions against direct integer AP counts, pair counts including overlaps, rational coefficient-gauge candidates for small denominators and exact centered digit covariances. It also enumerates finite central norm-shell hypergraphs and deletion lower ratios T/(max degree) and T²/(sum degrees² |A|). The observed ratios are not used to assert limiting values. No full Lean or external independent verification claimed.

Independent internal analytic reviewer (26 December UTC) inspected §§1–6 and reported PASS without material gap: signed carry matrix, pair degrees including overlap, uniform differencing/bilinear localization and same-residue covariance, finite rational gauge exclusion, centered eigenvalue derivative, Gaussian lower and Cauchy deletion. This is not external peer review or full Lean. Stronger draft refinements separated in Dot-4c-Central-Norm-Robust-Refinement-2026-12-26; their independent review was pending at this base checkpoint; the companion now records the subsequent review of sections 7–8.
