# Cubic translated-fiber lift: short-step weighted Fourier obstruction

Analytic theorem, elementary complete cubic differencing, exact finite controls. Not Lean, no 4c solution. Scope: identical complete translated residual fibers, cubic translation f(u)=alpha u³, primes p≡1 mod3. Arbitrary partial fibers and other cubic primes are not covered.

Let p≥7 be prime with p≡1 mod3, alpha∈F_p nonzero, B⊂F_p, and
A={u+p v mod p²: v-alpha u³ mod p∈B, representatives 0≤u,v<p}.
Its density is delta=|B|/p. Suppose no periodic AP of step 1,...,D exists. Put K=min(D,floor(p/10)); if K=0 the bounds are vacuous. Choose a nontrivial cube root of unity zeta and t=(zeta-1)^(-1) mod p. This gives 3t²+3t+1=0. Define C=alpha(3t²-3t+1)=-6 alpha t ≠0.

## Explicit short-pair witness construction
For d=1,...,K with u=td mod p in J=[K,p-1-K], both u±d are ordinary low digits in range. Also u+d=zeta u mod p, so alpha(u+d)³=alpha u³. For any b∈B choose high digit v=alpha u³+b mod p and x=u+p v. The residual labels at x+d,x,x-d are b,b,b+Cd³, because alpha(u³-(u-d)³)=Cd³. Hence differences B-B avoid every Cd³ from the eligible d. Multiplicities are allowed: define W(z)=#{d∈[1,K]:td modp∈J,Cd³=z}. Then the weighted incidence sum over x,y∈B of W(x-y) is zero.

## Number of eligible d
The lattice Lambda={(d,u)∈Z²:u≡td mod p} has determinant p. Every nonzero lattice vector satisfies the positive definite form Q(d,u)=d²+3du+3u² congruent to zero mod p, hence Q≥p. Since Q≤4(d²+u²), shortest vector length lambda≥sqrt(p)/2. Elementary pigeonholing gives lambda≤2sqrt(p). Choose a shortest vector as a primitive basis vector; reduce the other basis vector's parallel projection to ≤lambda/2, with perpendicular component p/lambda. Fundamental cell diameter ≤1.5lambda+p/lambda≤5sqrt(p).

The rectangle of half-integer boundaries corresponding to d∈[1,K], u∈J has side lengths K,p-2K. Every point in its inner rectangle inset by 5sqrt(p) horizontally and vertically lies in a fundamental cell anchored at a lattice point of the original rectangle. Therefore the eligible count N satisfies
N p ≥ max(0,K-10sqrt(p))*max(0,p-2K-10sqrt(p)).
If K≥20sqrt(p) while K≤p/10, then p≥40000, K-10sqrt(p)≥K/2 and p-2K-10sqrt(p)≥p/2. Thus N≥K/4.

## Elementary incomplete cubic bound
For any cubic P(x)=a_3 x³+a_2 x²+a_1 x+a_0 with a_3 nonzero in F_p, let G=sum_x e_p(P(x)). Expanding |G|² by shifts h yields sum_h sum_x e_p(P(x+h)-P(x)). The h=0 term is p. Every h≠0 gives a quadratic with nonzero leading coefficient 3a_3 h (p≠3), whose complete sum has absolute value sqrt(p) by elementary quadratic Gauss identity. Triangle inequality gives
|G|²≤p+(p-1)sqrt(p)≤2 p^(3/2), |G|≤sqrt(2) p^(3/4).
No Weil theorem required.

For nonzero Fourier frequency xi, W transform is incomplete cubic sum restricted by d∈I=[1,K] and td∈J, leading coefficient -xi C nonzero. Expand both interval indicators by Fourier inversion. Each interval Fourier L1 norm is ≤p(2+ln p) (geometric progression bound p/(2|h|) for centered nonzero h, sum harmonic bound). The inner complete polynomial has the same nonzero cubic coefficient, linear term changed by the completion. Thus
max_{xi≠0}|hat W(xi)|≤sqrt(2) p^(3/4)(2+ln p)².
Parseval in the zero B-difference incidence bounds the main term N|B|²/p by this nonzero-frequency bound times |B|. For K≥20sqrt(p) we obtain
delta ≤ min(1,4sqrt(2) p^(3/4)(2+ln p)²/K).
No counting of distinct cubes is needed: W is nonnegative and supported on forbidden differences.

For growing p,D with p≤D^(4/3-epsilon) for fixed epsilon>0 and D<p² (necessary for nonempty periodic words), the density is polynomially small in D. If p≤10D then K approximately p/10 and the bound is O(p^(-1/4) log²p)=O(D^(-1/8) log²D) since p>sqrt(D). Otherwise K=D and p^(3/4)/D≤D^(-3epsilon/4). In either case K≥20sqrt(p) eventually. Thus this cubic full-fiber architecture cannot reach any finite square-root-log coefficient in the stated regime. For primes p≡2 mod3 the equal-neighbor cube-root mechanism is absent; no conclusion is asserted. Larger p, arbitrary f, partial residual fibers, or other nonlinear phase correlations are also not covered.

Finite controls use exact modular roots, positive definite lattice residues, direct short-pair APs, cubic differencing coefficients, and exact eligible counts at primes large enough that the analytic lower bound is nonvacuous. No numerical Fourier estimate substitutes for the analytic proof.
