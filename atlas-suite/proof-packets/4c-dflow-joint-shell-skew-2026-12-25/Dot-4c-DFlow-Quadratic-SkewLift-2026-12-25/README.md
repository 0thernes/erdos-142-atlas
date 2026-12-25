# Quadratic translated-fiber lift: short-cutoff Fourier obstruction

Analytic exact theorem and exhaustive small-instance controls. No Lean claim, no global 4c bound, no improved coefficient.

Let p≥5 be odd prime, alpha∈F_p nonzero, f(u)=alpha u² mod p, and B⊂F_p. Define the full translated-fiber subset A of Z/p² by
A={u+p v : 0≤u,v<p, v-f(u) mod p lies in B}.
Its cardinality is p|B|, periodic density delta=|B|/p. This is a nonlinear skew-product, not an independent digit alphabet box. The theorem assumes every translated fiber is complete and identical up to f; it does not apply to proper within-fiber choices or arbitrary f.

## Exact odd short-step pair obstruction
For D≥1 put K=min(D,floor((p-1)/3)), M=floor((K+1)/2), and S={-2 alpha d² mod p: d odd,1≤d≤K}. The elements are distinct, since all d≤p/3 and equality of squares implies d'=±d mod p. Thus |S|=M≥1.

For an odd d in this range choose ordinary low midpoint u=(p-d)/2; its two neighbors u±d stay within [0,p-1] (since 3d<p). For any b∈B choose v=f(u)+b mod p, and x=u+p v. Steps ±d preserve the high digit v, with no carry. Residual at x is b; residual at x+d is b because (u+d)²-u²=2ud+d²=0 mod p; residual at x-d is b-2 alpha d² because (u-d)²-u²=-2ud+d²=2d² mod p. If both b and b-2 alpha d² lie in B, the actual integers x-d,x,x+d all lie in A (and within the same high block), a forbidden step d≤D. Hence if A is D-safe then
(B-B)∩S=empty,
an ordinary difference-set avoidance condition. No relation among higher steps or wrapped APs is needed for this proof.

## Incomplete Fourier bound, with explicit constants
Write e_p(t)=exp(2πit/p), Fourier transform hat F(xi)=sum_x F(x)e_p(-xi x). At a nonzero frequency xi, hat 1_S(xi) is the incomplete quadratic sum over n=0,...,M-1, d=2n+1, with quadratic coefficient 8 alpha xi nonzero mod p. For any complete quadratic sum G= sum_{n mod p}e_p(A n²+C n), A!=0, direct square and change variables u-v,u+v (invertible since p odd) gives |G|²=p: sum over u+v vanishes except at u-v=0.

Let I={0,...,M-1}. For centered nonzero frequency |t|≤ (p-1)/2, its Fourier magnitude satisfies |hat I(t)|≤p/(2|t|) by geometric progression and sin(π|t|/p)≥2|t|/p. Thus sum_t |hat I(t)| ≤ M+p H_{(p-1)/2}≤p(2+ln p). Fourier expanding the interval indicator completes the quadratic sum; each complete component has magnitude sqrt(p). Hence
max_{xi !=0}|hat 1_S(xi)| ≤ sqrt(p)(2+ln p).
This is a direct elementary incomplete Gauss bound, not an appeal to an unverified estimate.

Since B differences avoid S, the incidence count sum_{x,y∈B}1_S(x-y) is zero. Fourier inversion gives main term M |B|²/p, and by Parseval the absolute nonzero-frequency contribution is at most sqrt(p)(2+ln p)|B|. Consequently
|B|/p ≤ min(1, sqrt(p)(2+ln p)/M).
This proves polynomial loss for any growing family with p≤D^(2-epsilon) for fixed epsilon>0, assuming nonempty periodic words: then D<p² (otherwise the period step is forbidden), so p>sqrt(D). If p≤3D, M is bounded below by an absolute constant times p for large D, so delta=O(log D /D^(1/4)); if p>3D, M is bounded below by a constant times D, so delta=O(log D /D^(epsilon/2)). In both regimes density is far below the finite square-root-log coefficient scale. This excludes the quadratic full-translated-fiber architecture over this cutoff/period range. If p>>D², the bound can be vacuous, and no conclusion is claimed.

## Full cyclic criterion and sharper special scope
If D ≥ (p²-1)/2, step symmetry covers every nonzero cyclic step modulo p². For a low residue AP of nonzero centered difference d, the carry c=(u_-+u_+-2u)/p belongs to {-1,0,1}. Each value occurs as u ranges over residues, because d∈[1,(p-1)/2] and the ordinary midpoint regions u<d, d≤u<p-d, u≥p-d are all nonempty. High-digit second difference is -c mod p. Thus residual difference satisfies
b_-+b_+-2b_0 = -c - 2 alpha d² mod p.
Conversely any such residual triple in B, with a selected c and d, determines a modular AP of encoded integers: their second difference is p(c+Delta_v)=0 mod p², and low difference is nonzero. The d=0 case is precisely a proper cyclic AP inside B (high step nonzero). Therefore A globally cyclic AP-free iff B is a cyclic cap and Delta(B)=B+B-2B avoids (-2 alpha QR)+{-1,0,1} in F_p, where QR denotes nonzero quadratic residues. For p≡3 mod4, either 1 or -1 lies in the coset -2 alpha QR, so zero belongs to its shifted union. Every nonempty B gives 0∈Delta(B); hence no nonempty global lift with nonzero alpha. For p≡1 mod4, a nonempty lift requires S0=-2 alpha QR to be the nonresidue class, and ±2(B-B)\{0} must be in QR. Thus all nonzero differences of B have fixed quadratic character chi(2).

Elementary character correlation gives a separate bound: F(x)=sum_{b∈B} chi(x-b) has sum square |B|(p-|B|), because the correlation is p-1 for equal b and -1 for distinct b (ratio (x-b)/(x-b') parametrizes F_p\{1}, with x=b' contributing zero). For x∈B, F(x)=chi(2)(|B|-1). Hence (|B|-1)²≤p-|B|, so |B|≤ (1+sqrt(4p-3))/2. This special full-orbit estimate strengthens the incomplete-cutoff bound but must not be extrapolated when D is much smaller than p².

## Constructive escape gate for huge primes
For p≫D² and alpha=1, any B contained in a sufficiently short ordinary interval with Delta(B) avoiding {-2d²-c mod p:1≤d≤D, c=-1,0,1} suffices to make A D-safe. This is a stronger additive-pattern problem than ordinary square-difference avoidance: taking both endpoints equal already enforces square-like forbidden B-B differences. Simple residue restriction at a prime q≡5 mod8 can block c=±1 and force d divisible q for c=0, but iterating q²-scaled fibers gives polynomial loss; no useful sub-2 construction is certified here. This gate and arbitrary nonlinear translations f remain open.

Finite replay checks exact residual-pair AP identity, direct forbidden-edge masks and maximum fiber cardinalities at p=3..19 for cutoffs p-1,2p-1,(p²-1)/2, complete quadratic Gauss correlation coefficients, and exact full-orbit criterion versus actual forbidden edges. It is intentionally a scoped architecture audit, not an extrapolation of the finite optimum.
