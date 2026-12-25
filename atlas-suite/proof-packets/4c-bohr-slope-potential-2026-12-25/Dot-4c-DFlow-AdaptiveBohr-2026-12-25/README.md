# Adaptive translated Bohr masks: actual short-step AP obstruction

Analytic theorem and independent exact finite controls. No Lean, no global 4c bound, no coefficient improvement.

Let p≥5 be an odd prime, alpha nonzero mod p, B a set of residual labels, and g:B→F_p arbitrary. Retain u+pv in Z/p^2 with b=v-alpha*u^2 in B and u in g(b)+U, where U={x: ||a_j*x/p||≤rho_j for 1≤j≤r}, with 0<rho_j≤1/2, and a_j nonzero field frequencies (zero frequencies may be omitted). The norm denotes circle distance to the nearest integer. Put M=product_j ceil(8/rho_j), and R=2+ln p. Suppose D<p^2, p≤D^(2-epsilon) for fixed epsilon>0, p,D grow, |B|/p=p^-o(1), M=p^o(1), and R^r=p^o(1). Then there is an actual proper ordinary positive-step AP of step ≤D in the retained set, independently of g and the Fourier complexity of B.

## 1. Common mask under arbitrary adaptive translations

Partition each circle into m_j=ceil(8/rho_j) half-open equal bins. Their Cartesian product has M cells. Choose B' contained in one common phase cell for g(b), of cardinality b'≥|B|/M, with g0=g(b0) for one label therein. For every b in B', ||a_j(g(b)-g0)/p||≤1/m_j≤rho_j/8. Hence U'=g0+Bohr(rho/2) is contained in g(b)+U for every b in B'. This statement needs neither injectivity nor regularity of g.

## 2. Explicit shrinking-density AP abundance

Write W=Bohr(rho/8). Among all p points x, one phase cell contains ≥p/M. Differences with any fixed point of that cell are distinct elements of W; therefore |W|≥p/M.

Let K=floor(min(D,p/(8M),p/10)), and assume K≥2M. Among the K+1 integers 0..K, let cell sizes be n_i. Cauchy gives sum_i choose(n_i,2)≥(K+1)^2/(2M)-(K+1)/2. Every positive difference of two same-cell points belongs to W and occurs at most K+1 times. Thus at least (K+1)/(2M)-1/2≥K/(4M) distinct positive d≤K belong to W. At least |W|-2K≥p/(2M) centers u in g0+W lie in J=[K,p-1-K], as at most 2K low digits are excluded. For these centers and steps u-d,u,u+d all lie in U', because their phase distances from g0 are ≤rho_j/4. The ordinary low AP count is therefore L≥pK/(8M^2).

This does not invoke a shrinking-density quantitative Roth theorem.

## 3. Analytic transfer to actual quadratic partial fibers

Use Fourier transform hat F(xi)=sum_x F(x) exp(-2*pi*i*xi*x/p). Each Bohr interval condition is the preimage of a circular interval under a nonzero automorphism of F_p; its normalized Fourier L1 is ≤R by geometric-series and harmonic-sum bounds. Product convolution and shift invariance give G=||hat(1_U')||_1/p≤R^r.

For u in J, 1≤d≤K, the low endpoints u+-d are ordinary, with high digit v fixed. If middle b is b0 then endpoint residual labels are b0-alpha*d^2+-2alpha*u*d. The exact triple-label expansion after summing b0 is p^-2 times sum over frequencies xi,eta of B'hat(xi) B'hat(eta) B'hat(-xi-eta) multiplied by the restricted u,d sum of exp_p(-alpha*(xi+eta)d^2+2alpha*(xi-eta)ud), weighted by U'(u-d)U'(u)U'(u+d) and J,I. The zero pair contributes L*b'^3/p^2≥K*b'^3/(8M^2*p).

Expand the three U' and the two interval masks. Their normalized Fourier L1 product is ≤G^3 R^2, and each resulting phase has added linear C*u+E*d. If xi!=eta summing over u leaves exactly one d, so the complete sum has magnitude p. If xi=eta!=0, summing over u gives zero or p, and the remaining nondegenerate quadratic Gauss sum has magnitude sqrt(p). Parseval/Cauchy gives absolute sum of triple B' Fourier coefficients ≤p^2*b'^(3/2); on the diagonal ≤p*b'^2. Thus total error ≤G^3 R^2 [p*b'^(3/2)+sqrt(p)*b'^2]. This is the same elementary two-variable transfer proved in StructuredLow-Partitions; only the AP abundance premise is new here.

In particular the explicit sufficient condition
K*b'^3/(8M^2*p) > G^3 R^2 [p*b'^(3/2)+sqrt(p)*b'^2]
forces an actual proper positive-step AP. The assumptions imply b'=p^(1-o), K≥p^(1/2+kappa) eventually for fixed kappa>0, M,G,R=p^o, so main is p^(5/2+kappa-o), error at most p^(5/2+o). Hence the condition holds eventually.

A finite coefficient normalized by sqrt(log_2 D) would force |B|/p≥exp(-O(sqrt(ln D)))=p^-o since D<p^2, so the stated architecture cannot provide such a bound in this regime. This is not a general restriction on partial selections or all 4c constructions. High-complexity U, nonlinear families not sharing a common Bohr structure, or p much larger than D^2 are not excluded.

## 4. Constructive remaining direction

For actual adaptive selection, each ordered label triple b_-,b0,b_+ determines candidate d^2=-(b_-+b_+-2b0)/(2alpha); each nonzero root in [1,K] determines u=(b_--b_+)/(4alpha*d) in F_p. With ordinary no-wrap this is the exact low-coordinate constraint. A high-complexity U and adaptive g must forbid every such low triple via at least one omitted site. Structured Bohr or interval shifts cannot do this at target density. This is a concrete finite constraint system, not a claimed construction or rate.
