# Quadratic slope-union selector: conditional density shortcut and exact pair barrier

Analytic theorem and exact independent finite controls. No Lean claim or global 4c bound.

Let p≥5 be prime, alpha nonzero mod p. For a slope set S in F_p define the period-p^2 set
P_S = { u + p*v : 1≤u<p, (v-alpha*u^2)/u mod p in S }.
Every slope has p-1 points, so density=(p-1)|S|/p^2. A vertical step p*h for h not divisible by p gives an ordinary field 3AP of the slope values with difference h/u; hence an AP-free S handles these vertical directions. At p~sqrt(D), a hypothetical safe complete S of density exp(-c sqrt(log_2 p)) would yield coefficient c/sqrt(2) at D. We do not claim this construction.

## Exact repeated-slope obstruction

Take any a,b in S with a!=b. Put alpha0=alpha and define, for low step d,
u(d)=-alpha0*d^2/(a-b),   e(d)=a*d-2*alpha0^2*d^3/(a-b)
in F_p. For the putative endpoint slopes a,a and midpoint slope b the high-digit values are
v_-=alpha0*(u-d)^2+a*(u-d),
v0=alpha0*u^2+b*u,
v_+=alpha0*(u+d)^2+a*(u+d).
Subtraction shows v_++v_--2v0=2alpha0*d^2+2(a-b)*u=0, and v_+-v0=e(d). Therefore v0-v_-=e(d) also.

Use ordinary representatives and let
I=[1,floor(p/10)], J=[ceil(p/4),floor(3p/4)],
H=[0,floor(D/p)-1], with p≤D<p^2.
If d in I, u(d) in J and e(d) in H, then all three nonzero low digits u-d,u,u+d lie strictly inside [0,p-1] and the integer cyclic step s=d+p*e(d) lies in [1,D]. The high digits may wrap modulo p; this is correct in Z/p^2, and does not affect the periodic word. The three integer cyclic positions form an actual proper AP because their step has nonzero low residue. Thus one such d forbids the complete pair of slopes, independent of the AP-freeness of S.

## Uniform analytic count

Let R=2+ln p and use unnormalized Fourier coefficients hat F(t)=sum_x F(x) exp(-2*pi*i*t*x/p). Each of the three ordinary interval indicators has normalized Fourier L1 at most R by the geometric-series bound |hat I(t)|≤p/(2|centered t|) and harmonic sums. Expand I(d)J(u(d))H(e(d)) and sum over d. The zero frequency gives exactly |I||J||H|/p^2.

For a nonzero frequency tuple (xi,eta,zeta), the exponent is a polynomial
xi*d - eta*alpha0*d^2/(a-b) + zeta*(a*d-2*alpha0^2*d^3/(a-b)).
If zeta!=0 it has degree3 with nonzero cubic coefficient; else if eta!=0 degree2 nonzero; otherwise nonzero linear. Linear complete sum vanishes; quadratic has magnitude sqrt(p). For a cubic P, the identity |sum_x e_p(P(x))|^2=sum_h sum_x e_p(P(x+h)-P(x)) gives p at h=0 and magnitude sqrt(p) for all h!=0, because p≥5 and the resulting quadratic leading term is nonzero. Hence cubic magnitude ≤sqrt(2)*p^(3/4). Uniformly the nonconstant contributions are at most sqrt(2)*p^(3/4)*R^3.

Consequently there is an actual proper cyclic AP whenever
|I|*|J|*|H|/p^2 > sqrt(2)*p^(3/4)*(2+ln p)^3.
As p,D grow and D/p>>p^(3/4)*log^3 p this eventually holds. In particular, if p~sqrt(D) with D<p^2, or more generally p≤D^(4/7-epsilon) for fixed epsilon>0, it holds for every distinct slope pair, uniformly in a,b,alpha. Hence any D-safe complete slope union has |S|≤1 and density at most 1/p. No finite coefficient normalized by sqrt(log_2 D) is possible in the stated scale regime.

This is not a claim about a single slope being globally safe: carry APs with low wrap could still occur. It is also not a restriction on proper slope subfibers, a separate high-coordinate mask, selectors with nonquadratic high map, arbitrary nonlocal masks, or p much larger than D^(4/7).

## Constructive remaining gate

A surviving candidate would have to delete actual specific sites from multiple slopes or apply an additional correlated selector. The pair obstruction above identifies exact three-site constraints for every (a,b,d) passing the interval tests. This retains the potential c/sqrt(2) density accounting only if the extra repair loses exp(-o(sqrt(log D))) density, not if it sacrifices a polynomial fraction. We have no such repair theorem.
