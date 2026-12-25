# Actual AP obstruction for symmetric affine-coupled quadratic partial fibers

Analytic theorem for actual progression existence (not merely obstruction to a sufficient residual-only certificate). Exact finite controls; no Lean claim and no general 4c bound.

Let p≥5 odd prime, alpha,kappa≠0 in F_p, B⊂F_p, b=|B|>0, delta_B=b/p. Set U=-kappa B and retain low sites U_b=U+kappa b for every label b∈B. The actual partial set is
A={u+p v modp²: b0=v-alpha u²∈B, r0=u-kappa b0∈U}.
Its size is b² and density delta_B². The symmetry U=-kappa B is essential to the positive Fourier main term. Let G=||Bhat||_1/p and R=2+ln p.

Choose integer K with
2≤K≤min(D+1,p/10,b³/(8p²)),
K delta_B^6≥4 sqrt(p) R G^6,
K delta_B^4>2.
Then A contains an ordinary no-wrap 3AP with positive step at most K-1≤D.

## Weighted actual AP count
Use ordinary low midpoints u in J=[K,p-1-K]. Take signed d with |d|<K (including 0), periodic triangular weight w(d)=1-|d|/K, zero outside. Its Fourier transform is nonnegative exactly: it is 1/K times the convolution of the indicator of [0,K-1] with its reflection, hence hat w=|hat I|²/K. Its sum is K, and normalized Fourier L1 norm is 1 because w(0)=1. K≤p/10 ensures no ambiguity in centered support or convolution.

At a fixed high digit v, the low sites u_i=u+i d (i=-1,0,1) remain ordinary in [0,p-1]. Let b=b0=v-alpha u², b_i=b-alpha i² d²-2alpha iud, and r_i=u_i-kappa b_i. Define
T=sum_{u,d}1_J(u) w(d) sum_{b∈F_p} product_{i=-1}^1 1_B(b_i)1_U(r_i).
It is a nonnegative weighted count of actual ordinary three-term progressions in one high block, with d=0 included. At d=0 at most b² terms contribute (one per selected vertex), weighted by 1. If T>b², a nonzero d occurs, and reversing a negative d gives positive step ≤D.

## Fourier normalization and main sector
Use unnormalized transforms hat F(xi)=sum_x F(x)e_p(-xi x). Expand six indicators with frequencies xi_i for B(b_i), eta_i for U(r_i), and set s_i=xi_i-kappa eta_i. Sum over b0 in F_p: it vanishes unless sum_i s_i=0 and otherwise supplies factor p. The remaining normalization is p^-5. The phase in u,d is
-alpha(s_+ + s_-) d² +2alpha(s_- - s_+) u d
  + (eta_+ + eta_0 + eta_-)u +(eta_+ - eta_-)d.
The main sector all s_i=0 has xi_i=kappa eta_i. Define the unnormalized convolution F(u)=sum_b 1_B(b)1_U(u-kappa b). Its Fourier transform is Bhat(kappa eta) Uhat(eta)=|Bhat(kappa eta)|²≥0, since U=-kappa B. In particular Fhat(0)=b² and 0≤F(u)≤b.

The main sector is exactly
p^-2 sum_{u,d}1_J(u) w(d) F(u-d)F(u)F(u+d).
Indeed the three F Fourier expansion has normalization p^-3, while the six indicator main sector after b-sum has p^-5. For full u, sum enforces eta_-+eta_0+eta_+=0; d weighted sum is a Fourier coefficient of w. Every term is nonnegative because all Fhat and what are nonnegative. The zero triple contributes K b^6/p² to the full-u weighted F progression count, hence K b^6/p^4 after the extra p^-2.

Excluding u outside J costs at most 2K choices of u times sum_d w(d)=K times b³, divided by p²: loss ≤2K² b³/p². Its ratio to K b^6/p^4 is 2K p²/b³≤1/4. Thus the actual main sector contributes at least (3/4)K b^6/p^4.

## Off-sector absolute bound
Expand J and w by Fourier inversion; their normalized L1 factors are ≤R and 1 respectively. After linear shifts from these expansions the complete double phase in u,d is A d²+B u d+C u+E d. If B !=0 (s_-!=s_+), summing over u leaves exactly one d, so the complete magnitude is p. If B=0 and A !=0 (s_-=s_+!=0, since p odd), the u sum vanishes or has magnitude p and the d sum is a nondegenerate complete quadratic of magnitude sqrt(p); bound p^(3/2). The remaining case A=B=0 with sum s_i=0 is precisely the main sector. Thus every off-sector restricted sum has magnitude ≤p^(3/2)R.

The sum of absolute products of the six Fourier coefficients over any subset of tuples is bounded above by (pG)^6, since ||Uhat||_1=||Bhat||_1=pG. With normalization p^-5 the total off-sector magnitude is ≤p^(5/2) R G^6. The hypothesis K delta_B^6≥4 sqrt(p)R G^6 makes this at most one quarter of K b^6/p^4. Therefore T≥(1/2) K b^6/p^4>b² by K delta_B^4>2. This proves an actual nonzero AP, not just an algebraic compatibility triple.

## Asymptotic regime
Suppose growing p,D with D<p², p≤D^(2-epsilon), delta_B≥exp(-C sqrt(lnD)), and G=p^o(1). Then p>sqrt D, delta_B=p^(-o(1)). Choose integer K=floor(min(D+1,p/10,delta_B³ p/8)). It grows at least p^(1/2+kappa0) for some fixed kappa0>0; hence both displayed size hypotheses hold eventually. Thus no such actual symmetric affine-coupled partial-fiber family can have a finite square-root-log loss coefficient in this range. Interval B or union of subpolynomially many intervals has G=p^o by elementary Fourier L1 bound. This theorem does not apply to arbitrary U, high-spectral B, huge p beyond D², non-affine low translations, or arbitrary incomplete choices within U+kappa b. The main sector positivity is a special feature of U=-kappa B; Fourier phases for asymmetric U may cancel.

Finite controls independently check actual no-wrap membership, six indicator role identities, convolution main-sector normalization with integer triangular weights, nonnegative-weight convolution identity, boundary loss, and exact large-parameter nonvacuous full-label instance. The analytic Fourier error proof does not depend on numerical fits.

## Shifted symmetry extension
The same proof holds for U=t-kappa B with arbitrary fixed t: Fhat(eta)=e_p(-eta t)|Bhat(kappa eta)|². In the full-u main sector, the three frequencies sum to zero, so their linear phases cancel exactly; all Fourier terms remain nonnegative after multiplying by the nonnegative triangular transform. Boundary estimate uses F≤b and does not require zero phase. If B is centrally symmetric about c (B=2c-B in F_p), then U=t+kappa B is of this shifted reflected form, so also covered. No extension is made to general nonsymmetric U whose convolution phases may truly cancel.
