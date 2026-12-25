# A rank-filter obstruction to the proposed quadratic-spread mixing engine

Alexander S. Donahue, ORCID 0009-0006-8168-9648, AI-assisted mathematical investigation. Private research note, 25 December 2026.

## Statement and exact scope

The current ISR M03 target asks whether a set with density alpha that is spread on every high-rank quadratic subvariety of bounded additional complexity has normalized four-term progression count at least alpha^4/2. The screenshot does not specify the extension rank threshold, whether low-rank extensions are included by regularization, or the resulting codimension budget. Under the following literal fixed-rank-filter interpretation, the proposed implication is false.

For every positive integer r and every R >= 6r+24, let W=V=F_5^n (the empty quadratic factor, so mu_W=1). A test consists of a nonempty affine subspace L of codimension s<=r and k<=r quadratic equations on L, where every nonzero combination of their quadratic parts has rank at least R on L. For k=0 the rank condition is vacuous. The result remains valid if the complexity is bounded by s+k<=r instead. We construct A of density exactly 1/5 such that for every nonempty test W',

    |A cap W'| / |W'| <= (13/12) / 5 < (11/10) / 5,

but its ordered 4-AP count, including zero common difference, satisfies

    Lambda_4(A) / alpha^4 = (1+4*5^(-m))/25 <= 1/5 < 1/2,

where m=2r+6. It is not a 4-AP-free set and it is not a disproof of Green--Tao, of Szemeredi, of a correctly strengthened mixing conjecture, or of an integer asymptotic bound. It is an exact counterexample to the specified filter; a formulation testing lower-rank quadratics with enough added codimension can see the obstruction.

## Construction and exact progression count

Let x=(a,b,c) in F_5^3, u,v in F_5^m, z in F_5, and w in F_5^t for freely chosen padding t>=R. Define

    f(a,b,c)=a^3-2a^2c+ab^2+3abc+ac^2-b^3-bc^2+c^3
    Q(u,v,z)=u dot v + z
    A={(x,u,v,z,w): Q(u,v,z)=f(x)}.

The polynomial f is the field norm of a+bT+cT^2 in F_5[T]/(T^3+T+1). The cubic is irreducible because it has no root in F_5; equivalently direct enumeration over 125 triples proves f(x)=0 iff x=0. Each (x,u,v,w) gives one z, so alpha=1/5 exactly.

On a line x+jh, f is a polynomial of degree <=3 with cubic coefficient f(h); the third finite difference at j=0,1,2,3 is 6f(h) = f(h) in characteristic 5. Q along any line is quadratic and its third finite difference is zero. Therefore, if four graph points form a progression, the x-direction h is zero. For h=0, the constant and linear coefficients in Q along a line each prescribe one independent choice of z and its direction, while the quadratic coefficient is u_direction dot v_direction, which must vanish. For a uniform ordered starting point and direction, padding plays no role, so

    Lambda_4(A)=5^(-3) * 5^(-2) * Pr[u_direction dot v_direction=0].
    Pr[u dot v=0] = 1/5+4/(5^(m+1)).

The last equality follows by separating u=0 from u!=0, when v -> u dot v is a surjective linear map. Consequently Lambda_4(A)/alpha^4=(1+4*5^(-m))/25. Even the weaker bound 1/5 violates the target. Excluding zero direction can only decrease the count.

## Spread proof (analytic, not fully formalized in Lean)

Use the rank of the symmetric matrix of a quadratic part over F_5. Two elementary facts: rank drops by at most 2j upon restriction to a linear subspace of codimension j; and rank(M+B)>=rank(M)-rank(B). For a quadratic polynomial with quadratic rank M, its additive character average in absolute value is at most 5^(-M/2), including arbitrary linear terms. To see the latter, square the absolute value and average first in the base point: for differences outside the radical the linear character cancels, giving at most 5^(-M). No non-elementary inverse theorem is needed.

Fix a test (L,P_1,...,P_k) with s,k<=r and nonzero combination rank >=R on L. The test density within L, by character orthogonality, is at least

    5^(-k) (1 - 5^(k-R/2)) >= 5^(-k)(1-1/25).

This also holds for k=0 directly. Now condition on each x-fiber of L, which is either empty or an affine space inside the remaining variables of codimension <=s (because the equations defining L restrict to at most s independent equations there). The rank of Q on this fiber is >=2m-2s and <=2m. Restricting a test polynomial combination to the fiber loses at most six rank, since x has three coordinates. For a joint nonzero linear combination of the test polynomials and Q-f(x), if its test coefficients vanish, its quadratic rank is >=2m-2s. If they do not vanish, the rank is >=R-6-2m even after adding a multiple of Q. Since m=2r+6 and R>=6r+24,

    min(2m-2s,R-6-2m)>=2r+6.

Hence the joint probability, on every nonempty x-fiber, that all k+1 equations hold is at most

    5^(-(k+1)) + 5^(-(2r+6)/2)
    <= 5^(-(k+1))(1+1/25).

Averaging the fibers preserves the bound. Dividing by the lower bound for test density in L yields at most (1+1/25)/(1-1/25)*1/5 = 13/60 < 11/50. This proves spread for every test, not just sampled tests. The padding ensures rank-R tests exist even after the rank cutoff; the counterexample is not dependent on vacuity.

## Repair requirement and relationship to M03

Fixing x=x0 costs three linear equations. Adding Q=f(x0) costs one quadratic equation, and this subvariety has relative density 1 in A. It is excluded by the rank-R filter (Q has rank 2m<R). A valid spread criterion must permit such intermediate-rank probes, or prove a rank-regularization transfer with a codimension budget sufficient to expose them. Merely requiring high rank while retaining a polylogarithmic codimension budget with no explicit treatment of rejected ranks is unsafe.

This illustrates why a Kelley--Meka linear U^{2,r} inverse theorem cannot by itself be substituted for a quadratic local mixing theorem. The correct approach is a rank-adaptive extension/density increment dichotomy with explicit costs for every rank band and normalized structured progression measure. The finite-field case and the integer nilsequence/Bohr case remain separate. See Green--Tao, arXiv:math/0509560 and 1205.1330; Leng--Milicevic, arXiv:2612.23392 (linear Kelley--Meka uniformity inverse theorem).

## Verification boundaries

RankFilter.lean proves the anisotropic finite cubic, third differences, literal graph direction constraint, and exact rational comparison/rank-loss arithmetic. ProductCounts.lean proves the residue-count recurrence and closed form, and strict ratio inequality. The general finite-dimensional rank and Gauss-sum estimates and their translation to the literal spread statement are established in the prose above, not checked end-to-end by Lean. Independent Python directly scans two small full graph instances, computes residue histograms, verifies all cubic third differences, samples modular matrix rank inequalities, and independently checks rank budgets. No novelty or publication claim is made; this is a specific mathematical red-team counterexample to a proposed research interface.

## Tensor strengthening: arbitrary suppression

The obstruction is not restricted to constant density. Take k>=1 independent copies of the graph constraint, with separate triples x_i, separate hyperbolic blocks u_i,v_i and coordinates z_i. Then alpha=5^(-k). Uniform progression variables in the k blocks are independent, so

    Lambda_4(A)/alpha^4 = ((1+4*5^(-m))/25)^k <= (1/5)^k.

For any r>=1 choose m=2r+k+3 and permit tests of codimension s<=r, at most ell<=r quadratic equations, and rank at least R=2mk+2r+8k+6 (or higher). Pad the ambient space with >=R free dimensions. Condition on the 3k cubic coordinates. Every nonzero combination of the hidden k quadratic parts has rank between 2m and 2mk before restriction; with no test part it retains rank >=2m-2s on the fiber. With a nonzero test part it retains rank >=R-6k-2mk. Both bounds are >=2(r+k)+6. The same Fourier count now applies to ell+k equations, with joint relative error <=1/25 and test relative error <=1/25. Thus every permitted test intersects A in relative density <=(13/12) alpha, while the normalized progression count is exponentially small in k. The rank budget is polynomial in r and k, including when r is a fixed polylogarithm in 1/alpha. This strengthens the literal fixed-rank-filter counterexample, not the scope to other definitions of spread. MultiBlock.lean checks the exact rank budget and tensor ratio inequalities.

## Published packet replay
See [packet index](../README.md) for the normalized source bundle. Historical references to ZIPs, PDF, build logs and third-party snapshots refer to the original research receipt, not files distributed here. Original source hashes and normalized publication hashes are separate.
