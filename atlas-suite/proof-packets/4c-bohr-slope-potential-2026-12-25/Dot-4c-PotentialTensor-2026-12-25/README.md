# Finite potential-realizable sets: exact capacity bridge, nonseparable witnesses and common-offset barrier

Analytic and exact finite replay. No Lean, no unconditional 4c coefficient or torus block transfer.

Let G be a finite abelian group of odd order. A proper AP is (x,y,z) with x+z=2y and x!=z, hence all three distinct. Say A is potential-realizable if f:A→R has f(x)+f(z)>2f(y) for every proper AP. Equivalence with reverse peeling is immediate: the maximal-f vertex of any induced nonempty subset cannot be center of a proper AP; remove it and repeat, then reverse deletion order. Conversely, if a_0,...,a_(m-1) is an addition order with no a_i midpoint of two earlier distinct points, every AP centered at index i has an endpoint of index j>i. Integer f(a_i)=2^i gives endpoint sum at least 2^(i+1)+1>2*2^i. This verifies exact strict defects with no real approximation.

## 1. Finite nonseparable growth is real

The attached deterministic-seeded heuristic search discovered the following addition orders, then an independent exact checker verified them. Entries are lower witnesses, not optimal maxima.

Group | Witness | Relative to coordinate interval product
---|---:|---:
(Z/3)^2 | 4 | 4
(Z/3)^3 | 9 | 8
(Z/5)^2 | 10 | 9
(Z/7)^2 | 18 | 16
(Z/9)^2 | 28 | 25
(Z/5)^3 | 32 | 27

The product baseline is ((q+1)/2)^n, obtained by selecting the ordinary digit interval [0,(q-1)/2] in each coordinate with squared-coordinate potential. Each such coordinate AP is ordinary no-wrap because the defect lies in [-(q-1),q-1], hence vanishing mod q implies zero integer defect. A nonconstant ordinary AP has strictly positive sum-square defect. On cyclic single-coordinate odd q, the maximal-potential element x satisfies A intersect (2x-A)={x}; hence 2|A|-1≤q, matching the interval. In multiple coordinates nonseparable witnesses beat that baseline.

In groups of exponent 3, potential-realizable iff cap set: a proper triple with sum 0 has all three points as AP centers, and the sum of strict defects around them would be 0>0. Conversely a cap has no constraints.

## 2. Exact tensor capacity equality

Let P_n(G) be largest potential-realizable size in G^n, C_n(G) largest cap size. Both are supermultiplicative by Cartesian products: for potentials use additive potential, since a proper product AP is nonconstant in at least one component, and each component defect is nonnegative. Define asymptotic capacities as the suprema of n-th roots (also limits by Fekete). Trivially C_n≤P_n.

For any potential-realizable A subset G^n, choose integer potential f via reverse peeling; subtract minimum, put H=max f-min f. On A^j, the sum potential has at most jH+1 integer values. Its largest level has size at least |A|^j/(jH+1), and is a cap in G^(nj) because a proper AP has strict positive total defect. Taking (nj)-th roots with fixed A,n and j→infinity gives cap capacity ≥ |A|^(1/n). Taking maximum and supremum proves exact equality of cap and potential capacities for every fixed finite odd group G.

This is a capacity identity, not a polynomial-time reduction with uniform overhead in a growing base. The reverse-peel potential can be exponentially large in |A|; the jH+1 factor is harmless only when H is fixed before j grows. Thus a new finite peelable block genuinely yields a cap-capacity lower witness, but does not by itself create a stronger asymptotic capacity than ordinary cap constructions.

## 3. Quotient and fiber lift

For a surjective homomorphism pi:G→Q of finite odd abelian groups, with kernel K, take potential-realizable B subset Q and for each b in B any potential-realizable lift A_b in the coset pi^(-1)(b), identified with K by translation. Choose integer potentials f_B with strict defect≥1, and f_b shifted to interval [0,L] for common L. Define F(x)=(2L+1)f_B(pi(x))+f_{pi(x)}(x). If a proper AP projects nonconstantly, the quotient AP is proper because Q has odd order, and its contribution ≥2L+1 dominates the low contribution ≥-2L. If it projects constantly, all points lie in one fiber, where local potential is strict. Therefore entire lifted union is potential-realizable.

Consequences: P(G)≥P(Q)P(K), and corresponding fixed-group capacity product lower bound after product homomorphisms. Every individual fiber of a potential-realizable A must itself be potential-realizable, giving P(G)≤|Q|P(K). Projection need NOT be potential-realizable: cap {(0,0),(0,1),(1,0),(2,1)} in (Z/3)^2 projects onto all Z/3 in its first coordinate. Do not infer a stronger upper bound from the product lower bound. This applies to CRT and split or nonsplit odd group extensions without requiring linear section.

## 4. Common-offset carry-free thickening has exact 2^-n density ceiling

Suppose V is a measurable subset of a half-open fundamental cube in R^n/Z^n, lifted to R^n, and require that every proper torus AP of three points in V has zero integral defect (x+z-2y=0 in R^n). This is precisely an independent common-offset architecture that preserves all modular label APs without any label/offset carry interaction.

For any nonzero z in Z^n, if V intersect (V+z/2) had positive measure, choose x a density point of V in that intersection and y=x-z/2 in V. Arbitrarily small nonzero h have both x-h,x+h in V: in a sufficiently small symmetric ball around x, the two translated-reflected conditions each occupy >half the ball, and intersect in positive measure. Then (x-h)+(x+h)-2y=z!=0. These endpoints project to distinct torus points for small nonzero h, and both differ from y because x-y is a nontrivial half-period. (If z all even, x-y is nonzero integral, impossible for points in one half-open cube; hence this case cannot give an intersection.) This contradicts the assumption.

Therefore doubling modulo the lattice is injective almost everywhere on V. More explicitly, the 2^n half-cube subdivisions map by doubling with Jacobian 2^n, and their images are pairwise disjoint up to null sets. Their total image measure is 2^n|V|≤1. Hence |V|≤2^-n, sharp in volume by a half-sized half-open cube.

In a q-grid thickening with cells (a+V)/q for finite labels a in (Z/q)^n, if the independent common offset V is required to preserve modular label APs by forbidding all nonzero offset integral defects, the total volume is at most (|A|/q^n)*2^-n. This conclusion is NOT a bound on label-dependent offset sets, compensation between label and offset potentials, or any construction that permits carries and certifies the actual coupled defect. Those are the genuine remaining continuous-to-finite transfer mechanisms.


## 5. Compressed integer potentials and finite cap layers

The separate integer-programming discovery script minimizes height subject to every defect ≥1, and also supplies a monotone greedy fallback. The independent checker validates exact integer inequalities and computes score histogram powers by integer recurrence. Verified height 3 for the size10 F5^2 order, 43 for size18 F7^2, 117 for size28 Z9^2, and 17 for size32 F5^3. All 3^10 assignments in {0,1,2} fail for the size10 witness, proving its integer minimum height precisely 3. Other heights are valid certificates, not claimed exact optima despite solver status.

For the size10 height3 block the largest score level in 10 tensor copies has exact size 1,043,568,724, hence is a cap in F5^20 by the analytic equal-sum lemma; not a claim of a new cap-set record. The compressed proof lets the user exploit short products without the unnecessarily huge generic powers-of-two potential. It does not remove the independent torus cell-loss barrier.
