# Partial translated fibers: repeated-label graph repair and distinct-label gate

Analytic construction and exact finite gains within a restricted skew-lift architecture. No Lean claim, no asymptotic coefficient improvement, no general 4c result.

Let p be odd prime, 1≤D<p², f:F_p→F_p have maximum preimage size nu, and B⊂F_p. The full translated parent is all x_b(u)=u+p(f(u)+b modp), u∈F_p,b∈B, encoded mod p². A proper selection now may retain different sets of low u for each label b.

## A constructive constant-cost removal of every repeated-label AP
For each b separately form a proximity graph on low vertices u: two distinct u,v are adjacent if cyclic distance between x_b(u) and x_b(v) is at most 2D. For an adjacent pair choose centered integer difference h of absolute size ≤2D. Then h≡v-u mod p, and n=(h-(v-u))/p is integer with |n| ≤floor(2D/p)+1 because ordinary low representatives differ by at most p-1. Equality of encoded differences modulo p² gives f(v)-f(u)≡n modp. Thus for each u, possible v lie in at most 2floor(2D/p)+3 preimages of f, each size ≤nu. Counting u itself gives graph maximum degree ≤nu(2floor(2D/p)+3)-1. This is valid with circular wrapping; some n may be congruent modp, which only improves the upper bound.

Greedy color each graph with ≤nu(2floor(2D/p)+3) colors, retain one largest independent class U_b per label, and define A'={x_b(u):u∈U_b,b∈B}. It retains density at least delta/[nu(2floor(2D/p)+3)] where delta=|B|/p is the parent density. For D≤cp and bounded multiplicity nu, this is a constant-factor loss.

Every proper cyclic AP of step j≤D has pair distances at most 2D. Since p is odd and j<p², its three residues are distinct. If two labels coincide, that repeated-label pair lies in the relevant proximity graph, contradicting independence. Therefore A' contains no repeated-residual-label short AP. It may still contain APs with three different labels, and is not claimed D-safe in general.

This is a real partial-fiber escape from the exact repeated-label pair traps used in the full-fiber monomial obstructions. Those pair traps cannot automatically be applied to A'. The graph construction by itself does not remove all-distinct label progressions.

## More precise repeated-pair graph and actual finite gains
For B of only two labels, every three-point AP necessarily repeats a label. In this case one may improve on the conservative proximity graph by using only actual APs in the full parent: for each AP with exactly two equal labels add the edge joining that repeated pair to its label graph; for APs with all three labels equal, choose any one of its pairs as an edge (or restrict to pure single-label parent graphs already D-safe). Retaining independent sets in each label graph then removes every short AP from the parent. This is a sufficient construction, not necessarily optimal partial selection (one might instead delete the singleton label endpoint).

The exact replay enumerates all nonzero quadratic translations alpha u² and two-label choices B={0,b} (translation of all labels is an ambient multiple-p shift, so no loss of generality), using only alpha whose single-label graph is already D-safe, at D=p-1. It constructs actual repeated-pair graphs, computes their exact maximum independent sets using delete/include recursion, and independently verifies every periodic step of the resulting words. It separately computes the maximum number of complete identical residual fibers by exact hypergraph deletion. At p=5,7,11,13,19 the partial selection strictly improves the best complete quadratic translated parent cardinality (which is p in these cases); at p17 the method recovers the complete two-label parent of size34. These are finite wins within this restricted architecture, not global beta_3(D) records. The exact reason for the gains is per-label coordinated deletion, not an assumed increase in density from a polynomial fit.

## Distinct-label residual-only gate still polynomial for quadratic f
For quadratic f=alpha u², alpha nonzero, let S={-2alpha d²: d odd, 1≤d≤min(D,(p-1)/3)} from the previous exact short-step packet, |S|=M, max nonzero Fourier magnitude H≤sqrt(p)(2+ln p). A sufficient residual-only strategy after repeated-label graph repair would require no all-distinct triple x,y,z in B with x+z-2y∈S (indeed, to handle all quadratic carries and differences one might need a larger forbidden set). This particular condition already incurs polynomial loss.

Count T=sum_{x,y,z∈B}1_S(x+z-2y). If all-distinct triples are forbidden, only triples with at least one repeated pair contribute, so T≤3|B|² (three possible equalities, and S is an ordinary set). Fourier inversion gives zero-frequency main term M |B|³/p. For nonzero frequencies, absolute contribution ≤ H/p sum_xi |Bhat(xi)|² |Bhat(-2xi)| ≤H |B|² by max|Bhat|≤|B| and Parseval. Therefore
|B|/p ≤ (H+3)/M ≤ (sqrt(p)(2+ln p)+3)/M.
For p up to D^(2-epsilon) and period p²>D, the same polynomial loss regime as the quadratic proof holds for this residual-only condition. But it is NOT necessary for a coordinated partial-fiber selection: an all-distinct residual solution may fail to find three simultaneously retained low positions. Thus the way forward is to coordinate U_b across DIFFERENT labels, rather than only removing repeated labels then solving a global residual predicate independent of the low u.

## Exact replay scope
Small p=5,7,11,13,17,19. Exact integer graph construction, independent-set recursion, complete parent hypergraph deletion and direct cyclic step verification. For proximity-degree control, all labels and multiple step cutoffs are independently checked. For distinct-label argument, direct counts verify repeated tuples ≤3|B|² and Fourier theorem remains analytic. No finite optimum extrapolated.
