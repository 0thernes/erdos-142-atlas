# Structured quadratic residual labels: robust degree-weighted conflict lower bound

Analytic theorem with exact finite checks. Strengthens the near-full-pool short-step obstruction for quadratic translated fibers with low spectral complexity labels. No Lean claim, no global 4c result.

Use the preceding near-full packet's notation: p odd prime≥5, alpha≠0, B⊂F_p, b=|B|, delta=b/p, parent A of density delta and size p b, positive ordinary short steps d≤K. Put R=2+ln p, H=sqrt(p)R, G=||hat(1_B)||_1/p. An ordinary contiguous interval B has G≤R by the geometric progression bound; a union of J disjoint ordinary intervals has G≤J R by triangle inequality. The proof uses only this spectral quantity, allowing other structured labels too.

Assume
1≤K≤min(D,p/10,b²/(32p)), K delta≥8H,
K delta²≥H G², delta² p≥48, K delta³≥192R.
Then the prior parent-count proof gives at least A0/2 actual short no-wrap all-distinct AP occurrences, where A0=K b³/p=K delta³ p².

## Degree bound for typical low residues
For fixed parent vertex of ordinary low digit u and residual b0, extend the no-wrap midpoint-role count to all d∈I=[1,K] regardless of ordinary low wrap:
N_M(u,b0)=sum_d 1_B(b0-alpha d²+2alpha ud) 1_B(b0-alpha d²-2alpha ud).
This upper-bounds the role count. Fourier-expand both indicators with unnormalized transform; the zero pair contributes K delta². For frequency pair (xi,eta), the exponent in d has quadratic coefficient -alpha(xi+eta) and linear coefficient 2alpha u(xi-eta). If xi+eta≠0, incomplete quadratic bound H gives total contribution in absolute value ≤H G². If xi+eta=0 and xi≠0, the remaining linear sum magnitude yields
L_M(u)=p^(-2) sum_{xi≠0} |Bhat(xi)|² |Ihat(4alpha u xi)|.
Thus N_M≤K delta²+H G²+L_M(u).

For either endpoint role, the residuals at the other two sites are b0-alpha d² ±2alpha ud and b0-4alpha d² ±4alpha ud, with the same choice of sign. The quadratic coefficient is -alpha(xi+4eta), and linear coefficient ±2alpha u(xi+2eta). Degenerate xi=-4eta, eta≠0, gives
L_E(u)=p^(-2) sum_{eta≠0} |Bhat(-4eta)Bhat(eta)| |Ihat(4alpha u eta)|
(the sign in Ihat does not change its magnitude). The same upper bound K delta²+H G²+L_E applies to each endpoint.

Average L_M and L_E over u≠0. Every multiplier 4alpha xi or 4alpha eta is nonzero and hence permutes nonzero frequencies. Since ||Ihat||_1≤pR, and sum |Bhat|²=p b (Parseval), Cauchy also gives sum |Bhat(-4eta)Bhat(eta)|≤p b. Therefore both degenerate averages are ≤bR/(p-1)≤2 delta R. By Markov, the number of exceptional u (including u=0) where either term exceeds K delta² is ≤1+4p R/(K delta). All remaining vertices have total degree over the three roles at most 9K delta², by K delta²≥H G².

## Remove exceptional u, then arbitrary deletions
All exceptional-u vertices number ≤b(1+4p R/(K delta)); each can touch at most 3K counted APs. Thus discarding them loses at most
3K b+12 p² R.
Relative to A0 this is 3/(delta² p)+12R/(K delta³)≤1/8 by the explicit hypotheses. At least 3A0/8 actual all-distinct no-wrap AP occurrences remain on typical vertices.

If a pool retains all but epsilon p b vertices, epsilon≤1/72, its additional arbitrary deletions of typical vertices destroy at most 9K delta² epsilon p b≤A0/8. Therefore at least A0/4 such occurrences remain. Deduplication into distinct class assignments for any disjoint chunks gives E≥A0/24 and L≥A0/(8b) exactly as in the prior packet (at most six ordinary ordered residual permutations per assignment). In particular even deleting a CONSTANT fraction less than 1/72 of this structured parent cannot make the class conflicts sparse.

## Scaling and exact remaining loophole
Assume D,p growing, D<p², p≤D^(2-eta) for fixed eta>0, delta≥exp(-C sqrt(ln D)), and G=p^{o(1)} (e.g. B union of polylog(p) intervals). Choose K=floor(min(D,p/10,delta²p/32)). As before K delta/H tends to infinity. Also K delta²/(H G²) tends to infinity: if K≈D, use p≤D^(2-eta); if K≈delta²p/32, use p>sqrt(D). The remaining displayed hypotheses follow from delta=p^{-o(1)}. Thus L and E/|B| grow polynomially in D for every pool retaining >71/72 of parent.

For the balanced chunk scheme with fixed C0 and C choices, chunk pool fraction ≥C/(C+C0)-C/p. If C→infinity and C=p^{o(1)}, this tends to one, so the near-full structured-label obstruction applies. The sufficient LLL and label-discard alteration conditions cannot hold with such subexponential C because E/b and L are polynomial. This is a falsification of the near-full low-spectral-complexity parameter regime, not an upper bound on actual existence of conflict-free class assignments; LLL/alteration may be pessimistic. Fixed small C with deliberate constant-sized pool deletion, highly spectrally irregular B, p far greater than D², or genuine non-product partial selections remain open.

In particular the earlier small deletion loophole improves from delta² fraction to a constant fraction for these labels and this counted AP subset. A constant deletion loss still does not change a square-root-log coefficient; this theorem does not show the full partial-fiber architecture incurs polynomial density loss.

Finite controls use exact modular integer role counts and independently enumerate actual ordinary no-wrap APs to verify the upper extensions and degree identities. A large full-label case has explicit nonvacuous inequalities with integer H upper bound. No floating Fourier calculation substitutes for the analytic estimates.
