# Every low-range additive score fibre contains a carry rectangle AP in the full product

Private, 26 December 2026 UTC. Companion to Positional-Score-Entropy and block addendum. This result concerns an EVERY-fibre obstruction, not merely existence of one bad fibre. It does not solve the unrestricted 4c problem and does not rule out arbitrary proper thinning.

## Fixed rectangle and block sets

Let B even, common S above half digit support, and m=floor(n/4) disjoint four-digit blocks. As in the companion packet, choose antipodal a,b=a+B/2 and adjacent u,v=u+1, and actual words
X=(b,u,a,v), Y=(a,v,b,u), Z=(b,v,a,u), W=(a,u,b,v).
They have common histograms and values in order Z,Y,X,W forming a proper four-term integer AP with step (B³−B)/2. A position-dependent digit-additive score F into abelian group H obeys per-block F(X)+F(Y)=F(Z)+F(W), so the difference pair from AP (X,Y,Z) is negated by (Y,X,W).

For each block j let T_j be its possible score values translated by its Y-score so 0∈T_j. One may use the full word product S^4 at each block, or restrict the block alphabet to the four words X,Y,Z,W. In the latter case every word in the entire block product has exactly the same digit histogram; append fixed common padding if n not divisible by4. Let T=T_1+...+T_m and R=|T|, which equals the full F-score image size on this parent (up to a common translation).

## Greedy additive stabilization lemma

Build T incrementally in any block order, starting {0}. A block is essential if adjoining its set strictly enlarges the current sumset. At most R−1 blocks are essential. If block j is skipped because |U+T_j|=|U|, then U+T_j=U (since 0∈T_j). Each t∈T_j has U+t⊂U of equal finite size, hence U+t=U. This stabilization persists after adding all later block sets, so T_j is contained in Stab(T)={t:T+t=T}, a subgroup. The full T is already the sumset of the essential block sets alone. If every translated T_j is a subgroup, then all intermediate sumsets are subgroups, each strict enlargement at least doubles size, and number of essential blocks ≤ floor(log2 R).

## Universal selected-fibre theorem

Assume at least g skipped blocks, where 2^g>R². Use only those g blocks. Define d_j,e_j as score differences X−Y and Z−Y. For each subset of the g reserve blocks, the pair of sums corresponds to two possible full parent score values relative to all-Y, so at most R² distinct pairs. A collision gives nonzero signed ε∈{-1,0,1}^g with both difference sums zero. In + blocks use (X,Y,Z), in − blocks use (Y,X,W), and in zero blocks use constant Y. As in prior proof, the full words have actual ordinary AP equality with nonzero step, since geometric powers make the last nonzero signed block dominate. Their histogram contributions are identical and their common score shift s from baseline Y is in the sum of skipped sets, hence stabilizes T.

Now let t be ANY score target in T. Since T−s=T, choose common words on essential blocks whose sum of shifts is t−s; all other nonreserved blocks use Y identically. The result is an actual proper integer AP of score t and common digit histogram. It stays within the original parent product. This proves the following sufficient numerical conditions:

- General finite range: m≥(R−1)+g with g>2log2 R, for example m>R−1+2log2 R.
- Subgroup block score images: m>floor(log2 R)+2log2 R. In particular any subexponential image R=2^{o(m)} eventually suffices.

For the four-state rectangle product with a binary-vector-valued additive score H=F_2^k, each block's translated set is {0,d,e,d+e}, a subgroup by the exact rectangle identity and characteristic2. So if m>3k, every score fibre WITHIN THIS SAME-HISTOGRAM PRODUCT contains an actual proper integer AP. This is genuinely an every selected extra-score fibre obstruction on one explicit full-histogram subparent, not just some bad score bin. The argument also works on the full alphabet S^4 product for any finite-group score satisfying its subgroup-image hypothesis (e.g. linear modular scores when each digit position spans its full cyclic residue group). In the general full alphabet case the AP has common histogram, not any prespecified target histogram.

For fixed or low cardinality R=o(n), the general condition eventually holds; for subgroup maps it allows subexponential R. Other low-entropy maps need not satisfy the stronger condition because sumset cardinality may grow by one at a time. The theorem does not control the fraction of points removable to repair each fibre, arbitrary proper subsets of a fibre, every histogram fibre of the full digit product, a specifically chosen squared-norm score target, odd base, or nonlinear coupling across blocks. The restricted four-state rectangle product has only 4^m words, so cannot itself supply a useful 4c density. It is an adversarial substructure, not a better construction.

## Reproduction
verify.py constructs essential and skipped blocks exactly in finite abelian groups, searches signed collisions, and builds APs with actual positional values for EVERY attainable target under tests. It checks common histograms and exact score equality; no proof inference from sampling. No Lean build (preserving C07 resources).
