# The actual Hill 112-cap: full residue lift defeated at every base
25 December 2026. Research note. No priority, global 4c lower bound, or new construction-rate claim.

## Exact source
Yves Edel, “A 112 cap in AG(6,3)”, https://www.yvesedel.de/Matritzen/CAPs/details/(112,6,3).html, generator at https://www.yvesedel.de/Matritzen/CAPs/details/matrizen/(112,6,3).txt. Direct source text was fetched and all seven 112-digit matrix rows matched the included numerical fixture hill112.matrix. SHA-256 of the UTF-8 encoded decoded source text (including comments) is d5acd848f3ef918eafdd33745b7908cf7a0295b0cb2601287417cac7de30cf5b; normalized matrix-only UTF-8 LF hash 151152e642c7305677cb2a419a241972cb47ca6e0487fb831cfcc0e8293f1310. Normalize each projective column by its nonzero last coordinate (multiplication by itself in F3); retain its first six entries. The resulting 112 distinct tag vectors C are directly verified against all 12,432 ordered distinct pairs: the third collinear point is absent. This is one specific published orientation, not an arbitrary affine equivalent cap.

## Missing lift in the 1.8982167358758355 model
For B divisible by 3, all base-B six-digit words whose coordinate residues belong to C have density 112/729. Tensoring across six-digit blocks gives density (112^(1/6)/3)^d. For general large B the same per-coordinate density is asymptotic (with rounding). If each additive squared-digit score class were progression-free, at most O(d B^2) score labels would suffice, and balancing a=ln(3/112^(1/6)), b=2 gives binary coefficient 2 sqrt(ab/ln2)=1.8982167358758355. This is a conditional calculation, not a lower bound. The missing property is the carry-safe exclusion of a proper integer AP between words in one score class. It fails for this exact direct lift.

## Six-case theorem
For every integer B≥3 the full residue lift of this exact C contains a proper integer AP whose three six-digit words have the same complete digit multiset. Consequently every score of the form sum_i f(digit_i) (with the same scalar function at every position) assigns equal scores to those three words, even if f is nonlinear or selected by an optimizer. This includes the Euclidean squared-digit sum. It does not assert that every possible selected score fiber is dirty.

Read digits least significant first; E_B(w)=sum_i w_i B^i. Three templates, with k=floor(B/2), are:
* O (odd B=2k+1): (1,k+1,0), (k+1,0,1), (0,k+1,1). The coordinate difference X+Z-2Y is (-B,B+1,-1), giving zero weighted sum.
* E (even B=2k): (0,1,k,0), (k,0,0,1), (0,0,k,1). Difference (-B,1,B,-1) gives zero weighted sum.
* F (even B=2k): (k+1,1,0), (1,k+1,0), (k+1,0,1). Difference (B,-B-1,1) gives zero weighted sum.

Each template preserves its digit multiset and is nontrivial (at least one unequal digit; injection of the encoding). Adding one common integer to all template digits preserves the identity and multiset. Negating all digits then adding a common integer likewise preserves both. Inserting a template into consecutive coordinates of otherwise common digits multiplies its progression difference by a power of B. The following table specifies a witnessed substitution (shift nonnegative, start zero-based):

B mod 6 | type | shift | start | common other digits in order
0 | E | 1 | 0 | 1,2
1 | O | 1 | 0 | 0,0,0
2 | E | 0 | 0 | 0,1
3 | O | 1 | 1 | 0,1,0
4 | E | 0 | 0 | 0,1
5 | O | 0 | 0 | 1,0,1

For B≥4 all these physical digits are in [0,B-1]. As B increases by six, k increases by three; the tag residues of each template are unchanged. Therefore checking cap membership once per residue class proves membership for all B in that class. The odd shift-1 row for B=3 would be invalid, so use the separate exact B=3 witness (2,0,0,2,0,1), (2,0,0,0,2,1), (2,0,0,1,0,2) instead. Its integer values are 299,407,515. Direct replay checks digit bounds, exact equal multiset, membership, integer AP, and every signed carry transition from zero to zero for B=3..10002. Concatenating any common valid cap block on either side extends each trap to all multiples of six in dimension. This only refutes protection of every additive-score fiber in the bare residue lift, not a carefully chosen score, modified cap-coordinate transfer, or other construction.

## Exact finite subset-repair thresholds for listed motifs
For each B mod6 and B≥12, enumerate all listed base-compatible templates O or E/F; signs ±1; all affine common digit shifts modulo3; all possible consecutive insertion offsets, and common other coordinates. Physical shifts can always realize any residue: for sign + use 0,1,2; for sign - use maximum template digit plus the 0..2 needed to match the shift residue; all digits fit for B≥12. A motif defines a hyperedge consisting of its distinct cap tags (sometimes only two tags, which is sufficient to yield three different integer words). Any retained tag subset whose entire residue lift is to protect all additive-score fibers must hit every such edge with a deleted tag.

Residue | listed edges | exact minimum deletions | exact max avoiding these motifs | disjoint matching lower bound
0 | 72 | 38 | 74 | 36
1 | 36 | 14 | 98 | 14
2 | 40 | 16 | 96 | 16
3 | 16 | 6 | 106 | 6
4 | 44 | 20 | 92 | 20
5 | 60 | 32 | 80 | 32

The exact minimum follows by splitting the hypergraph into connected components (largest 15 vertices), enumerating increasing deletion cardinality separately, and independently using the exact branch recurrence: pick one edge, branch on each possible vertex deleted in that edge, remove every incident edge, recurse, and minimize. The complete supports, physical witnesses, minimum covers, and disjoint matchings are in result.json; independent tag-only enumeration matches all supports and representative base+6. These exact maxima cover the listed templates only, not all possible bad triples. An optimal repair of this hypergraph need not yield a globally carry-safe tag subset.

The sub-2 condition in this six-coordinate two-loss model with b=2 is 8K>729, or K≥92. For B divisible by 6 (a common divisible-by-3 choice), the remaining tags can number at most 74; for B=5 mod6 at most 80. These scoped obstruction values yield model coefficient floors about 2.09772 and 2.06166 respectively. The other four residue classes are not excluded from sub-2 by this limited template test (including 106 in B=3 mod6 and exactly 92 in B=4 mod6). Conditional model coefficients for the six surviving counts (74,98,96,106,92,80) are (2.0977199173,1.9647103808,1.9747784698,1.9259126148,1.9953990573,2.0616649936). These are illustrative numerical evaluations of the exact symbolic formula, none achieved. Their repaired subsets still require a complete carry certificate; do not report any as a new 4c bound. These are per-block full-fiber restrictions in this fixed actual cap orientation. A non-product coupling, selected shell, altered scores or affine orientation could escape them.

## Affine orientation controls and future gate
The 112-cap property is affine invariant, but radix carry structure is not. Sixteen deterministic sample affine transforms (coordinate permutations + translations; the last eight also use four elementary invertible shears) each pass all cap tests. Some have zero instances of the listed motifs at individual B residue classes, hence the specific traps in the table do NOT establish an orientation-universal obstruction. Minimum listed edge count across the sample at residues 0..5 is 3,0,0,0,0,0. A zero count only evades these motifs, never certifies global carry safety. The next gate should test all actual carry transitions under an explicitly selected orientation/subset, including different score policies, and prove all-length transfer at the intended asymptotic density; no such candidate is certified by this packet.

Run python -X utf8 verify.py. Pure Python exact integer checks, no external solver or floating point, no Lean claim. The script establishes finite regression and exact subset-repair characterization for listed motifs. The symbolic identities and residue stability establish the all-base claim in the stated orientation.
