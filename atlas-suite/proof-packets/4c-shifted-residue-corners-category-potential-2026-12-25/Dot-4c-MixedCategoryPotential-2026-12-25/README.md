# Balanced four-column carry gadget for nonlinear category/residue histograms

Analytic no-go for a restricted construction method, not a global 4c lower bound. Complementary to the shifted-residue arbitrary-mask theorem; here the residue belongs to the SAME digit, not the next.

Let q≥2 and r≥1 be fixed integers, B=qL with r dividing L and L≥4r. Each digit has category i=floor(x/L) in {0,...,q-1} and residue u=x mod r in Z/r. Every label (i,u) contains exactly L/r digits. As in the shifted-residue transition lemma (replace 2 by q), ordered label triple (i,u),(j,v),(k,w) with incoming carry c and outgoing c' in {-1,0,1} is exactly feasible iff

 abs(i+k-2j-q*c')≤1, and u+w-2v+c=0 mod r.

Proof: write x=iL+u+r a, a in [0,L/r-1]. a_X+a_Z-2a_Y covers all integers between -2(L/r-1) and 2(L/r-1); interval endpoints corrected inward by 2r and residue offset at most 2(r-1). The margin L≥4r and |c|≤1 give the exact two directions.

## Balanced gadget

Take any label alphabet E of size >qr/2. In some fixed residue column there are >q/2 categories. In the cyclic category graph with edges joining half-step floor(q/2) mod q, independent sets have size≤floor(q/2): for even q it is a disjoint matching, for odd q it is an odd cycle (gcd(q,floor(q/2))=1). Hence E contains two same-residue labels L0,H0 whose category difference is floor(q/2) or ceil(q/2), ordered L0 lower than H0.

Likewise some category row has >r/2 residues. If r≥2, cyclic adjacent-residue graph has independent size≤floor(r/2), so select A,B in that category with B residue=A residue+1 mod r. If r=1 set A=B to any label in E; the modular condition is automatic.

Construct four columns of ordered label triples with carry itinerary 0,-1,0,+1,0:

  X     Y     Z     incoming→outgoing
  L0    H0    L0      0 → -1
  A     A     B      -1 →  0
  H0    L0    H0      0 → +1
  B     B     A      +1 →  0.

At columns 1 and 3 the category discrepancy from q*c' has absolute value ≤1 and residues cancel. At columns 2 and 4 categories coincide and the residue offset is +1 or -1 mod r as required. Therefore independently select actual digit triples for all four transitions. The integer midpoint equality telescopes, with initial and terminal carry0; the AP is proper as X,Y differ in first category. Each role has EXACTLY the same four-label multiset {L0,H0,A,B}, even if labels coincide. One internal negative carry occurs, one positive.

Any position-independent additive score of the labels takes exactly equal values on all three words, not just a prescribed polynomial or quadratic score. Therefore no additive defect inequality with telescoping carry potential and positive margin per negative carry can hold throughout an alphabet E>qr/2: summing the four transitions would give zero≥positive. This conclusion also covers multiple label scores simultaneously. It does NOT prove every specific selected score layer contains the gadget.

## Complete histogram union obstruction

A full histogram includes all digit words of length d whose label counts equal h_e for each e. Suppose S is a union of complete label histograms and that every proper integer AP in S has at most s negative internal carries. If S contains a histogram with >qr/2 labels each occurring at least 4(s+1) times, choose E to be those labels, repeat the balanced gadget s+1 times (zero between blocks), then pad all three roles with the same individual digits to attain exactly h_e. The multiset counts match because the four-label gadget may use a label at most four times. The resulting proper AP has s+1 negative carries. Contradiction.

Thus every admitted histogram has at most floor(qr/2) high-frequency labels. All other labels combined occur at most J=qr*(4(s+1)-1) times. The total number of category/residue label strings in any such union is at most

 2^(qr) * sum_{j=0}^min(J,d) binom(d,j) (qr)^j floor(qr/2)^(d-j).

Indeed choose a high-frequency support set (at most 2^(qr) choices); choose exceptional positions and arbitrary labels there; remaining positions use ≤floor(qr/2) labels. This overcounts and is safe. Each label string gives exactly (L/r)^d digit words. Divide by B^d=(qr)^d*(L/r)^d; for fixed q,r and s=o(d), J=o(d) and the exceptional factor is 2^{o(d)}. The exponential density rate is at most floor(qr/2)/(qr)≤1/2. If qr grows, the stated asymptotic conclusion is not asserted without controlling J and entropy/factors.

This sharply excludes complete same-digit category/residue histogram unions at fixed finite label alphabet, including masks defined by arbitrary additive counts or nonlinear functions of the complete histogram. Arbitrary proper subfibers within histograms are not constrained. This is not a general rate bound on arbitrary nonlinear masks or 4c.

## Exact controls

verify.py independently checks transition witness feasibility and the balanced four-column proper AP over every majority alphabet for small q,r and selected deterministic larger cases. The LP exploratory search used before the analytic proof is diagnostic only, excluded from manifest. No numerical inference is needed.
