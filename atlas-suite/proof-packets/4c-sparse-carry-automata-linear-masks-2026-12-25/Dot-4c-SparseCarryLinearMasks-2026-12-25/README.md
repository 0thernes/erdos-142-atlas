# Sparse carry barrier for thick boxes with arbitrary low-complexity linear labels

Analytic extension of Dot-4c-SparseCarryStateAutomata-2026-12-25, manifest 3b44508a7332c53728230d89cad6dc08d4ceb2789bf18a9eb839f0b06cbe2bbc. Not a global 4c bound.

Let S be a subset of [0,B-1]^d defined by a disjoint collection of full coordinate boxes C, each integer consecutive side of length≥L, and a fixed group homomorphism phi: Z^d → G into a finite abelian group of order g and exponent R. For each box C choose any allowed label set J_C subset G; retain exactly S intersect C={x in C: phi(x) in J_C}. This includes multiple global modular linear checksums, arbitrary unions of their labels, and box-dependent allowed labels. Assume every proper integer AP in S has at most s negative internal carries. Write H=floor(L/R)>5.

Trim two points from each interval edge and remove the unpaired digit B-1 if B is odd; the retained T inside S has |T| ≥ (1-5/H)^d |S|. To justify the relative bound despite the label mask, partition each box into residue-vector classes modulo R. Each such class is either entirely retained or entirely rejected, because R annihilates G. Each coordinate class originally has at least floor(L/R)=H entries; at most five removed by trimming. Thus each retained residue product retains at least fraction (1-5/H)^d independently of its label. Sum over residue classes, then disjoint boxes.

As in the previous theorem, pair digits u and u+h, 0≤u<h=floor(B/2); fix the quotient pair index at first d-1 coordinates and the exact final digit. In a fiber write X from bit string b and Y from b', with b,b' extended by b_(d-1)=b'_(d-1)=0. Define integer linear map D on these extended bit strings by

 (Db)_i=(2h-B)b_i+b_(i-1), with b_(-1)=0.

Partition that fiber further by group label psi(b)=phi(Db), at most g classes. For any two distinct members X,Y in one refined fiber, define c_(i+1)=-(b'_i-b_i) for i<d-1 and c_0=c_d=0. The midpoint completion of the previous theorem is

 Z_i=2Y_i-X_i+B*c_(i+1)-c_i = X_i+(D(b'-b))_i.

The second equality also holds at final i=d-1, because the exact final digit was fixed and its bit difference is zero. Since |D(b'-b)_i|≤2, trimming ensures Z stays in X's original box. And phi(Z)=phi(X)+psi(b')-psi(b)=phi(X), so Z belongs to S in that box regardless of J_C. Therefore we have a proper integer AP, with negative carry count equal to number of lower-to-upper flips in b→b'. Reversing the pair is valid by the same equal-label argument. Hence Hamming distance≤2s within each refined fiber. A Hamming ball then bounds its size by sum_(k≤min(2s,d-1)) binom(d-1,k).

There are at most h^(d-1)*B*g refined fibers, giving the exact finite density bound

 |S|/B^d ≤ g * (1-5/floor(L/R))^(-d) * 2^(-(d-1)) * sum_(k≤min(2s,d-1)) binom(d-1,k).

If d grows, s=o(d), log2 g=o(d), and L/R->infinity, this upper bound is 2^{-d+o(d)}, so no uniform rate lambda>1/2 is possible in this model. In the usual optimized growing-radix regime with L≥2^{Omega(d)} and g=2^{o(d)}, the ratio L/R automatically diverges (R≤g). This rules out small group-label masks even when a global congruence destroys ordinary robust interiors; the argument recovers a half-partner completion by matching the transformed bit label, not by assuming arbitrary small shifts preserve the mask.

Remaining: arbitrary nonlinear labels, state-dependent linear maps of large combined complexity, tiny boxes with side comparable to R, score-aware proper subsets, or other nonrectangular/fine geometry. No unconditional rate obstruction is asserted there.

verify.py checks exact odd/even carry completion and linear-label invariance for multiple modular factors, and relative trim bound across variable lengths and residue classes. Analytic counting proves the asymptotic result.
