# Shifted half-bit/residue lifts: exact corners subpattern and a full carry obstruction

Analytic route-specific result. No overall 4c lower bound. Uses the sparse carry correction target (Dot-4c-SparseCarryCorrection-2026-12-25, manifest 252e4b59a5180a0a4ef0b4697372469125c71854615a081215034a8a0b791a3e).

## Primary corners benchmark and why it matters

Christandl, Fawzi, Ta, Zuiddam, *Larger Corner-Free Sets from Combinatorial Degenerations*, ITCS 2022, Theorems 3 and 26, https://doi.org/10.4230/LIPIcs.ITCS.2022.48 ; primary PDF https://drops.dagstuhl.de/storage/00lipics/lipics-vol215-itcs2022/LIPIcs.ITCS.2022.48/LIPIcs.ITCS.2022.48.pdf . Their finite-field corner-free size lower bound is (39^(1/3))^n/poly(n) in F_2^n x F_2^n. Thus the normalized exponential density rate is at least lambda=39^(1/3)/4 ~= .8478028607535. This exceeds 1/sqrt(2), since lambda^6=1521/4096>1/8. If it transferred directly to a sparse-negative-carry family the coefficient sqrt(8 log2(1/lambda)) ~=1.38043257 would be of great interest. The hypothesis of that implication is false for the lift below. These are the cited 2022 corners results, not our record claim or a statement of current best corners standing.

## Exact digit transition

Take B=2L, integer modulus r≥1 with r dividing L and L≥4r. Write each digit as a high half bit b in {0,1} and residue t= digit mod r. Every such pair label represents L/r digits. For ordered endpoint, midpoint, endpoint labels (bX,tX),(bY,tY),(bZ,tZ), and carries c,c' in {-1,0,1}, there exist actual digit representatives with

 x+z-2y=B*c'-c

iff

 abs(bX+bZ-2bY-2c') ≤ 1, and tX+tZ-2tY+c=0 mod r.

Proof: write digits bL+t+r j, j=0,...,L/r-1. The residual is (bX+bZ-2bY)L+tX+tZ-2tY+r(jX+jZ-2jY). For L/r≥2, jX+jZ-2jY covers every integer from -2(L/r-1) to +2(L/r-1) (contiguous endpoint sums, shifted by even steps with overlap). The divisibility condition is exactly the stated modular test; the allowed residual interval has endpoints (bX+bZ-2bY+-2)L + (tX+tZ-2tY) minus or plus the endpoint correction 2r. A difference in L units of abs≤1 fits the interval since L≥4r, |tX+tZ-2tY|≤2(r-1), |c|≤1. A difference of abs≥2 fails since the corrected endpoint is at least two away, and |c|≤1. This proves both directions exactly.

## Shifted half/residue label lift

Let d=n+1, n≥1. Read digits least significant first, and label a word by b=(b_0,...,b_(n-1)) in F_2^n (the first n high half bits) and p=(t_1,...,t_n) in (Z/r)^n (the residue of the NEXT digit). Leave initial residue t_0 and final half bit b_n unrestricted. Given arbitrary C subset {0,1}^n x (Z/r)^n, retain S consisting of ALL words with labels in C; no additional score restrictions. Every label has identical multiplicity r * 2 * (L/r)^(n+1), so |S|/B^d=|C|/(2r)^n.

For r=2, a local triple of shifted symbols ((bX,pX),(bY,pY),(bZ,pZ)) has admissible outgoing carry c' precisely when:
- pX xor pZ = 0: c'=0, and not (bX=bZ != bY);
- pX xor pZ = 1: c' is nonzero, and not (bX=bZ=bY); c'=-1 if bY=1, +1 if bY=0.
The value pY is unrestricted in this parity condition. The first digit can have common initial residue t_0 (carry0); the terminal digit has free half bits, which may all be set equal, and its residue condition is already supplied by the previous outgoing carry. Thus each path of these local label transitions realizes an actual integer AP by independent per-digit selection.

## Actual corners subpattern

For r=2 and even B divisible by 4, consider a half-partner pair X,Y with b differences e_i=bY_i-bX_i in {-1,0,1}, same residues after pairing because L is even, exact final digit common, and digit interiors at least one away from half boundaries. Define c_(i+1)=-e_i, c_d=0, and Z_i=X_i-c_i. Z retains the first n half bits of X and shifts next-digit parity by e_i mod2. Hence the label triple is

 (b,p), (b+h0,p), (b,p+h0) with h0=bY+bX in F_2^n nonzero.

It is a literal corner. Conversely any such corner of C admits actual AP witnesses: for each paired bit choose X_i,Y_i=L apart with their prescribed common residues in the interior of respective halves (possible L≥8); at terminal digit choose X_n=Y_n with prescribed residue; construct Z by the stated small shifts. It has the corner's third label. This is a valid subpattern of the full shifted-symbol relation, not equality of hypergraphs.

## Stronger full carry obstruction (any r)

For any two labels (b,p),(b',p') in C with invariant

 p_i+b_i = p'_i+b'_i mod r for every i,

choose X of first label and Y,Z both of second label. Define c_0=c_d=0 and c_(i+1)=b_i-b'_i for i=0,...,n-1. These are signed carries. In digit i<n the high-bit residual is b_i-b'_i, hence |(b_i-b'_i)-2c_(i+1)|≤1. For i≥1 the residue residual is p_(i-1)-p'_(i-1)=-c_i modulo r by invariant. At i=0 choose initial residues equal, satisfying c_0=0. At final digit i=n choose all half bits equal and c_d=0; the prescribed residues satisfy the modular condition just proved. Therefore every digit transition is feasible by the exact lemma. Independently choose witnesses; the carry residual telescopes to an actual integer AP. If b!=b', labels X,Y differ, so AP proper. Negative carries count the lower-to-upper flips of b relative to b'. Repeating the construction with roles of the two labels exchanged gives the opposite sign count.

If every proper AP in S has at most s negative internal carries, any two b words in one invariant fiber have distance ≤2s. There are r^n fibers, each binary Hamming diameter ≤2s and hence size ≤V(n,min(2s,n)) (a ball about any representative). Thus

 |C| ≤ r^n V(n,min(2s,n)),    |S|/B^d ≤ 2^-n V(n,min(2s,n)).

Whenever s=o(n), the exponential density rate is ≤1/2. This includes arbitrarily nonlinear C, arbitrarily large r satisfying the local assumptions, and all corner-free C. No 4c gain through this particular complete shifted-label lift followed by sparse correction. This is not a general upper bound on corner-free sets.

## Explicit counterexample to full-carry inference

For r=2, C={(b,b): b in F_2^n} is corner-free: a nonzero corner moves the first coordinate while keeping the second, violating equality. But the invariant p+b=0 is common to every label. Taking b=0^n, b'=1^n gives c_1=...=c_n=-1, hence a proper integer AP with n negative carries in S. This refutes even qualitative inference from corner freedom to sparse negative carry for the complete lift.

## Controls

verify.py independently enumerates local digit triples for modest q/r ranges, constructs actual full integer AP witnesses for same-invariant labels with random residue vectors and both orientations, and verifies explicit corner-free diagonal and all-negative APs. No finite count pretends to establish the general theorem.
