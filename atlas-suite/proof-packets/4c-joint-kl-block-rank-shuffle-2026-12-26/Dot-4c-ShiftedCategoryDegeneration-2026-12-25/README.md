# Shifted category/residue block degeneration: exact conditional all-N transfer

A new constructive design interface, general q≥2; no improved candidate found. No global impossibility result, no Lean. The q=2 special shifted half-bit model has a separate exact sparse-carry bound in Dot-4c-ShiftedResidueCorners-2026-12-25.

Let q≥2,r≥1 be fixed integers. Take B=qL, L multiple of r and ≥4r. The category of digit x is floor(x/L) and residue x mod r. For d=n+1 digits least-significant first, label position i=0,...,n-1 by (category of digit i, residue of NEXT digit i+1). Initial residue and final category unrestricted. Every length-n label word represents the same number qr*(L/r)^d of base-B words.

An admissible LOCAL shifted triple ((i,u),(j,v),(k,w)) with outgoing carry c in {-1,0,1} is exactly characterized by

 |i+k-2j-q*c|≤1 and u+w-2v+c=0 mod r.

The first test is the category condition for digit i: the digit residual is (i+k-2j)L plus a residue-dependent term in [-2L+2,2L-2], with exact congruence. The second test is the residue condition of digit i+1, hence uses c as that next digit's incoming carry. More explicitly, for ordinary SAME-digit labels (i,u0),(j,v0),(k,w0), incoming b and outgoing c, feasibility is both the category test and u0+w0−2v0+b=0 mod r. This follows by writing digits iL+u0+r a; a ranges 0,...,L/r-1; the integer residual a_X+a_Z−2a_Y fills its full interval; margin L≥4r suffices and endpoint correction excludes category gap ≥2. Thus any label triple path satisfying all shifted local tests realizes actual digit triples: first residue is free (choose equal), final category is free (choose equal) and final outgoing carry0; each interior digit's category test from its own label and residue condition from previous label combine. Independent representatives yield exact integer midpoint by carry telescoping. Conversely any actual AP satisfies every local shifted test.

## Block degeneration criterion

Choose a fixed block length K and a subset E of K-letter shifted-label words. Suppose there exist rational f:E→Q and rho in Q such that for EVERY ordered block triple X,Y,Z in E, and EVERY coordinatewise admissible carry vector c=(c_1,...,c_K), one has

 f(X)+f(Z)-2 f(Y) - rho sum_i c_i ≥ number of i with c_i=-1.

This is a finite exact rational feasibility problem, allowing nonseparable f of the whole block. The sign balance term is optional, not assumed zero inside individual blocks. One may replace the right side by any fixed positive rational times this count.

For n divisible by K, restrict to label words made of blocks from E, with all representative digits retained. Their density in B^d equals (|E|/(qr)^K)^(n/K). Fix one class of the digit-sum checksum modulo prime Q>d not dividing B-1 (Bertrand construction in Dot-4c-SparseCarryCorrection-2026-12-25 gives log Q=o(d) when log B=O(d)). Any integer AP in that class has sum of all internal signed carries zero, via exact residual telescoping. Scale rational f by common denominator to integer-valued, and keep a largest exact SUM f over all K-blocks. There are O(d) distinct labels because E,K,f fixed; this costs only a polynomial factor. Any AP in the resulting set now has both total f difference zero and total carry sum zero. Summing the block inequalities yields negative carry count zero; the sign balance then makes all carries zero. Finally keep one exact sum-of-squares digit level (at most d(B-1)^2+1 choices). Any AP then digitwise midpoint, equal square norms forces degenerate. Thus the set is proper integer 3AP-free.

Block boundaries are not assumed isolated or zero-carry: the global carry sequence enters the next digit, and outgoing carries partition exactly among K-label blocks. The first residue and final category are free, final carry0, and the sign balance uses every internal carry once, including those between adjacent K-label blocks.

Set lambda=(|E|/(qr)^K)^(1/K). For 0<lambda<1, choose d=n+1 with n multiple of K nearest sqrt(2 log2 N/log2(1/lambda)), and B a multiple of qr rounded DOWN from N^(1/d). Then B^d≤N, N/B^d=1+o(1) and log B=(log N)/d+o(1). Checksum and score correction cost log2 loss ≤d log2(1/lambda)+2 log2 B+o(d). Therefore C4c≤sqrt(8 log2(1/lambda)). A finite block potential with lambda>1/sqrt(2) would be a real sub-2 construction, not merely a finite score witness. To improve the current rate benchmark near .5805185 needs lambda greater than that threshold. No such potential supplied here.

## Exact baseline and experimental result

For q=3,r=2,K=2, take E={(a,b): both symbols are in {(0,1),(1,1),(2,1)}} (nine label words). In every admissible coordinate triple all p residues equal 1, so c=0 by the modular test. f=0,rho=0 satisfies the condition exactly, lambda=.5; the result reduces to classical coefficient sqrt(8). This baseline is not a new record. The included verifier checks every block triple and carry vector exactly, actual label multiplicities, and independent local transition equivalence.

Exploration: one-symbol LP searches over majority alphabets q=2,...,7,r=2,3 in selected combinations found no better feasible rate; larger MILP q=8,12,16,20 with r=2 and some r=3,4 cases likewise found no better confirmed candidate. K=2 time-limited MILP runs (q,r)=(3,2),(4,2),(3,3),(5,2), with signed balance, returned confirmed rates .5,.5,1/3,sqrt(21/100) respectively. These are search diagnostics ONLY, not finite optimality certificates or general bounds; numerical infeasibility is not proof. Scripts are excluded from the sealed manifest, since the exact theorem and baseline do not rely on them.

Remaining: genuinely improved finite block alphabet/potential, or nonadditive proper-subfiber families satisfying the FULL shifted hypergraph, not just corners subrelation. No global no-go claimed.
