# Exact exponential label-complexity obstruction: nonlinear parity cube

Scope: full square-score fibers of the parity-state digit parent, not arbitrary
proper value-level subfibers. For B=8k ≥256 and n≥96, let M=B/4
(even). The previous digit's parity determines the next allowed digit interval:
even => [0,3M-1], odd => [M,4M-1]; initial state even.
Let S_t be the complete parent fiber of raw digit-square sum t, where
n B²/4 ≤ t ≤ n B²/3 is an integer. Let r=floor(n/48).

**Theorem.** If S_t is partitioned by an arbitrary function of the entire
binary parity vector alone into AP-free classes, then at least 2^r nonempty
classes are necessary. More strongly, there exist 2^r distinct parity
profiles pi_u (u in {0,1}^r) such that for any distinct u,v an actual
proper integer AP in S_t has its midpoint and one endpoint with profile pi_u
and its other endpoint with profile pi_v. Thus any selected union of complete
parity profiles can contain at most one profile from this particular cube.
No relation to arbitrary nonlinear labels on actual digit values is asserted.

## Exact proof

Let a=0,b=2M,d=M,Delta=2. The first four digits of three words X,Y,Z,
from low to high, are
  X=(a+2,b,b+1,d), Y=(b+2,a,b+1,d), Z=(a+2,b+1,b,d).
Their second differences are (-B,B+1,-1,0), so integer AP relation
X+Z=2Y holds on the encoded radix-B block; the two endpoint square scores
minus midpoint square score are both -2B. If digits 2 and 3 (1-based)
of all three words are increased by one, those score differences instead
become -B, while integer AP relation is unchanged. In orientation 0 the
first four parity vectors of X,Y agree and are (0,0,1,0), while Z has
(0,1,0,0); in orientation 1 these are exchanged.
All three words are valid in both orientations: row 1 even, row 2 low,
row 3 within both allowed intervals, row 4=M belongs to both intervals
and is even. Every digit is at most 3M-1 for M≥64.

Write S=M in orientation 0 or S=M/2 in orientation 1. By Lagrange's
four-square theorem choose g_1,...,g_4 nonnegative with sum g_i²=S.
For each g append two digits M+2g,M-2g to X, M,M to Y and
M-2g,M+2g to Z. They are even and in [0,3M-1], since M≥64.
They give coordinatewise APs, each endpoint square excess 8 g².
Hence total excess 8M=2B or 4M=B cancels the first four digits.
This completes a 12-digit proper AP block with equal raw scores, boundary
even, and carry zero. The appended 8 parity bits are zero.
Denote profiles P,Q of the two orientations. Each has exactly one odd bit.

Given u,v, concatenate r blocks. At block i use orientation u_i; if u_i=v_i
replace X,Z by Y (a common block), else use the proper AP just constructed.
Concatenation exactly preserves integer AP and state validity, because
each local block has ordinary integer AP relation (no carry through its
boundary) and ends even. Distinct u,v yield nonzero AP step: at least one
proper block, so the encoded X and Z cannot coincide (unique radix
expansion). X,Y profile follows u, Z follows v. Prefix square score s is
the same for all three, satisfies s≤12r(3M-1)^2≤9nB²/64 and s≡r mod4.

Choose j in {0,1,2,3} congruent to t-r mod4, append j copies of common
digit pair (1,M), always valid even→odd→even. Its score p=j(1+M²)
is ≤B² and p≡j mod4. Now R=t-s-p≥0 is divisible by 4:
indeed t-s≥7nB²/64>B². Put K=(3M-2)/2. Write R/4=h K²+e,
0≤e<K². Append h copies of 2K followed by twice the four square roots
representing e, and zero padding up to length n. These digits are even
and low. The suffix length before zeros is ≤2j+h+4≤10+(5/8)n:
since 2K=3B/4-2, B≥256 implies (2K)^2/B² ≥ 8/15, so
h≤ (nB²/3)/(2K)^2 ≤5n/8. Since n≥96, 10+5n/8 ≤3n/4
≤n-12r. All suffixes have the *same parity profile*, namely j
copies (1,0) then zeros. It depends only on n,t, not u,v or their
actual score s. Therefore pi_u is well-defined across every pair.
All three full words have score t and integer AP relation. Distinct u,v
provide the promised proper progression. Pigeonhole gives theorem.

## Asymptotic meaning

At least r≥n/48-1 bits required if *every* parity-code label is to be
clean on this complete shell. Arbitrarily nonlinear relabeling of the
binary vector does not remove this exponential label lower bound;
the result is not restricted to homomorphisms or cyclic checksums.
For comparison a 3/4-density parent with one global B² score budget
has a nominal C=2 sqrt(2 log2(4/3)) (~1.82217) before AP clearance.
This theorem alone does not imply an actual density loss of r bits:
an extremely unbalanced label or selected proper subfiber may be much
larger than average. No improved 4c bound, no global impossibility.
The interval [1/4,1/3] nB² contains central 5nB²/16; previous near-maximal
localization for B divisible4 and log B=Theta(n) places fixed-factor
near-largest full square fibers within this interval asymptotically.

Dependency: Lagrange's classical four-square theorem (standard theorem,
not independently formalized here). Exact finite Python controls verify
all actual local AP relations, parent intervals, score equality, cube
profiles and common padded progression for fixed test instances.
No Lean claim. No external source copied. Distinct from selected value
subfibers and high-rank nonlinear labels using non-parity information.
