# Finite-rank selective-doubling bridge via bounded low runs

Constructive analytic theorem. It converts any admissible all-positive-sum scalar-state recursion with a positive subeigenfunction into finite rank selective even matrices, at arbitrarily small rate loss. No improvement over the input source rate and no new 4c record. Uses exact verified nonlinear-cap source packet manifest a27526b66e1486bf39282c816920ae1231ad3777c1973273061bb2ca535b9caa.

## 1. Source assumptions

A scalar-state recursion as in the source has two types of row branches:
- Low branch tail map identity (all coordinates), high branch tau_vec-2X on the remaining tail.
- Row intervals and state transitions, independent of tail values, all low branch total length ≤1/2.
- All real negative first-coordinate carries in an algebraic root triple must have endpoint low, low and midpoint high. Their child states satisfy a forbidden-state invariant, and the transformed child tails would have coordinatewise sum tau.
- For any three states satisfying that invariant, scalar current row representatives with sum congruent tau must all be low and preserve the forbidden-state invariant. Terminal intervals exclude such sum.
- Ordinary lexicographic height proof holds (row reps in unit interval bounded below >-1/4, positive carry gap, open/compact branch charts).
- Volume operator L=L_low+L_high (positive) admits bounded positive lower subeigenfunction phi with L phi≥lambda phi, lambda>1/2, inf phi>0. Terminal volumes dominate c phi for some c>0.

The exact nonlinear-cap source meets these conditions with tau=1/2, lambda=72549/125000, rational step phi. Gu's published proof also uses this all-low forbidden sum mechanism with its verified positive subeigenfunction, but this packet's explicit rate receipts are ONLY for our separately checked weaker source.

## 2. Block truncation and exact rate

Fix integer B≥1. For paths of first d-1 rows, partition them into successive blocks of B rows from the initial row. Require each complete block to contain at least one high branch; incomplete terminal block may be unrestricted. At most 2B-2 successive low rows occur anywhere, since two adjacent blocks each have a high; even when starting in a suffix of a block, remaining suffix plus next prefix is at most 2B-2 lows before another high (and any final incomplete block is at most B-1 rows). A suffix-state flag records block position and whether a high has occurred. This only restricts branch availability; row inequalities and state updates remain those of source.

For d=mB+1 (m blocks plus terminal), volume operator of one restricted block is exactly
 A_B = L^B - L_low^B
as an operator (noncommutativity harmless: expand L^B over all branch words). The removed word is only the all-low one. Let C=sup phi/inf phi. Because low total length ≤1/2, L_low^B phi ≤2^(-B) sup phi ≤ C 2^(-B) phi. Positivity gives
 A_B phi ≥ (lambda^B-C 2^(-B)) phi.
Choose B sufficiently large that the right coefficient is positive. Then repeated block operator volume at d=mB+1 is at least c*(lambda^B-C 2^(-B))^m phi(initial).
The per-coordinate root rate is at least (lambda^B-C 2^(-B))^(1/B), tending to lambda as B grows because lambda>1/2. We may choose any exact rational rho_B with rho_B^B≤lambda^B-C 2^(-B).

## 3. Selective finite even-rank tail maps

Set H=2B-1. Change ONLY the high branch tail map: apply tau-2X to the next min(H,remaining) coordinates, and identity to every coordinate beyond that. Low remains identity. These maps are nonsingular integer diagonal maps plus translations, preserve Haar norm on the tail, and are independent of tail values. Therefore all branch path volumes, including the restricted block operator A_B, are unchanged. At each row the mod2 nullity of high tail map is at most H, uniformly in dimension.

Proof of actual negative-carry exclusion: if a proper torus AP has negative root carry, source interval constraints force L,L,H. Their child states satisfy the source forbidden invariant; the transformed child tails have sum tau on precisely the next min(H,remaining) coordinates (beyond those, no assertion needed). At any of these forbidden rows, source scalar relation forces all low and preserves invariant. Low tail map is identity, so the still-unconsumed forbidden coordinate sums remain tau. If terminal arrives within H rows, terminal excludes sum. Otherwise H consecutive low rows on each of the three admitted paths would occur, contradicting block restriction. Thus no such AP, in any suffix state/flag of the recursion. If suffix begins partway through a valid block with high flag already true, remaining suffix and following prefix can have at most 2B-2 low rows; same bound. If suffix begins with flag false the restriction is only stronger.

The argument uses only finite-horizon coordinate relations and never assumes sum tau on untouched far-tail coordinates. It applies to every row state, including those with a different branch-history flag, since forbidden-state invariant for intervals ignores the flag and the flag can only remove choices.

## 4. Height, all proper APs and tube

For each fixed d=mB+1, trim root interval/seam and state-bin boundaries and modular representative cuts, or take compact subsets of each actual finite piecewise-affine branch chart exhausting volume. The selective maps give finite charts; prior same branches and states produce same affine maps, preserving torus midpoint relation. The exact nonlinear-cap source has z′ affine in row representative with nonzero coefficient and finitely many cells, so relevant interior state-bin boundaries are null. The initial fixed root state uses deterministic convention and is not trimmed. Restriction flags are discrete and charts fixed.

For each AP, all rows before first exceptional row are ordinary (real root midpoint and same branch), hence square defects nonnegative. If earlier defects all vanish, earlier reps and states coincide, so negative carry in exceptional row excluded as above; positive carry gives strict positive square defect, and mixed ordinary branches give strict positive square defect since coinciding endpoints would force all reps and branches equal. Compactness of fixed chart/carry families yields positive uniform lower gap on max earlier exceptional-row square defect. Choose sufficiently rapidly decaying positive geometric row weights so that an early positive term dominates possible bounded later negative terms. Thus aggregate height has globally nonnegative AP defect and positive gap on exceptional triples. This is exactly the lexicographic mechanism verified in source, now using the selective map's negative-carry proof. Entirely ordinary triples may have zero proper defect if some original step killed by even factors; transfer permits such zero-measure degeneracies.

For fixed midpoint and sufficiently small v, all rows ordinary, so each representative endpoint difference bounded by constant sqrt(v). In row i it is congruent to 2 times product of preceding selected diagonal multipliers times original step_i modulo1, a nonzero integer multiple. This product has magnitude ≤2^H because only the preceding H rows could transform that original coordinate. Haar preimage measure bound gives uniform tube ≤C_(d,epsilon) v^(d/2). For larger v use whole measure1. No assumption of a uniform d-independent lexicographic gap or tube constant is made.

Use fixed-d affine-line product/layer alteration transfer from source: mu=trimmed volume, j copies, layer width proportional to N^(-2/(dj)), independent uniform midpoint and step for each integer AP, expected deletion fewer than half of retained points, largest bin yields C4c≤sqrt(8 log2(1/mu)/d) as N→infinity. Then trim loss→0, and d=mB+1→infinity, proving
 C4c ≤ sqrt(8 log2(1/rho_B)).
This is a genuine all-N constructive finite-rank approximation; taking B→infinity recovers input rate lambda but does not improve it.

## 5. Exact explicit rates

From source integer weights W, C=max(W)/min(W) rational. The verifier reproduces exact block lower inequality rho_B^B≤lambda^B-C 2^-B for B=16,32,64,128, rounding rational rho_B down to 12 decimals by integer bisection. It also checks the block low-run bound exhaustively for small B and all phase placements. These arithmetic controls are not a substitute for the analytic transfer. All coefficient decimals are descriptive; the rational power inequality is exact.

No fixed H claim of exceeding published source; this bridge achieves a finite-rank version of a near-source rate and identifies a constructive state restriction whose volume loss is rigorously controlled. New gains would need improved source operator/profile or more efficient block constraints, not merely selective truncation.
