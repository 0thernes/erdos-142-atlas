# A bounded counterexample to nonlinear prefix-quadratic carry correction
25 December 2026. Private scoped research. No novelty or global 4c bound claim.

## Context
Elsholtz and Roth, arXiv:2611.40206v1, §7 (https://arxiv.org/html/2611.40206v1), place the reducibility/potential approach below density rate J_infinity≈0.84143, yielding a method coefficient floor >1.41; their particular two-floors-lower tower recurrence has a distinct >2.09 method floor. These do not constrain arbitrary 4c constructions. Here we investigate a different concrete coordinate-dependent score, not a claim about all nonlinear corrections.

For an n-digit word w, let P_i(w)=sum of first i digits in least-significant-first order; define L(w)=sum_i P_i(w), Q(w)=sum_i P_i(w)^2, and Q_rev(w)=Q(reverse w). Unlike an additive digit score, Q includes interactions between all earlier digits, since expanding it gives a position-dependent quadratic form. In a digitwise midpoint equality (no carry), equality of Q implies all words equal by strict convexity and invertibility of prefix sums. Its range is only O(n^3 B^2), so by itself it retains the attractive one-time quadratic-in-radix label cost. The question is whether Q can safely handle actual integer carries. No: the following bounded-height witness works even with simultaneous stronger score restrictions.

## Theorem
For every odd radix B=2v-1≥11, there are three distinct valid 60-digit words forming a proper integer AP with equal:
* full digit multisets (thus every position-independent additive digit score, including ordinary sum of squares);
* L, the sum of digit prefixes;
* Q, the squared-prefix score;
* Q_rev, the squared-suffix score.

This disproves protection of every such score fiber in the unrestricted full digit box for these nonlinear statistics. It does not exclude a carefully chosen score fiber, a different alphabet, arbitrary nonlinear functions, or a nonlocal construction that removes these specific words.

## Exact proof by five balanced pairs
The familiar odd-radix trap has three digits X=(1,v,0), Y=(v,0,1), Z=(0,v,1). Raw digit second difference equals (-B,B+1,-1), so the weighted integer midpoint identity holds. All three digits are permutations of one multiset, and all digits are within [0,B-1]. Prefix second differences are (-B,1,0). Let D1=L(X)+L(Z)-2L(Y)=-2v+2, D2=Q(X)+Q(Z)-2Q(Y)=-2v^2+2v+2, and Dw=sum_i i*(P_i(X)+P_i(Z)-2P_i(Y))=-2v+3. Their common digit sum is S=v+1.

For a common complement center C with v≤C≤B-1, negate each digit and add C. This gives another valid integer AP with common digit multiset and common digit sum 3C-S. Prefixes transform as P_i → Ci-P_i. Now concatenate an original and complemented block, in either order. In either pair each channel has the same multiset and the same prefix linear sum, even when the pair starts after a common previous digit total H: within-pair linear deviations cancel because complement reverses them, and every block has a channel-independent digit sum. The two possible pair Q second differences are therefore
E_plusminus(C)=2D2-2C Dw-2S D1;
E_minusplus(C)=2D2-2C Dw+2(3C-S)D1.
These formulae are independent of H, as the offset terms +2H D1 and -2H D1 cancel. This crucially handles arbitrary preceding blocks, not merely isolated quadratic scores.

Use the five pairs
(C,order)=(v,+-),(v,-+),(v+2,-+),(v+4,+-),(2v-2,+-).
All four centers lie between v and B-1 for v≥6. Their Q second differences are respectively
4v^2-2v,
-8v^2+10v,
-8v^2-6v+12,
4v^2+14v-24,
8v^2-16v+12.
The sum is identically zero. Concatenate these pairs into three 30-digit words. They form a proper integer AP because each constituent trap is an exact AP and each successive block contributes its identity multiplied by a power of B. All three full digit multisets and prefix linear sums agree; their Q second difference is zero, but individual Q scores may differ.

Append a second copy of these three words with endpoint roles interchanged (not reversed digit order). Prefix offsets entering the second copy are identical across channels because total digit sums agree. For any two roles, the effect of this common offset on the Q difference is twice the offset times the difference of their prefix linear sums, which is zero. Thus the new endpoints have exactly equal Q, while their second difference against the midpoint remains zero. All three Q scores agree. The total 60-digit words remain a proper AP with equal multisets/linear prefixes. Finally, suffix prefix-square score is determined by total digit sum T and the reversed sequence T-P_i of prefixes (including P_0=0 rather than P_n=T). Since T,L,Q all coincide across the words, Q_rev also agrees. This completes the proof.

## Density and honest boundary
The score Q has only O(n^3 B^2) possible labels and is strictly convex in the digit vector, so it was a concrete promising nonlinear replacement for a standard squared-digit sum. The fixed height 60 trap holds for every sufficiently large odd B, not a witness whose dimension grows with radix, and survives adding suffix quadratic and every additive score. At any greater height, appending common digits preserves equal full histogram, L and Q (and hence Q_rev). This is a disproof of the universal fiber-separation mechanism; it does not imply that a suitably expurgated high-density fiber cannot evade it.

Further candidate direction: use a proper nonlocal subfiber with a checksum of higher prefix-path moments or another positional shape statistic, but require a quantitative bound on actual occupied labels and all surviving carry paths. Simply fixing additional polynomial moments may multiply label cost or admit further balanced block traps. No high-density safe construction or new coefficient achieved here.

## Replay
python -X utf8 verify.py. Pure standard-library integer computations across 1,000 odd bases B=11..2009, five pair energy identities each, 25,000 common-offset controls, full 60-position signed carry path, exact integer AP and all score/histogram equalities. Seven explicit examples retained in result.json. Algebra proves the unbounded family; finite replay is only regression. No Lean or public action.
