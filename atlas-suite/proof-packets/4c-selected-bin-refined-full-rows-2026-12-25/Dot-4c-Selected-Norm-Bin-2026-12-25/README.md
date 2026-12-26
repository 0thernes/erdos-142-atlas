# Selected norm-bin obstruction and two noncyclic prefix gates

25 December 2026 UTC. Private mathematical research. No public/atlas update or general 4c claim.

## Selected-bin theorem (not just universal-fibre counterexample)
For any radix B≥2 and full interval [0,W] with W≥ceil(B/2), use a shared histogram carry trade of length l=4 even or l=3 odd and shared Q0=ceil(B/2)^2+1. EVERY selected squared-norm bin Q in [Q0,Q0+(n−l−4)W²] contains a proper carried integer AP, by padding the trade with endpoint digits, four squares and zeros. Low and high extreme bin entropy bounds plus the last-digit constraint prove log(B^n/|H_Q|)/sqrt(n log B)→∞ uniformly for AP-free single full norm fibres, including growing odd/even radices.

The paper extends this to integer-centered norms on translated super-half intervals, and to arbitrary supports containing a center and a complete one-sided contiguous core of length ≥ρ times maximum distance (fixed ρ>0), provided a uniformly bounded-length equal-norm carry trade exists. In even B, any support of size >B/2 has such a length-four trade. No claim for arbitrary partial subsets, additional features, arbitrary scattered support without such a core, or noninteger/external centers.

## Noncyclic prefix mechanisms
- If deterministic q-state affine telescoping correction demands exact carry alignment on ALL locally feasible diagonal transitions, each row S has |S|≤(B+q)/2. Max transformed row value plus modular reflection yields proof even for noninjective map. State count o(B) cannot give density root >1/2 asymptotically. Global co-reachability-only alignment is outside scope.
- For any even radix and arbitrary S, let A contain all endpoint digits participating in a local carry ±B, I=S\A. Require after A-digit one fixed successor parity, after I unrestricted. This guarantees carry-free accepted words but density ≤2(1/2+1/B)^n. Per-parity minimum midpoint reflection gives |I_p|+|S_p|≤B/2+1, including B≡2 mod4. This is a particular actual-value stateful repair, not an unrestricted prefix bound.

## Verified formal dependency and receipts
Mathlib 4.35.0 pinned commit: 56a005855ea17e0b0958f73ec801ae140b0a1679. Mathlib/NumberTheory/SumFourSquares.lean SHA256 8b190ac572c9e15bdbd1dabcf281fa7ae797ca7d17b485bc74e9b6b7b5bd9ed4, theorem Nat.sum_four_squares. SelectedNormBin.lean imports this theorem, not an assumed representability premise. Three declarations (boundedPadding, selectedNormBad, selectedNormBadOdd) compile with standard axioms only and independent recursive leanchecker --fresh SelectedNormBin EXIT0 after 210.1 seconds. The Lean theorems prove actual list lengths, digit bounds, exact selected squared norm, ordinary AP equality and unequal endpoints for unshifted even/odd cases. Centered/core entropy and prefix gates are ordinary mathematical proofs, not claimed fully Lean-formalized.

Exact replay: 209,440 exhaustive selected-bin witnesses; 1,200 larger selected bins; 882 exact peak-bin controls; 816 centered selected bins; 432 partial-core bins; 87,372 successor-support checks; 323,190 affine-alignment triples. All passed. AMS PDF builds without TeX warnings (Fontconfig notice only).

## Reproduce
- py -3.12 -B verify.py
- Set LEAN_PATH to build/lib/lean directories for all packages of pinned Mathlib 4.35.0; lean +leanprover/lean4:v4.35.0 -o SelectedNormBin.olean SelectedNormBin.lean
- Prepend this directory to LEAN_PATH; leanchecker +leanprover/lean4:v4.35.0 --fresh SelectedNormBin
- tectonic --keep-logs paper.tex
