# Frontier 4a · Two scores for ternary cap sets

**11 December 2026 · computer-assisted · conditional on Lu’s filling result**

The 32-step calculation gives a candidate **Λ > 2.22965686417**, where Λ is the limiting nth root of the largest cap size in 𝔽₃ⁿ. This improves the decimal listed by Jack Linge by **0.00000725827**. Priority and independent mathematical review are open. No interval estimate for Erdős #142 follows here.

[Paper](paper.pdf) · [Source](paper.tex) · [Local arithmetic check](verify_walk.py) · [Complete 4a package](https://github.com/0thernes/erdos-142-ten-frontiers/tree/30528345af76f4597fff1fab317832fef6ad5cdd/capacity32)

| Comparison | Lower endpoint | Evidence |
|---|---:|---|
| [ZeHua Lu](https://arxiv.org/abs/2611.30110v1) | 2.22920646813 | Preprint, earlier project work checked round 9 |
| [Alexander LaVerdi](https://github.com/alexanderlvdi/capset-lower-bound-/tree/aa3817c) | 2.2296357841 | Reported, variable-length windows |
| [Jack Linge](https://github.com/teorth/optimizationproblems/pull/525) | 2.2296496059 | Starred entry, merged December 5, 33-step gadget |
| [Donahue project](https://github.com/0thernes/erdos-142-ten-frontiers/tree/30528345af76f4597fff1fab317832fef6ad5cdd/capacity32) | 2.22965686417 | Conditional candidate, 32 steps, two exact checks |

## What changed

Use Linge’s 27 masks, including blocker 236. Admit a closed walk if it contains the blocker. For the other walks impose two tests. In the first port state a compatible triple would have 64 zero source ports, but the walks allow at most 63. In the second state a compatible triple scores at most 98, while the walks require at least 99. The second score has slack on one type of triple. This replaces the table of prefix windows.

The five rational steps start from 2 via a nine-point cap in three dimensions. No listed decimal is an input. Each round checks four strict grouping inequalities and one main and two tilted transfer matrices in dimension 1,144. The two programs use different rounding and spectral tests.

## Reproduce and challenge

Run `python -B lab/capacity32/verify_walk.py` from this checkout with Python 3.10 or newer. No dependencies or network access are needed. The final main and two tail margins should read `175945892, 62580831080583938, 5699240714321110` in units of 10⁻¹⁸.

The [pinned Lean 4.36.0 proofs and second checker](https://github.com/0thernes/erdos-142-ten-frontiers/tree/30528345af76f4597fff1fab317832fef6ad5cdd/capacity32) cover synchronization, positive-vector inequalities for all powers of the 15 rounded matrices and the finite arithmetic. They are separate from this repository’s Lean inventory. The dynamic program, the seven-dimensional alphabet, Lu’s Lemma 5.1 and Proposition 5.2, and the asymptotic transfer are outside the Lean formalization. The highest-value review is to reconstruct the filling theorem from its hypotheses and check the walk-to-record correspondence.

Alexander Stephen Donahue directed this AI-assisted contribution to the collaborative Erdős #142 project. Lu supplied the recursion and filling argument, LaVerdi developed variable-length walks, and Linge identified the eight-bit gadget. The two checkers come from the same project and share those inputs.
