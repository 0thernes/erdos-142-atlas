# Exact cyclic reset-order counterexample

25 December 2026 UTC. Scoped evidence; no unrestricted 4c claim.

For radix B=24m+4, m≥1, three two-digit least-significant-first segments A=(16m+3,14m+3), V=(8m+2,6m+2), W=(1,22m+5) are valid reset words in the even-tail-run language (central-even singleton C or odd pair TT). With Q=B², R=(Q−1)/3, their integer segment values satisfy v=a−R, w=a+R+1. The rotations (A,V,W), (V,W,A), (W,A,V) have ordinary integer second difference (Q−1)(Q−1−3R)=0 and distinct endpoints. There is a nonzero internal carry. Repeating each six-digit word j times gives proper integer APs at every length 6j.

The return-block sequences are cyclic rotations of one another. Thus ANY cyclic-rotation-invariant score, including all cyclic k-grams with actual values or arbitrary nonlinear function of the full cyclic order, has a contaminated fibre in this language at these radices and lengths. This is existential universal-fibre obstruction only. Linear/noncyclic prefix scores are not excluded (linear bigram histograms differ in the exact fixture), nor selected partial-bin density or all radix sequences.

Replay:
- py -3.12 -B verify.py
- lean +leanprover/lean4:v4.36.0 -o CyclicResetOrder.olean CyclicResetOrder.lean
- LEAN_PATH=this directory; elan run leanprover/lean4:v4.36.0 leanchecker --fresh CyclicResetOrder
- tectonic --keep-logs paper.tex

Exact replay passed 1,002 parametric radix instances incl m=10^12, 4,008 repeated integer APs with actual carries and reset acceptance, 24,048 cyclic k-gram controls and 4,008 linear-scope negative controls. Five Lean arithmetic declarations compile and independently fresh-check with standard axioms only. The reset/block and cyclic-score consequences are elementary paper proofs, not claimed entirely Lean formalized. AMS PDF compiles without TeX warnings (machine Fontconfig notice only). Discovery-only find.py is excluded from the manifest.
