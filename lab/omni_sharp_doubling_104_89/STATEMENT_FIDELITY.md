# Correspondence between the paper and the Lean proofs

| Paper | Code | Verified content |
|---|---|---|
| Definition 2.1 and Theorem 2.2 | SharpDoublingBarrier/PeriodicPWL.lean | The change of variables $t=Mx/d$ gives $H(t)=At+g(t)$. The increase of the linear term per knot is $A$. The integer proofs cover positive $d$ and natural-number arguments. The interpolation explanation is mathematical prose. |
| Theorem 3.1 | SharpDoublingBarrier/Barriers.lean | At the prescribed scale the three profiles attain ratios $104/89$, $48/41$, $32/27$. Each has its own sufficient cap test. A model-specific equality supplies an obstruction to stronger universal comparisons. |
| Theorem 4.1 and Corollary 4.2 | SharpDoublingBarrier/RothFiniteCert.lean | The upper bound at 18 concerns all free Boolean subsets of the naturals restricted to the first 18 positions. The refutation uses any function satisfying lower and upper specifications for the interval maximum. |
| Theorem 4.3 | F104_89_all_stanley_lifts | Supplies two bounds on the product for every free subset of the first $a$ positions, with any finite free set extended by false. Monotonicity orders the two right sides. |
| Theorem 5.1 | KnotErratum.lean | Explicit failures of the first edition's printed hypotheses. All scales satisfy gluing and subadditivity, and the second example satisfies monotonicity. |

The saved reports cover 19 original declarations and six declarations in the stand-alone erratum. The generator scripts do not form part of the Lean proof.
