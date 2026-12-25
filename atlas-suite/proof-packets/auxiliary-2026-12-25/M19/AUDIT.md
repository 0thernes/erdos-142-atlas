# M19: finite cyclic five-progression exact maxima, continuation of Wave107

For each n, define r5_cyc(n) as the maximum cardinality of A ⊆ Z/nZ containing no five **pairwise distinct** terms x, x+d, ..., x+4d modulo n. This is the exact Wave107 `Cyclic5APFree` predicate with 1 ≤ d < n and order(d) ≥ 5 (equivalently n ∤ 2d,3d,4d). It is not the integer interval r5(N), and is not any asymptotic constant or Erdős #142 solution.

Prior source: [Wave107 AllKSA2LasserreAnd5APExtremals.lean](https://github.com/0thernes/erdos-142-kelleymeka-f5-gt12-nilbohr-allk-sa2-lasserre-and-shannon-1mod4/blob/6cce9ab00295e10af274169f1ddad9408330c025/Wave8Apex/AllKSA2LasserreAnd5APExtremals.lean#L1062) establishes exact maxima via its sound mask checker for n=5..13. Source and fresh-built dependency .olean hashes in receipt.json. New exact finite results:

| n | r5_cyc(n) | status |
|---:|---:|---|
|14|8|Lean kernel elaboration + checked DAG|
|15|12|Lean kernel elaboration + checked DAG|
|16|10|Lean kernel elaboration + checked DAG|
|17|9|checked DAG, not Lean|
|18|10|checked DAG, not Lean|
|19|10|checked DAG, not Lean|
|20|16|Lean kernel elaboration + checked DAG|
|21|12|checked DAG, not Lean|
|22|12|checked DAG, not Lean|

`Cyclic5Continuation.lean` proves upper, lower and aggregate exact universal statement for the four Lean moduli, using the pinned source's `noCyclic5APFree_of_checker`, `cardBool`, and `Cyclic5APFree`. Lean 4.36.0 compilation exit 0; separate `leanchecker --fresh Cyclic5Continuation` exit 0; all twelve named `#print axioms` reports contain only standard axioms `[propext, Classical.choice, Quot.sound]` (lower witnesses use only `[propext, Quot.sound]`), no `sorryAx` or `native_decide`. See build.log. Other five moduli are computational exact certificates and are not asserted Lean proofs. No global priority assertion; this continuation is beyond the cited Wave107 range only.

Upper proof DAG certificate: an AP-free subset of size k+1 would have complement hitting every AP support with at most n-k-1 points. A refutation state gives the bitset of currently unhit APs and remaining budget. Each zero-budget leaf has ≥1 unhit AP. Each disjoint-packing leaf exhibits >budget disjoint unhit supports. Each branch selects an unhit 5-support and recursively excludes all five ways of hitting it, each with budget-1. The checker validates every state and transition in topological order, including exact root, computes supports from modular arithmetic independently of the producer, and validates witnesses. All nine compressed proof files have been independently checked under Python -O with explicit exceptions; all nine altered-bound negative controls rejected. Seven further root, branch, packing, zero-budget and same-cardinality invalid-witness controls rejected (16 negative controls total). 142,167 DAG nodes in the nine checked packets. In addition, `replay.py` independently exhausts descending cardinality layers and `independent-hitting-replay.py` searches with a different complement/hitting-set method, each also reproducing published 5..13 values as a sanity check.

M16 remains unsolved at end-to-end Lean scope: exact 70 published as computer-assisted, finite checked lower 70 and upper 72, 13,795 historical LRAT inputs and reported 288.6 GB proof streams omitted, geometry-to-numbered-clause and checked-refutation composition still open. This work does not change M16 or M18 standing, nor any exact 4a/4b/4c constant. No GitHub push or external dissemination.
