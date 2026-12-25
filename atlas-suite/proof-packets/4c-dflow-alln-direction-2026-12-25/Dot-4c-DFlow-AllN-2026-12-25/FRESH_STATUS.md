# Verification receipt
Main DFlowAllN.lean: Lean4.35.0 + pinned Mathlib 56a005855ea17
ordinary build exit0; independent leanchecker --fresh DFlowAllN exit0.
WordRothJoin.lean: ordinary build exit0; separate leanchecker
WordRothJoin (normal, not --fresh) exit0. This checks the target
join after the separate main fresh replay; no independent recursive
fresh verification of all joined imports is claimed.
18 main +7 canonical join named reports use only standard axioms.
Exact Python AP and square-gap replays exit0, source digest checks PASS.
Tectonic AMS paper exit0, no overfull/missing characters in final log
(host Fontconfig configuration notice only).
