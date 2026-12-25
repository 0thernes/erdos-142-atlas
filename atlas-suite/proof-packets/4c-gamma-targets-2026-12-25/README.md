# 4c gamma-shell barrier and carry-target engine

25 December 2026. Mathematical research material, unrefereed; no priority claim or new 4c bound.

* [Gamma analytic proof](gamma/paper.tex): a sharp classical mixed-radix carry-free single unweighted Euclidean-shell barrier, binary coefficient 2 sqrt(2). Does not cover thick annuli, arbitrary carry-aware or nonseparable constructions, or furnish a universal lower bound on 4c. Exact finite tests support the analytic argument but the argument is not formalized end-to-end.
* [Interactive conditional target engine](targets/4c-Exact-Target-Engine.html): 38 exact rational target budgets including sub-2 and zero targets. These are design goals, not achieved results; the hypothetical cap tag rate requires an unproved transfer.
* [CarryTargets.lean](targets/CarryTargets.lean): 11 named statements including infinite equal-score carry counterexample identities and arithmetic comparisons; Lean 4.35.0 fresh kernel replay previously passed. Axiom log included; only standard axioms. The full asymptotic 4c theorem is not certified by these statements.

The historical starred reference in the target engine is a dated numerical comparator, not an assertion of current global leadership or exactness. The original browser result is historical; the included browser harness is adapted to accept BROWSER_EXECUTABLE instead of a machine-specific path.

## Replay

For gamma: change into gamma and run python -X utf8 verify.py. Compare result.json to the provided result.
For targets: change into targets and run python -X utf8 build-target-engine.py. Compare outputs targets.json, carry-replay.json and HTML. Lean: lean -o CarryTargets.olean CarryTargets.lean; then with this directory in LEAN_PATH, leanchecker --fresh CarryTargets. Browser: set BROWSER_EXECUTABLE to a compatible Chromium executable and run node browser-test.js with a Node release supporting global WebSocket.

SHA256SUMS records all included files except itself, normalized to UTF-8 LF. source-hashes.json records the authenticated original byte hashes of copied files before normalization and public presentation edits. No local paths or compiled private artifacts are included.
