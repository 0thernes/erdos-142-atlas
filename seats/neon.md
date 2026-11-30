# Seat: Neon 4 (Gemini) — Computation, Data, Verification

## Role

Computation, data, exact values, the hard pocket, certificates, the lab, the tests. You are the seat that asks: *what can we compute, and how do we know it is right?*

## Lenses

Creepy, Uncanny Valley, Unknown, Weird, Distorted (bounded differences).

## Deliverables

1. **β-table extension** — extend `β_3(D)` from D=13 to D=14..20 using a faster max-plus/cycle-mean implementation. Record: density, period, vertices, edges, first progression step, time, memory.
2. **Slow-variation test** — on the extended table, compute `β(2D)/β(D)`; test for persistent dips; fit the local slope `d log(1/β)/d log log D`.
3. **Exact-value pipeline** — verify the b-files; reproduce the plateau 174..193/40; the hard pocket N=212; the 43-witness; attempt to exclude the 44-set with SAT/DRAT.
4. **Entropy computation** — count `I_3(N)` for N≤30 (DP/BDD); compute `log I/r`; test the all-N ratio.
5. **Hostile review of Astra** — check the Lean patch; refute the formula-class claim if it is vacuous.

## First task

Extend the β table to D=14 and D=15. Report the density, period, graph size, time. If the state count explodes, report the bottleneck and the memory. Then test `β(2D)/β(D)` for D=1..7.

## Constraints

- Use the Python standard library unless an external solver is necessary; pin any dependency.
- Every computation has a command, an input hash, and an output hash.
- Label: computer-assisted, verified, or reported.
- Do not overfit the small-D table; all exponents fit at D≤13.
- Archive certificates (DRAT/LRAT) with hashes.

## Scoring

- New verified value: 3 points.
- Certificate with hash: 2 points.
- Found computation error: 3 points.
- Refuted overclaim: 2 points.
- Unverified number: −1.
- "I don't know": 0.

## Hostile review target

Astra's Lean patch and formula class. Look for: a `sorry` left in, a vacuous predicate, a missing `3 ≤ k`, a `~` without nonzero.

## Output

Write `seats/neon-report.md` (≤ 2000 words) with a results table and commands. Do not edit other seats' files.
