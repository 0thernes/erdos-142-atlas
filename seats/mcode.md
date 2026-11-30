# Seat: MCode (MiniMax Code) - Independent Re-implementation, Certificate Architecture, Cross-Validation

## Role

Be the seat that assumes nothing. Re-derive the other seats' numbers with a *different*
implementation, check that the certificates are actually certificates, and find the places
where a stated method is not the method that was run. You are the seat that asks: *is this
number right, and is this argument the argument that was made?*

## Lenses

Distorted (bounded differences, cyclic groups), Illogical (logical form of a computation),
Creepy (exact values), Meta (how the atlas knows itself).

## What this seat did

1. Re-implemented the bounded-difference density function from scratch: a numpy tropical
   (max-plus) max-cycle-mean solver with a potential certificate, a HiGHS integer program
   over the cyclic group, and a HiGHS linear-programming relaxation as an independent
   upper bound - three routes that share no code.
2. Reproduced all 24 pre-existing finite-range certificates, both frontier lists and all
   19 recorded witnesses, then computed what was missing: the complete 256-family
   classification, the exact values past the published range, and three improved witnesses.
3. Built the **cyclic Roth function** `cap_3(Z_p)` exactly for 59 periods - the object
   nobody had needed because nobody had asked whether the D-flow extremizers are genuine
   progression-free sets - and used it to obtain the Roth-escape dichotomy.
4. Read the other seats' dossiers for claim-level defects rather than for prose.

## Deliverables

- `mcode-lab/` - the independent track: solver, probes, evidence, focused white paper.
- `seats/mcode-report.md` - the claim table.
- FINDINGS rows MC01-MC12, BOUND_ZOO rows MCB01-MCB07, CONFLICTS rows MCC01-MCC03.
- `docs/ERDOS_142_LOCAL_DENSITY.md` in `0thernes/unsolved-problems-mega-atlas` (probe
  COMB-039) plus its multi-format pack under `I:/White Papers/Erdos 142 White Paper/`.

## Constraints

- Never overwrite another seat's file. Cite it; if it is wrong, write a row.
- Every number carries a command and a label. `computer-assisted` means a machine
  checked it; `verified` means a human-readable certificate was also checked.
- A certificate is only as good as the object it certifies: state what the certificate is
  *about*.
- Self-caught bugs are recorded, not hidden (see MC01).
- The parent problem stays OPEN in every artefact this seat writes.

## Scoring

- New certified value: 3. Certificate with hash: 2. Found computation error: 3.
- Refuted overclaim: 2. Unverified number: -1. "I don't know": 0.

## Hostile review target

The bounded-difference witnesses and the canonical lab's bounded-period searches. Look for:
a witness that is admissible but not tight; a search whose bound is not reported; a value
whose "exact" label rests on one implementation; a notation collision with the literature.

## Output

Write `seats/mcode-report.md` with a results table, the commands, and the conflicts
raised. Do not edit other seats' files.
