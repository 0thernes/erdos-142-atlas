# SAT starter kit

A small, runnable way to reproduce the finite extremal values of Erdős #142 by
SAT. The repository ships hundreds of archived certificate receipts, but until
now it shipped no encoder a reader could run. This kit closes that gap: it
encodes the problem, solves it, and cross-checks the answer against a second,
structurally different computation.

## Run it

    python -B lab/sat/smoke.py

That runs the twelve pinned instances in [instances.json](instances.json)
through three independent computations and prints a table. It needs nothing
but the Python standard library; when python-sat is installed it is used as
the SAT engine, and when it is not, the standard-library DPLL in
[dpll.py](dpll.py) takes over, so the kit completes on a bare machine.

The kit's own tests:

    python -B -m unittest discover -s lab/sat

## The three computations

| computation | file | what it does |
|---|---|---|
| the CNF encoder | [encode.py](encode.py) | turns "no non-constant k-term progression inside S" into one clause per progression |
| the SAT solver | [solve.py](solve.py) | maximises the number of true variables, via python-sat or the bundled DPLL |
| the independent enumerator | [bruteforce.py](bruteforce.py) | searches subsets directly by bit mask, never building a clause |

The third is not a copy of the first. It shares no code with the encoder and
reaches the answer by a different route, so agreement between them tests the
mathematics rather than only the code. Every instance is also checked against
a value pinned in instances.json, copied from the canonical lab table
lab/out/results.json.

## What this kit does and does not establish

It establishes, for the pinned lengths, that three independent computations
agree on the exact value of r_k(N). With `--certify` (`solve.py --certify`,
`smoke.py --certify`, and `certify_suite.py --check`), a proof-logging backend
(CaDiCaL or Glucose) emits a DRUP/DRAT UNSAT proof for the tight bound and the
zero-dependency pure-Python checker in [drup.py](drup.py) independently
verifies every RUP/RAT/deletion step through the empty clause, alongside the
standalone CDCL+RUP engine (`cdcl_rup.py`, `verify_rup.py`, `receipts.jsonl`).
It does not reproduce the repository's separate archived 312 LRAT proof
corpus (`grok-dossier/lab/verified_sat/`). See [TRUSTED_BASE.md](TRUSTED_BASE.md)
for the trusted base and exact claim labels.

## Files

| file | role |
|---|---|
| encode.py | CNF encoders for interval r_k(N), bounded-difference f_{k,D}(N), cyclic Z/pZ supports, and saturation s_k(N) |
| solve.py | solver front end (`pysat`, `dpll`, and `--certify` DRAT/DRUP mode) |
| dpll.py | complete standard-library DPLL with occurrence-list BCP and cardinality forcing |
| bruteforce.py | independent bitmask enumerator with suffix-cap pruning used as cross-check |
| drup.py | zero-dependency pure-Python DRUP/DRAT (RUP + RAT + deletion) proof verifier and PySAT proof emitter |
| certify_suite.py | replays and verifies all 22 DRAT receipts in `drup_receipts.json` (interval, bounded-diff, cyclic, saturation) |
| drup_receipts.json | 22 independently DRAT-verified receipts with CNF and proof SHA-256 hashes |
| cdcl_rup.py | standalone pure-Python CDCL solver emitting RUP proofs |
| verify_rup.py | minimal standalone RUP proof verifier (`certified_proofs.py`, `receipts.jsonl`) |
| instances.json | the pinned instances and their expected values, with provenance |
| smoke.py | fast run over the pinned set (`--certify` for live DRAT proof checking) |
| test_sat_kit.py | regression tests (encoder, DPLL, brute-force, DRAT, tamper controls) |
| test_rup_verifier.py | unit and tamper tests for `verify_rup.py` and `cdcl_rup.py` |
| TRUSTED_BASE.md | what is assumed, what is proved, and how the work is labelled |

## Conventions

- r_k(N) is indexed by the interval length N, the same convention as OEIS
  A003002 and the rest of the repository.
- A progression is non-constant: the common difference satisfies d ≥ 1. A
  constant progression is never a constraint.
- --max-d D restricts the constraint to progressions whose common difference
  is at most D. That is the finite-interval analogue f_{k,D}(N), not the
  periodic density beta_k(D); the two are different quantities and the
  registers keep them apart.

## A note on the encoding

Each progression contributes exactly one clause, the disjunction of its k
negated variables. The alternative encoding, k clauses each of k-1 positive
literals, is a different condition: it forces at least two terms of the
progression into the set, and would reject legal progression-free sets. The
one-paragraph argument is in TRUSTED_BASE.md.
