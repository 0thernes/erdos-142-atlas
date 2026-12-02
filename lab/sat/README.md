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
agree on the exact value of r_k(N). It does not reproduce the repository's
large "312 SAT proofs" figure: that number is an archived log with LRAT
traces, and this kit neither reads nor re-checks those traces. It does not
produce a proof of any upper bound either, because the bundled solver writes
no proof trace. See [TRUSTED_BASE.md](TRUSTED_BASE.md) for the trusted base
and the exact label this work carries.

## Files

| file | role |
|---|---|
| encode.py | the CNF encoder, with a dump mode for checking one instance by hand |
| solve.py | the solver front end: python-sat when available, DPLL otherwise |
| dpll.py | a complete standard-library DPLL with a cardinality side condition |
| bruteforce.py | the independent enumerator used as the cross-check |
| instances.json | the pinned instances and their expected values, with provenance |
| smoke.py | the fast run over the pinned set |
| test_sat_kit.py | the regression tests |
| TRUSTED_BASE.md | what is assumed, what is proved, and how the work is labelled |

## Conventions

- r_k(N) is indexed by the interval length N, the same convention as OEIS
  A003002 and the rest of the repository.
- A progression is non-constant: the common difference satisfies d >= 1. A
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
