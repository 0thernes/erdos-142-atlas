# Projected counting for Atlas issue 12

Alexander Stephen Donahue · 17 December 2026 · [ORCID 0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648)

[Paper](ProjectedCounts.pdf) · [LaTeX](ProjectedCounts.tex) · [Census and 38 exceptional sets](ProjectedCounts.json) · [Issue 12](https://github.com/0thernes/erdos-142-atlas/issues/12)

All 21 counts agree with the original census. There are 26,627 distinct projections across the 21 instances, including 38 exceptional sets. The other 18 instances have zero exceptions. Here a projection is the increasing list of selected sites at one fixed prime and tail.

| Prime | Tail | Sites | Chosen | Total | Exceptional |
|---:|---:|---:|---:|---:|---:|
| 5 | 1 | 21 | 5 | 24 | 3 |
| 5 | 2 | 22 | 6 | 112 | 27 |
| 7 | 2 | 44 | 8 | 267 | 8 |

## Replay

Run in this directory with Python 3.10 or later and Lean 4.35.0. The first script needs python-sat, tested with version 1.9.dev25 and Python 3.12.10. The second needs only the standard library. If the original Census.txt is absent, omit `--reference Census.txt`.

```sh
python -m pip install python-sat==1.9.dev25
python -B ProjectedCounts.py --check ProjectedCounts.json
python -B CheckProjected.py --reference Census.txt
lean +leanprover/lean4:v4.35.0 ProjectedWitnesses.lean
```

Use `python -B ProjectedCounts.py --output independent.json` to generate a fresh file without reading any stored counts. Build the paper with `tectonic ProjectedCounts.tex`. The Python code does not import the earlier singleton-word or SAT scripts.

## Verification boundary

* [ProjectedCounts.py](ProjectedCounts.py) uses CaDiCaL 1.9.5 through PySAT. It writes all progression clauses and encodes exact size with bidirectional Boolean prefix thresholds. Two partitions into mandatory progressions speed up counting. Each solution is checked by bit shifts of the unselected sites. Its blocker contains only the negations of selected site variables. Equal size makes that blocker exact. Every case runs to UNSAT. Unknown status or a repeated site set fails the run.
* [CheckProjected.py](CheckProjected.py) generates full-class sets combinatorially. At both 5 and 7 it independently enumerates every feasible increasing subset, with bounds from uncovered progressions and gaps. It checks the sorted exceptional lists, both digests for all 21 instances, the literal Lean arrays and optionally the prior counts. Five negative controls remove a row, change a count, duplicate an exception and corrupt each digest in turn. At primes 11 through 23 the checker compares against the prediction of no exceptions. To test completeness there, rerun the SAT command.
* [ProjectedWitnesses.lean](ProjectedWitnesses.lean) checks the three lists of exceptional sets by kernel reduction using Std only. It rejects an unhit progression example and a transversal with a full class. The three positive theorems have no axiom dependencies. They prove the presence of these witnesses. The counts and exhaustiveness depend on the software runs.
* For each case the digest input is a lexicographically sorted sequence of strictly increasing integer tuples. Each tuple is rendered as decimal ASCII integers separated by commas, no spaces, ending with one LF. An empty sequence hashes the empty byte string.

This is a finite computational replication of [the prime-length package](https://github.com/0thernes/erdos-142-frontier-dossier/tree/a2137ec77a84988e3a507e8778660a01a017c9de/lab/prime_thresholds). It leaves the general asymptotic of Erdős 142 open.

Code is available under MIT OR Apache-2.0. Text and data are CC BY 4.0.
