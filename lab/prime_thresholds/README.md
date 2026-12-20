# Prime-length progressions and exact mixed thresholds

## All primes from five · computer-assisted

The [combined argument](allprime/README.md) proves the first impossible length $p(p-1)+3$ for a progression-free color and $p+1$ singleton colors. Its four native calculations cover 13, 17, 19 and 23. A separate [kernel proof for 13](https://github.com/0thernes/erdos-142-frontier-dossier/tree/82b67606efc5227a2dd0c9c1ce645b47776ecdba/lab/prime_thresholds/kernel13) reduces the kernel-only gap to 17, 19 and 23. The [issue](https://github.com/0thernes/erdos-142-frontier-dossier/issues/7) tracks these stronger requirements. See the original component reports below for their narrower scope.

## A checked threshold at 11

[Paper](kernel11/Threshold11.pdf) · [TeX](kernel11/Threshold11.tex) · [Lean](kernel11/Final11.lean) · [Reproduction](kernel11/README.md)

At 112 sites, twelve points suffice to hit every 11-term arithmetic progression. At 113 sites every transversal has at least thirteen points. The proof checks all 66 surplus allocations and transports the finite computation to the pinned MRST definitions. This verifies one threshold independently of the projected counting results.

## Projected count replication · 17 December 2026

[Paper](ProjectedCounts.pdf) · [Source](ProjectedCounts.tex) · [Independent checks and replay](PROJECTED_COUNTS.md) · [Witnesses in Lean](ProjectedWitnesses.lean)

A separate exact-cardinality SAT encoding recovers 26,627 distinct site sets across the 21 instances. The 38 exceptions occur at $(p,s)=(5,1),(5,2),(7,2)$ with multiplicities 3, 27 and 8. A direct search checks the complete small lists at 5 and 7. Lean verifies the exhibited exceptions. Exhaustiveness over all 21 rows is a computational result.

The separate [MRST project at bc1decf](https://github.com/0thernes/erdos142-mrst-all-prime/blob/bc1decf57c303804575d6f3299f13d32f3135555/Solution.lean) supplies the connected Lean threshold argument for primes at least 29 and the cases 5 and 7. The [separate kernel proof at 11](kernel11/README.md) now covers the first intermediate prime. [Dossier issue 7](https://github.com/0thernes/erdos-142-frontier-dossier/issues/7) tracks the remaining kernel-only proofs at 17, 19 and 23. The 11-module report below describes the original component files. This addendum has its own replay. The fixed-length asymptotic in Erdős problem 142 remains open.


**Alexander Stephen Donahue** · Independent Researcher, Spokane, Washington · [ORCID 0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648)

Research package 1.0.0 · 12 December 2026 · Unrefereed

For a prime $p>3$, the [main paper](Grid.pdf) gives a computer-assisted proof of
$$w_2(p;p+2)=p(p-1)+3.$$
This is [Maran, Reddy, Sharma and Tripathi, Conjecture 4.2, page 900](https://web.iitd.ac.in/~atripath/publications/mixed_van_der_Waerden.pdf). Equivalently, the two intervals of lengths $p(p-1)+2$ and $p(p-1)+3$ have the same largest progression-free size, $(p-1)^2$. The result concerns a growing progression length. **The fixed-length asymptotic question in [Erdős #142](https://www.erdosproblems.com/142) remains open.** Priority and peer review are unconfirmed.

> **External Prior Finite-DRAT Credit (Updated 2026-12-15):** On the finite-prime SAT front, `Deldor14/open-math-agents` PR #1 (28 November 2026) independently predates and leads finite replayable DRAT certification for $p \in \{11, 13, 17, 19, 23, 29, 31\}$ (including $r_{29}(815) = 784$ and $r_{31}(933) = 900$). The present package's distinct contribution is the all-prime analytic rigidity proof for every prime $p \ge 29$ paired with the eleven Lean 4.35.0 component modules below.

## Where the evidence lies

| Result | Evidence | Scope |
|---|---|---|
| Prime threshold | [Paper](Grid.pdf) · [LaTeX](Grid.tex) · [exact search](SmallPrime.py) · [output](SmallPrime.txt) | Computer-assisted. A written rigidity proof from 29 upward, exhaustive search from 5 through 23 and an overlap check at 29 |
| Counts near $p(p-1)$ | [Enumeration](Census.py) · [output](Census.txt) | Computer-assisted. All exceptions for the three counts occur at $(5,1),(5,2),(7,2)$ |
| Independent cross-checks | [Threshold SAT](SecondCheck.py) · [output](SecondCheck.txt) · [class SAT](ClassCheck.py) · [output](ClassCheck.txt) · [Rust DRAT verifier](drat_check.rs) · [DRAT certifier](drat_certify.py) · [DRAT receipts](DRAT_CERTIFICATES.txt) · [C++20 LRAT verifier](lrat_check.cpp) · [LRAT certifier](lrat_certify.py) · [LRAT receipts](LRAT_CERTIFICATES.txt) | Independent zero-dependency Rust DRAT (`p = 5..23`, `369,709` RUP steps) and C++20 LRAT verification of CaDiCaL UNSAT proofs for all nine primes $p \in \{5, 7, 11, 13, 17, 19, 23, 29, 31\}$ (`1,408,029` LRAT lines, `1,095,555` pure-RUP steps, `0` RAT steps, `4/4` negative/positive controls PASS) |
| Local gap bounds | [Companion paper](Thresholds.pdf) · [LaTeX](Thresholds.tex) · [tests](tests.py) · [output](tests.txt) | Written proof, with proof-checked components. Includes the exact range through $n=p^2+5$ for length $p+3$ when $p\ge19$ is prime and $p\equiv1\pmod3$ |
| Lean dependencies | [Verification report](verification.json) · [runner](verify.py) | Eleven modules, 49 declaration reports. Every reported theorem is checked individually or through its dependencies. Neither paper has a single end-to-end formalization |

### Mathematical interface

A transversal is a set meeting every positive-step progression of the specified length in the interval. At most $p+1$ transversal points leave just two extra points after reserving one per complete block of length $p$. A long sequence of blocks with a single point is forced to have a common offset. The first missing point of that residue would require at most three short distances whose divisors cover a long initial interval. The decisive obstruction includes a separate check at $p=29$ for jumps 4 and 6.

* [GridLower.lean](GridLower.lean) proves the lower examples and their exact sizes for genuine finite transversals.
* [Window.lean](Window.lean) and [RunCost.lean](RunCost.lean) prove constant offsets for a supplied long singleton run. The result uses the actual hitting property, alignment, block lengths and cardinality.
* [LowerLCM.lean](LowerLCM.lean), [Propagation.lean](Propagation.lean) and [NoCover.lean](NoCover.lean) prove the divisor obstruction. The reduction from a missing point to the distances and the assembly of the upper bound are written proofs.
* [GridMain.lean](GridMain.lean), [GridForced.lean](GridForced.lean) and [GridStep.lean](GridStep.lean) formalize extremal size with both existence and a universal upper bound in the initial range. They also give the endpoint equivalence and uniqueness.
* [Lattice.lean](Lattice.lean) verifies a family of constructions. [GapBudget.lean](GapBudget.lean) proves the required total deficit bound given local gap hypotheses. The local obstruction and the general saturation classification are proved in the companion paper.

### Reproduce

Use Python 3.10 or later and Lean 4.35.0. Place a compiled Mathlib checkout at revision `56a005855ea17e0b0958f73ec801ae140b0a1679` outside this directory with the package dependencies built. From this directory, run the following commands in a clean environment.

```sh
python -B verify.py --mathlib /path/to/mathlib4 --lean-only
python -B verify.py --mathlib /path/to/mathlib4
python -m pip install python-sat==1.9.dev25
python -B verify.py --mathlib /path/to/mathlib4 --sat --output replay.json
```

The standard run builds the listed modules from source in a temporary directory, invokes `leanchecker`, checks the printed dependencies against the standard Lean foundational principles and replays the three standard-library computations. The last command also checks both SAT transcripts. Python, the SAT solver and the LaTeX engine are external to the Lean kernel. The report records the exact verified source hashes. A different operating system can change the reported toolchain string.

For a quick falsification attempt run `python -B SmallPrime.py 23`. An uncovered search leaf at 509 sites with 24 hits would contradict the threshold. Change the argument to 29 for an overlap with the general proof. To reproduce the counts run `python -B Census.py`. The two searches share the singleton-word method. The independently encoded SAT checks test feasibility and the existence of exceptions, without counting their multiplicities.

Build the manuscripts with `tectonic Grid.tex` and `tectonic Thresholds.tex`. Each has an inline bibliography. PDF bytes may depend on the TeX distribution.

### Provenance and license

[Findings and failure conditions](FINDINGS.tsv) · [SHA-256 digests](SHA256SUMS) · [content SWHIDs](SWHIDS.txt) · [citation](CITATION.cff) · [license](LICENSE)

Verify bytes with `sha256sum -c SHA256SUMS`. Content SWHIDs are computed locally from the exact bytes. They make no assertion of archival ingestion or a timestamp. Code is offered under MIT or Apache-2.0, at the recipient's choice. Original text and papers are CC BY 4.0.
