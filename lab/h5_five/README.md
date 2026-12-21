# Five-term right progressions in H₅

**Angle 21 · computer-assisted · 11 December 2026.** The largest line-free subset of AG(3,5) has **70 points**. Equivalently, every line blocker has at least 55 points, with equality attained. The same 70 is the maximum in the order-125 Heisenberg group for distinct five-term right progressions. This finite result leaves the asymptotic question in Erdős #142 open.

[Paper](paper.pdf) · [LaTeX](paper.tex) · [Execution record](results.txt) · [SHA-256](SHA256SUMS)

## What the input audit establishes

**17 December 2026 · proof-checked** — [Five section profiles and the Boolean encoding](Encoding.pdf) · [TeX](Encoding.tex) · [replay](replay_encoding.py) · [results](encoding-checks.json).

The sorted profile (9, 9, 10, 10, 16) has two different affine placements. The 16-point section can lie at the midpoint of the two nine-point sections or off that midpoint. The other three sorted profiles each have one placement. [Placement.lean](Placement.lean) proves coverage, bijectivity and inequivalence without assuming that arbitrary permutations preserve lines.

[Counter.lean](Counter.lean) proves the sequential counter equivalence for every input length at least two and every positive limit. [Sections.lean](Sections.lean) handles complemented inputs, repeated line hits and equality under the 36-point residual total. [Residual.lean](Residual.lean) proves that eliminating auxiliary bits gives precisely the geometric conditions for the supplied lines and transversals, assuming the two fixed masks meet each planar line. These theorems apply to abstract clauses.

**Verified input reconstruction.** Run `python -B replay_encoding.py` here with Lean 4.35.0 and Python 3.10 or later. The script builds the Lean modules in a temporary directory, replays the four proof modules with leanchecker, exports every ordered pair through the Lean lookup function and runs seven negative controls. [The independent reconstruction](audit_h5.py) enumerates 28,375 planar nine-point blockers and 1,135 translation classes, then checks all 2,759 ordered pair representatives. Every one of the 13,795 inputs has 1,200 allocated variables and 2,707 clauses. All recorded 64-bit input hash prefixes match. A SHA-256 digest of the ordered index of full reconstructed hashes pins this rerun.

**Gap in independent replay.** The [December 15 summary](LRAT_CERTIFICATES_70.txt) reports a completed C++ check of 288,633,035,451 bytes of LRAT. The compressed table retains counters and 16 hexadecimal digits of each input and proof digest. It omits the proof streams. The reconstruction checks inputs only. The code generating DIMACS bytes, the C++ checker and the exhaustive searches remain outside the Lean theorems. Rechecking UNSAT requires proof streams or regeneration. The upper bound retains its computer-assisted classification.

## Where the bound comes from

The lower bound is the example in [Elsholtz et al., Figure 4](https://arxiv.org/pdf/2310.03382v2#page=15). Their Theorem 1.5 gives the upper bound 73. A [December 7 preprint by Gemini Carbon directed by Justin Bronder](https://proofxiv.org/papers/b4736eac-1de6-4c3c-b3b6-1dc089ad0edd) reports 72 via line-plane flags. We use that idea, with different weights and a completion search. The earlier [Atlas four-term calculation](https://github.com/0thernes/erdos-142-atlas/tree/main/lab/heisenberg_h5) gives 42 for a different configuration and supplies the coordinate change. The bijection preserves progression supports. The Heisenberg group itself is nonabelian.

The new calculation excludes a **54-point blocker**. Enlarging any smaller blocker to 54 preserves blocking. With plane size s and hᵢ lines of occupancy i, sum kᵢ hᵢ(6s − 54 − 5i) for k = (6, 9, 7, 0, −7). Each line contributes zero across its six planes. Yet the planar incidence and parity inequalities force each parallel class to contribute at least five if its largest plane has size at most 15. So some plane contains at least 16 points. Each of its parallels contains at least nine.

| Sorted blocker sizes | Placements in search.cpp | Triples per placement | Surviving leaves |
|---|---:|---:|---:|
| 9, 9, 9, 9, 18 | 1 | 78,286,625 | 0 |
| 9, 9, 9, 10, 17 | 1 | 78,286,625 | 0 |
| 9, 9, 9, 11, 16 | 1 | 78,286,625 | 0 |
| 9, 9, 10, 10, 16 | 2 | 696,923,400 | 0 |

The two nine-point sections admit independent translations and a common linear change of coordinates. This leaves 2,759 ordered pairs. After fixing a third section, join two points in the remaining planes if the line through them misses all three fixed sections. All neighbours of the holes in the largest section must fit in the other section. See the paper for the symmetry, search coverage and pruning proofs.

The primary run checks 1,628,706,675 triples. The second implementation tests 1,291,738,275 triples with a different choice of representatives and a weaker feasibility test. It drops the internal constraints in both remaining planes. Both implementations share the mathematical reduction. They cover overlapping cases.

## Verification scope

* `Witness70.lean` proves existence of a 70-point line-free subset of the 125 residue triples (refactored 2026-12-15 to a reflected `Bool` checker compiling in ~5s under low RAM with strictly `[propext, Quot.sound]`).
* `Chart5.lean` proves the right-progression equivalence under the bijection.
* `Pencil54.lean` proves the arithmetic reduction assuming the incidence and parity data.
* `AffineRealization.lean` (added 2026-12-15, zero-Mathlib Lean 4.35.0, zero `sorry`, `[propext, Classical.choice, Quot.sound]`) closes the geometric realization bridge on `AG(3,5)` from first principles: proves planar blocker lower bound `9 ≤ size`, 3D plane-chart bijection, line-pencil sum, flag double-count (`total_planeW_eq_zero`), existence of a parallel class with a plane of size `≥ 16` (`blocker54_exists_large_plane`), `≤ 3` holes per line in every large plane (`large_plane_holes_le_three`), transversal pruning soundness (`transversal_pruning_sound`), and horizontal `AGL(2,5)` symmetry injectivity (`horizSym_injective`, strictly `[propext, Quot.sound]`).
* `OrbitCover5Data.lean` + `OrbitCover5.lean` (added 2026-12-15, zero-Mathlib Lean 4.35.0 `-DwarningAsError=true`, zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`, audited in `orbit_cover_axioms.txt`, and independently re-verified by `leanchecker --fresh OrbitCover5` with exit code `0`) **proves the orbit coverage part of F-HOL-01**: proves `every_blocker9_in_6_orbits` (exact 6 `AGL(2,5)` orbits covering all 28,375 planar 9-blockers), `every_blocker9_translates_to_S1135` (complete cover by the exact 1,135 translation-canonical blockers), and `every_pair9_in_2759_orbits` (every ordered pair `(A, B)` of 9-blockers maps under `GL(2,5) × (F_5^2)^2` into the exact 2,759 canonical pairs checked by `search.cpp` / `rust_verify.rs`).
* `rust_verify.rs` + `rust_verify_log.txt` (added 2026-12-15): completely independent 3rd implementation in zero-dependency multi-threaded Rust (24 CPU threads) verifying all `5` placements (`1,628,706,675` triples, `hits = 0`, 33.15s) from scratch.
* The [solver driver](lrat_certify_70.py), [checker](lrat_check.cpp) and [receipt table](ag35_lrat_13795.tsv.gz) document the reported LRAT computation. See the input audit above for replay limits.
* `verify.py` checks all 15,500 ordered progressions, the 775 distinct supports, the published mask and the weight table.
* `positive.cpp` exercises the primary solver on the known 55-point complement.
* `cross_control.cpp` compares the second search routine to brute force on 128 planted and random graphs with 63 feasible and 65 infeasible instances.
* The [primary search](search.cpp), [second search](cross.cpp) and [Rust verifier](rust_verify.rs) provide three computational checks of the finite enumeration.

Independent review and priority assessment remain open. This contribution was prepared for Alexander Stephen Donahue's collective Erdős #142 project with OpenAI Codex agents working on the incidence argument, searches, formal checks and manuscript.

## Rechecking the proof verifier

The original checker accepted a wrong DIMACS clause count, a reused proof
identifier, a missing final zero and extra hints after a contradiction.
Version 1.1.0 rejected the four original fixtures. A separate RAT branch
still ignored trailing hints once a sub-hint produced a conflict.
Version 1.1.1 rejects extra hints for that candidate and accepts the next
candidate after a completed branch. The [regression tests](check_lrat_controls.py)
exercise the first and last candidates and a conflict before propagation.

The [historical table](ag35_lrat_13795.tsv.gz) records 1,767,981,030 RUP
steps and zero RAT steps across 13,795 rows. The parser defect alone gives
no evidence of an invalid historical refutation. The seven
input controls now check the reason for rejection. In particular, changing
one status or proof digest leaves the other 13,794 records intact.

Use Python 3.10 or later, a C++17 compiler and the ASCII LRAT output of
CaDiCaL 2.1.2. From this directory on Linux, place the solver bundled with
Lean 4.35.0 on PATH and run the five fresh cases below.

```sh
set -eu
work=$(mktemp -d)
export PATH="$(lean --print-prefix)/bin:$PATH"
cadical --version
g++ -std=c++17 -O2 -Wall -Wextra -Werror lrat_check.cpp -o "$work/check"
python3 -O -B check_lrat_controls.py "$work/check" -v
python3 -O -B lrat_certify_70.py "$work/check" "$work/sample.tsv" 1 --sample
```

The sample checks pair zero in all five placements. The full run below
uses a separate output table. It processes 13,795 proofs and can take
substantial CPU time. The last positional argument controls the number
of workers. Each worker keeps only its current temporary CNF and proof.

```sh
python3 -B lrat_certify_70.py "$work/check" "$work/full.tsv" 1
```

The new table records full SHA-256 digests of inputs and proofs. Its header
binds the pair order, input index, scope, driver, solver and checker.
Every new CNF must match the independent reconstruction before solving.
On resume, the driver validates the saved rows and reports them separately
from freshly checked proofs. Reusing a row cannot authenticate deleted
proof bytes. Use a new output path for a full replay. The historical
short-digest table remains an input to the audit only.

The [open formalization issue](https://github.com/0thernes/erdos-142-atlas/issues/15)
tracks the remaining connection from the geometry to the numbered clauses
and the checked refutations. For the geometric specialization, the incidences
must use indices 0 through 24 in each plane, the same range the counters read.

## Replay

Use a current GCC or Clang with C++17, Python 3.10+ and Lean 4.35.0 with the standard library. From this directory on a POSIX shell run

```sh
sha256sum -c SHA256SUMS
python3 -B verify.py
lean -j1 Witness70.lean
lean -j1 Chart5.lean
lean -j1 -M1250 Pencil54.lean
lean -j1 -DwarningAsError=true AffineRealization.lean
lean -o OrbitCover5Data.olean OrbitCover5Data.lean
LEAN_PATH=. lean -DwarningAsError=true OrbitCover5.lean
rustc -O rust_verify.rs -o rust_verify && ./rust_verify
g++ -O3 -std=c++17 -march=native positive.cpp -o positive
g++ -O3 -std=c++17 -march=native search.cpp -o search
g++ -O3 -std=c++17 -march=native cross.cpp -o cross
g++ -O3 -std=c++17 -march=native cross_control.cpp -o cross_control
./positive
./cross_control
./search
./cross 0
./cross 1
```

On Windows use the corresponding .exe names. The primary run prints cumulative counts. Check the final total and zero candidates. Each full cross-check must finish with zero relaxed hits. A nonzero exit or partial run cannot certify the bound.
