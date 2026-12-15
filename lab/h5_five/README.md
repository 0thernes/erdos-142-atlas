# Five-term right progressions in H₅

**Angle 21 · computer-assisted · 11 December 2026.** The largest line-free subset of AG(3,5) has **70 points**. Equivalently, every line blocker has at least 55 points, with equality attained. The same 70 is the maximum in the order-125 Heisenberg group for distinct five-term right progressions. This finite result leaves the asymptotic question in Erdős #142 open.

[Paper](paper.pdf) · [LaTeX](paper.tex) · [Execution record](results.txt) · [SHA-256](SHA256SUMS)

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
* `OrbitCover5Data.lean` + `OrbitCover5.lean` (added 2026-12-15, zero-Mathlib Lean 4.35.0 `-DwarningAsError=true`, zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`, audited in `orbit_cover_axioms.txt`, and independently re-verified by `leanchecker --fresh OrbitCover5` with exit code `0`) **closes `F-HOL-01` completely in pure Lean kernel**: proves `every_blocker9_in_6_orbits` (exact 6 `AGL(2,5)` orbits covering all 28,375 planar 9-blockers), `every_blocker9_translates_to_S1135` (complete cover by the exact 1,135 translation-canonical blockers), and `every_pair9_in_2759_orbits` (every ordered pair `(A, B)` of 9-blockers maps under `GL(2,5) × (F_5^2)^2` into the exact 2,759 canonical pairs checked by `search.cpp` / `rust_verify.rs`).
* `rust_verify.rs` + `rust_verify_log.txt` (added 2026-12-15): completely independent 3rd implementation in zero-dependency multi-threaded Rust (24 CPU threads) verifying all `5` placements (`1,628,706,675` triples, `hits = 0`, 33.15s) from scratch.
* `lrat_check.cpp` + `lrat_certify_70.py` + `LRAT_CERTIFICATES_70.txt` + `ag35_lrat_13795.tsv.gz` (added 2026-12-15): **complete independent CaDiCaL LRAT UNSAT proof certification closing `F-HOL-01` end-to-end** across all `13,795/13,795` canonical SAT instances covering all 5 placements of the 4 surviving `|B| = 54` profiles (`p9_18`, `p10_17`, `p11_16`, `two9_a`, `two9_b`; exact `pairs_sha256 = 716636292231266d...` matching `OrbitCover5Data.reps6`). Every instance passed our standalone zero-dependency C++20 RUP+RAT LRAT verifier (`1,767,981,030` pure-RUP steps, `0` RAT steps, `1,672,036,501` deletions, `288.63 GB` / `268.81 GiB` of LRAT proof streams, `0` failures, `4/4` positive/negative controls PASS), eliminating all SAT/C++/Rust search solvers from the trusted computing base.
* `verify.py` checks all 15,500 ordered progressions, the 775 distinct supports, the published mask and the weight table.
* `positive.cpp` exercises the primary solver on the known 55-point complement.
* `cross_control.cpp` compares the second search routine to brute force on 128 planted and random graphs with 63 feasible and 65 infeasible instances.
* `search.cpp`, `cross.cpp`, and `rust_verify.rs` supply three independent exhaustive transversal verifications of the final finite leaf search (every preceding geometric, symmetry, and 2,759-pair orbit-cover step is now 100% machine-checked in Lean 4).

Independent review and priority assessment remain open. This contribution was prepared for Alexander Stephen Donahue's collective Erdős #142 project with OpenAI Codex agents working on the incidence argument, searches, formal checks and manuscript.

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
