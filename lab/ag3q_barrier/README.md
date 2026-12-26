# What the order-19 certificates can prove

A 734-point blocking set in affine three-space over the field of order 19 would give a line-free complement of size 6,125. **The three tests below reject every certificate at size 734.** The geometric question remains open in this study.

[Six-page paper with all 63 rows](Barrier734.pdf) · [LaTeX](Barrier734.tex) · [Earlier proof of the upper bound 6,125](../ag3q_farkas_records/README.md) · [Axiom reports](AXIOMS.txt)

## What fails at the next size

The [earlier proof](../ag3q_farkas_records/Order19.lean) excludes a blocker of size 733. To lower the upper bound by one using the same reasoning, one would have to exclude size 734. Changing coefficients alone cannot do that in any of these three tests.

| Test in the earlier source | Theorem in `AG3Q.Barrier` | Reason |
| --- | --- | --- |
| `checkDPCert` | [no_dp_certificate_734](NoCertificate734.lean) | Every legal list reaches its designated dynamic programming cell. |
| `Residue.check` | [no_residue_certificate_734](NoCertificate734.lean) | Acceptance implies acceptance by the dynamic program. |
| `checkPACert` | [no_pa_certificate_734](NoParity734.lean) | A list of 20 sizes with odd sum has at most 19 odd entries. |

Each theorem quantifies over all inputs at the specified order and size. [Barrier.lean](Barrier.lean) derives a linear inequality for each pattern from the original Boolean checks. A common rational combination of those inequalities contradicts the strict sign required by all three formats.

## How to read the witness

[NoCertificate734.lean](NoCertificate734.lean) supplies a common denominator and 63 triples. Each triple gives a group, a positive integer weight and a list of plane sizes minus 37. For group zero the 19 excesses sum to 31. For a pencil around a line with `i` blocker points the 20 excesses sum to `19i − 6`. The first row therefore represents eight planes of size 37, one of size 38 and ten of size 40.

The 12 class patterns and 51 pencil patterns give five exact global moments. At the 32 possible plane sizes they satisfy 96 equalities and 64 parity inequalities, of which 27 are strict. The two rows for group 19 give a normalized mass strictly between 3 and 4. The theorem `no_integral_full_count` proves that this particular solution cannot count the fully occupied lines of any point set. Other feasible solutions could have different counts.

The support was found by numerical linear programming and its weights were recovered by solving the tight equations over the rationals. Only the displayed integers enter the proof. No optimizer status is assumed. The result leaves open stronger inequalities, integrality arguments and geometric constructions. It does not settle Erdős #142.

## Replay

Keep this directory next to [ag3q_farkas_records](../ag3q_farkas_records/). The four upstream Lean files and their toolchain are covered by [SHA256SUMS](SHA256SUMS). They match the [pinned source edition](https://github.com/0thernes/erdos-142-atlas/tree/21f22b1c764a89bd4ce1d6d0611f06d8a8612543/lab/ag3q_farkas_records).

Run these commands here with Python 3.10 or later. The first uses only the standard library. The second also requires Lean 4.35.0 and `leanchecker` on the search path. With elan, install the release specified in the sibling directory's `lean-toolchain`.

```sh
python3 -I -B -X utf8 replay.py --arithmetic-only
python3 -I -B -X utf8 replay.py
```

Both commands verify file digests and recompute the weighted incidence counts with integers. Nine damaged inputs must be rejected, including a legal change preserving the first pattern's length and total excess. A full replay compiles four dependencies and three proof modules in an empty temporary directory, checks [15 named declarations](VerifyBarrier.lean) and runs `leanchecker --fresh` on each compiled module. The finite identity `witness` uses `decide +kernel` and has no axiom dependencies. The other reports allow only `propext`, `Classical.choice` and `Quot.sound`.

To typeset a new copy, run `tectonic --untrusted Barrier734.tex` in a separate directory. The recorded PDF digest identifies the distributed copy. A local typesetting run may have different metadata.
