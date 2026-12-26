# Local line counts at blocker size 734

**The stronger conditions eliminate one fractional solution and still admit another.** The first witness has 63 patterns. Its replacement has 61 upper patterns and 194 local rows. Neither describes a set of points.

[Paper with all 255 rows](PlaneProfiles734.pdf) · [LaTeX](PlaneProfiles734.tex) · [Lean definitions](PlaneProfiles.lean) · [Witness and theorems](ProfileWitness.lean) · [Earlier 63-pattern obstruction](../ag3q_barrier/README.md) · [Open geometric question](https://github.com/0thernes/erdos-142-atlas/issues/29)

## The obstruction in one plane

The earlier witness assigns positive mass to planes with 66 blocker points. Its only line occupancies at that size are 2, 5 and 11. All are congruent to 2 modulo 3. The 20 lines through any exterior point would have to account for all 66 blocker points exactly once. Their total would be congruent to 40 modulo 3, which is impossible. Multiplying all the weights by a common positive integer preserves the contradiction.

The new witness permits 2, 4, 5, 6 and 8 at the same size. One permitted row has eleven 2s, one 4 and eight 5s, with sum 66.

## What the new system retains

For each plane size from 37 to 68, keep the full lists of line occupancies in the following three families. Here $s$ counts blocker points in the plane and $i$ counts blocker points on a line.

| Family | Number of lines per row | Sum | Rows per plane | Appearances of a given line |
| --- | ---: | ---: | ---: | ---: |
| Parallel class | 19 | $s$ | 20 | 1 |
| Lines through an exterior point | 20 | $s$ | $361-s$ | $19-i$ |
| Lines through an interior point | 20 | $s+19$ | $s$ | $i$ |

The 96 family totals and 1,824 line counts must agree with the upper-level data. Each count is aggregated across all planes of a given size. We have yet to require that individual rows fit together inside one plane or that planes sharing a line induce the same configuration there.

## What was proved

| Result | Evidence | Boundary |
| --- | --- | --- |
| The original solution has no extension after any positive integer rescaling. | [scaled_not_extendible](PlaneProfiles.lean) | Clearing denominators excludes a rational extension. |
| The projection is strictly smaller and the enlarged system remains feasible. | [strict_and_feasible](ProfileWitness.lean) | The new solution is fractional. It uses 14 parallel-class and 47 pencil patterns, with local support sizes 62, 66 and 66. |
| The new witness cannot give an integral number of 37-point planes. | [no_plane_count](ProfileWitness.lean) | After normalization the count lies strictly between 6,272 and 6,273. Other solutions could have different counts. |
| Every geometric blocker gives the required row sums and counts. | [Written counting argument, Lemma 2](PlaneProfiles734.pdf) | Lean verifies the statements about the specified systems. |

The [line-free upper bound of 6,125](../ag3q_farkas_records/README.md) is unchanged. A proposed 734-point blocker can be checked using the [two Dossier traversals](https://github.com/0thernes/erdos-142-frontier-dossier/blob/c52cf86d0a4111ec85ed9ca5b0c5f715d764563e/docs/AFFINE_734.md). The interval asymptotic in Erdős #142 remains open. This AI-assisted study is unrefereed and makes no claim of priority.

## Replay

Use Python 3.10 or later from this directory. Keep the sibling directories [ag3q_farkas_records](../ag3q_farkas_records/) and [ag3q_barrier](../ag3q_barrier/) in place. The second command requires the pinned Lean 4.35.0 toolchain and `leanchecker`.

```sh
python3 -I -B -X utf8 replay.py --arithmetic-only
python3 -I -B -X utf8 replay.py
```

Both commands verify the [file inventory](SHA256SUMS), read the two literal witness lists, recompute weighted counts using Python integers and reject eleven damaged inputs. One test moves a unit of mass between two patterns in the same family. This preserves its total mass while breaking line counts. A doubled and reversed witness must pass.

The full command builds six dependencies and two new modules in an empty directory. It checks [eleven declarations](VerifyProfiles.lean) against their [axiom reports](AXIOMS.txt), then runs `leanchecker --fresh` on every module. The two finite balance evaluations use `decide +kernel` with no axiom dependencies. No numerical optimizer participates in either replay.

To rebuild the paper, copy the LaTeX source to a separate directory and run `tectonic --untrusted PlaneProfiles734.tex`. The PDF digest identifies the distributed copy.
