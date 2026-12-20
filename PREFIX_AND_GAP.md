# Two questions about progression-free sets

**SP-35 verification update.** The [two analytic inputs and final Lean wrappers](https://github.com/0thernes/erdos-142-frontier-dossier/tree/504dcf7f0df5c6e609ac7f5967dabc8bf0b00153/lab/persistent_gap_km) are now checked. The [prefix alternative and sharp buffer](lab/persistent_gap/README.md) give a conditional half bound for SP-46. The original five-module study below retains its explicit hypotheses.

[Atlas](https://github.com/0thernes/erdos-142-atlas) · [Frontier Dossier](https://github.com/0thernes/erdos-142-frontier-dossier) · [Roadmap audit, topics 8–28](lab/prefix_profiles/campaign.md) · [Source history](CHANGELOG.md)

Write $r_k(N)$ for the largest size of a subset of $\{0,\ldots,N-1\}$ containing no nonconstant arithmetic progression of length $k$. [Erdős #142](https://www.erdosproblems.com/142) asks for an asymptotic formula. **That problem remains open.** These two studies address different choices of what to hold fixed.

| Question | Read | Inspect the proof | Check the evidence |
| --- | --- | --- | --- |
| Can one infinite set track the finite optimum? | [Prefix profiles, 5 pages](lab/prefix_profiles/Prefixes.pdf) | [Cluster values](lab/prefix_profiles/Cluster.lean) · [All lengths](lab/prefix_profiles/Uniform.lean) · [Sharpness](lab/prefix_profiles/Sharp.lean) | [47 declarations](lab/prefix_profiles/replay.txt) · [Enumeration](lab/prefix_profiles/finite.txt) |
| Can one fixed adjacent pair have a growing gap? | [Persistent gaps, 4 pages](lab/adjacent_persistence/Gaps.pdf) | [Transfer](lab/adjacent_persistence/Gap.lean) · [Selection](lab/adjacent_persistence/Selection.lean) · [Explicit inputs](lab/adjacent_persistence/Consequence.lean) | [24 declarations](lab/adjacent_persistence/replay.txt) · [Finite controls](lab/adjacent_persistence/finite.txt) |

## Verify the three studies

**SP-46 and SP-35 · issue · verified.** These are the current study packages. The table above describes the earlier proofs.

| Study | What to inspect | Evidence boundary |
| --- | --- | --- |
| [Strict quarter](lab/strict_quarter/StrictQuarter.pdf) · [TeX](lab/strict_quarter/StrictQuarter.tex) | [Every finite competitor](lab/strict_quarter/Audit.lean) · [24 reports](lab/strict_quarter/replay.txt) | **proof-checked** for every length. The witness is existential in the final statement. |
| [Paired prefixes](lab/paired_prefix/Prefix.pdf) · [TeX](lab/paired_prefix/Prefix.tex) | [Final estimates](lab/paired_prefix/Limits.lean) · [14 reports](lab/paired_prefix/replay.txt) | **proof-checked** with a growth hypothesis for $203/800$. The logarithmic-density statement is **derived** using Behrend. |
| [Translated gaps](lab/translated_gaps/Adjacent.pdf) · [TeX](lab/translated_gaps/Adjacent.tex) | [Uniform window bound](lab/translated_gaps/Window.lean) · [9 reports](lab/translated_gaps/replay.txt) | **proof-checked** finite inequality. The density-zero conclusion is **derived** using Szemerédi. Sparse exceptions remain possible. |

From an LF checkout with Python 3.9 or later run the first command for a static check. The second also recompiles the three studies with Lean 4.35.0 on PATH and checks the exact dependency lists. Shared modules occur in more than one study.

```sh
python -B scripts/check_prefix_releases.py
python -B scripts/check_prefix_releases.py --lean
```

For an independent comparison, download the ZIP assets from the [strict quarter release](https://github.com/0thernes/erdos-142-atlas/releases/tag/strict-quarter-v1.0.0) and [paired and translated release](https://github.com/0thernes/erdos-142-atlas/releases/tag/paired-prefixes-translated-gaps-v1.0.0) into the same directory. Use the named study ZIPs, since GitHub's automatic source archives contain the entire Atlas.

```sh
python -B scripts/check_prefix_releases.py --archives path/to/downloads
```

The [recorded revisions and SHA-256 values](scripts/prefix_releases.json) identify the release bytes. The checker reads each archive in memory, verifies its internal inventory and compares Lean, replay, TeX and PDF files with this checkout. Current README files can carry later corrections. These comparisons establish consistency with the recorded artifacts. They do not authenticate authorship, establish priority or replace review of the formal statement. To rebuild a paper, copy its linked TeX file to a clean directory and run `tectonic` with that filename. PDF metadata can vary between builds.

## SP-46 · Fix the set

**Affirmative · proof-checked.** The [strict quarter proof](lab/strict_quarter/README.md) gives a single infinite set and a fixed integer $q>0$ such that $(q+1)r_3(N)\le 4q A(N)$ for every $N$. [Strict.strict_quarter](lab/strict_quarter/StrictQuarter.lean) and [the direct comparison with every finite competitor](lab/strict_quarter/Audit.lean) use the Lean standard library. The proof uses a shifted optimizer, seventeen windows and a growth contradiction. The optimal constant remains open. The results below describe the earlier constructions.

**Proof-checked.** For an infinite 3-AP-free set $A$, put $A(N)=|A\cap[0,N)|$. Specify any admissible initial segment, including its absent sites. Specify countably many unbounded sets of lengths. There is a **single continuation** for which $A(N)/r_3(N)$ has every subsequential limit in $[0,1]$ along each of the specified sets. The continuation can depend on that family. In particular, the best attainable limsup is one.

For example, fixing the first three membership bits to `101` prevents taking site 4. A length-five extension has at most three points, while $r_3(5)=4$. The theorem concerns arbitrarily late lengths. It permits this early loss.

A **different construction** gives $4A(N)\ge r_3(N)$ for all $N$. Its liminf equals $1/4$. This gives a lower bound on the best possible liminf. [Atlas issue 8](https://github.com/0thernes/erdos-142-atlas/issues/8) asked whether one can improve it. The strict quarter theorem above does so.

[Proof map and reproduction](lab/prefix_profiles/README.md) · [TeX source](lab/prefix_profiles/Prefixes.tex)

### Two schedules and the quarter question

**SP46F4 · gap · proof-checked.** Even two independently timed [pure-gap schedules](lab/uniform_prefix_k3_wall/README.md) have a low point. In every integer window $[N,4374N]$ with $N>0$, some $x$ has combined available length at most $41x/60$. Placing the schedules on two residue classes modulo three gives at most $41/180$ of the sites below $3x$ at that cut. This restriction covers the pure-gap schedules. The shifted construction uses two parts of a common optimizer. The [one-third guarantee for longer progressions](lab/uniform_prefix_k4/README.md) assumes $k\ge4$.

[Paper](lab/two_schedules/TwoSchedules.pdf) · [Lean theorem](lab/two_schedules/TwoSchedules.lean) · [Reproduction](lab/two_schedules/README.md)

## SP-35 · Fix the progression length

**Derived from published bounds.** Some fixed $k$ between 3 and 4096 has $r_{k+1}(N)-r_k(N)\to\infty$ through **all** sufficiently large lengths. The deduction leaves the index unidentified.

For $k\ge3$, $L\ge1$ and $N\ge 2L-1$, reserve the last $2L-1$ sites. Keep an optimal $k$-free initial block, leave $L-1$ empty sites and append a length-$L$ optimum for $k+1$. The empty sites rule out a crossing progression. Subtracting the cost of the reserved sites gives

$$
r_{k+1}(N)-r_k(N)\ \ge\ r_{k+1}(L)-r_k(2L-1)\ \ge\ r_{k+1}(L)-2r_k(L).
$$

One large surplus at $L$ therefore persists at all later lengths starting at $2L-1$. Selection over a finite chain of indices supplies a recurring index.

Lean verifies the transfer and selection and takes the [Kelley–Meka bound as presented by Bloom and Sisask](https://msp.org/ent/2023/2-1/ent-v2-n1-p02-p.pdf#page=4) and [O'Bryant's Corollary 1](https://arxiv.org/pdf/0811.3057#page=2) as hypotheses. [Dossier issue 1](https://github.com/0thernes/erdos-142-frontier-dossier/issues/1) is closed. The [final Lean proof](https://github.com/0thernes/erdos-142-frontier-dossier/blob/504dcf7f0df5c6e609ac7f5967dabc8bf0b00153/lab/persistent_gap_km/Complete.lean) discharges both analytic inputs. The [combined proof](https://github.com/0thernes/erdos-142-frontier-dossier/tree/ef1c29d3021623e460018b6bc2edd91089fd79a6/lab/adjacent_agreement) now supplies the lower estimate in Lean from the parallel Rankin construction. The additive conclusion alone does not give a diverging ratio.

[Proof map and reproduction](lab/adjacent_persistence/README.md) · [TeX source](lab/adjacent_persistence/Gaps.tex) · [Later supplement on the least future gap](https://github.com/0thernes/erdos-142-frontier-dossier/tree/4f970d437f958778b02d3eefa665bd441f723370/lab/profile_supplement)

## Reproduce both studies

From the repository root, use Python 3.12 and Git. The first command reruns the finite examples, checks the recorded Lean source hashes and compares the results with the checked-in transcripts. The second also compiles all 15 modules and audits the 71 public declarations using Lean 4.35.0. Supply a clean, built [Mathlib checkout](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679) at the linked revision and the actual Lean executable.

```sh
python -B scripts/check_prefix_and_gap.py
python -B scripts/check_prefix_and_gap.py --mathlib /path/to/mathlib4 --lean /path/to/lean
```

The finite tests exercise 262,143 binary strings and 2,097,152 progression tests. The small genuine gap instances never meet the positive selector threshold. Synthetic vectors exercise that branch separately. Only the second command checks the Lean deductions. Both research packages are separate from the Dossier's historical 132-theorem core.

## Immutable sources

These Software Heritage directory identifiers cover identical proof packages in both repositories. The revision links locate their introduction in each history.

| Study | Archived files | Atlas revision | Dossier revision |
| --- | --- | --- | --- |
| SP-46 | [19 files](https://archive.softwareheritage.org/swh:1:dir:bd0e0556220c56c647faa37785de3efa3489fbe0/) | [8498bff](https://github.com/0thernes/erdos-142-atlas/commit/8498bff6216052112e8fa0d1671a5a2851ab3dda) | [c3a1a45](https://github.com/0thernes/erdos-142-frontier-dossier/commit/c3a1a45fd8b6b11477750c395a158c69c521c575) |
| SP-35 | [13 files](https://archive.softwareheritage.org/swh:1:dir:841e45a5ea727164cc1e025e9861754d6b533c4f/) | [0193512](https://github.com/0thernes/erdos-142-atlas/commit/0193512c37fcec488dbc039f4a2a2f20c35797b9) | [603acbf](https://github.com/0thernes/erdos-142-frontier-dossier/commit/603acbf1dab2ce51d70fb4808ca4731c76f4a136) |

The [21-topic audit](lab/prefix_profiles/campaign.md) records the evidence available at its two dated revisions. Later progress appears in the [changelog](CHANGELOG.md). The papers are AI-assisted research manuscripts. The checks establish the stated proof scope and file identity. Priority and peer review remain unconfirmed.
