# Mixed van der Waerden thresholds for prime lengths

**Scope of this edition.** Sources in this directory use LF endings with one terminal newline. The archived axiom report preceded that whitespace normalization. The [separate proof for 13](https://github.com/0thernes/erdos-142-frontier-dossier/tree/82b67606efc5227a2dd0c9c1ce645b47776ecdba/lab/prime_thresholds/kernel13) uses only standard axioms. This combined proof retains its four native tests. The [remaining kernel work](https://github.com/0thernes/erdos-142-frontier-dossier/issues/7) concerns 17, 19 and 23.

[Paper](AllPrime.pdf) · [LaTeX](AllPrime.tex) · [Lean statements](AllPrime.lean) · [Original axiom report](axioms.txt) · [Replay](replay.py)

For every prime $p\ge 5$, put $m=p(p-1)$. Color zero must avoid nonconstant
$p$-term arithmetic progressions and each of the other $p+1$ colors may
occur at most once. The first impossible interval length is **$m+3$**.
For $s\in\{0,1,2,3\}$ the minimum number of sites hitting all such progressions
in $[1,m+s]$ is $p-1+s$. The maximum progression-free size is $(p-1)^2$.

| Prime | First impossible length | Minimum hits there | Progressions there | Occupancy patterns | Verification |
|---:|---:|---:|---:|---:|---|
| 11 | 113 | 13 | 583 | 66 | [Atlas kernel proof](../kernel11/Final11.lean) |
| 13 | 159 | 15 | 975 | 91 | [Native evaluation](Check13.lean) |
| 17 | 275 | 19 | 2,227 | 153 | [Native evaluation](Check17.lean) |
| 19 | 345 | 21 | 3,135 | 190 | [Native evaluation](Check19.lean) |
| 23 | 509 | 25 | 5,635 | 276 | [Native evaluation](Check23.lean) |

**Computer-assisted Lean proof, 17 December 2026.** Each pattern distributes
two excess hits among the full blocks and the three-site tail. The four
native evaluations cover 710 patterns. The pinned MRST library supplies
the cases 5, 7 and all primes at least 29. The manuscript is unrefereed
and makes no priority claim. The fixed-length asymptotic in Erdős #142
remains open.

## Replay from source

The first hosted run [reached MaskRow2](https://github.com/0thernes/erdos-142-atlas/actions/runs/50671980969/job/156357869584) and exhausted the per-process Lean memory allowance. The serial replay now permits 8,192 MB per Lean process. The source pins, kernel decision procedures, warnings-as-errors setting and exact axiom comparisons are unchanged. Only a run that writes `verified.json` establishes a completed replay.

Use Git, Python 3.10+ and Lean 4.35.0 via elan. Use complete clones with
the two revisions below. From this directory run

~~~sh
git clone https://github.com/0thernes/erdos142-mrst-all-prime.git build/mrst
python replay.py --mrst build/mrst --inputs-only
python replay.py --mrst build/mrst
~~~

The first Python command checks the [34 source hashes](sources.json) and the
[archived combined axiom report](axioms.txt). It does no compilation. The
second command does a source rebuild. Dependencies are read directly from
Git objects in the two repositories. The Atlas defaults to this checkout.
For other locations use the --atlas, --mrst and --out options.

- [MRST](https://github.com/0thernes/erdos142-mrst-all-prime/tree/bc1decf57c303804575d6f3299f13d32f3135555) at `bc1decf57c303804575d6f3299f13d32f3135555`.
- [Atlas kernel11](https://github.com/0thernes/erdos-142-atlas/tree/ffd3fb677f8b5767dbc4d68e6c9b45543b4ea30b/lab/prime_thresholds/kernel11) at ffd3fb677f8b5767dbc4d68e6c9b45543b4ea30b.

A fresh run creates a new replay subdirectory under build.
It copies the pinned dependency sources and this folder's eleven proof modules,
restricts `LEAN_PATH` to that directory, then runs Lean serially with `-j1 -M8192`
and warnings treated as errors. It compiles eight MRST modules, fifteen Atlas
modules including `Exact11`, and eleven campaign modules. Long finite checks
can take several minutes each.

Read `inputs.json` for the toolchain and source hashes, `progress.json` for
each successful module and `AllPrime.log` for the final eight reports.
Only a complete run writes `verified.json`, including commands, timings,
SHA-256 digests and parsed axiom lists. After interruption use
`python replay.py --mrst build/mrst --resume DIRECTORY_NAME` with the printed directory's
basename. Only use this for your own interrupted run. It checks the input
manifest, completed outputs and logs before reusing them. For an independent
verification run the default command in a fresh directory.

## Hosted evidence

The [clean 34-module build](https://github.com/0thernes/erdos-142-atlas/actions/runs/50676006102/job/156370606588) passed on commit `55655b6043c30f43c7b4a5a8e28aee6657dfcd1e`. The log names all four native dependencies in the final three results. This run predates downloadable receipts.

On subsequent successful runs of the [three-study workflow](https://github.com/0thernes/erdos-142-atlas/actions/workflows/three-studies.yml), download the `primes` artifact for the desired revision and attempt. The workflow requests 30 days of retention. After extraction, run `sha256sum --strict --check SHA256SUMS` in that directory. Compare `revision.json` with the workflow run, `inputs.json` with the pinned source list, and `AllPrime.log` with the expected declarations below. The companion `packing` artifact describes a separate conditional theorem. Both are build records. To check the proofs independently, run the source commands above.

## Proof and trust boundary

[WordTrie](WordTrie.lean) proves coverage of admissible runs.
[Packed](Packed.lean) and [Bridge](Bridge.lean) convert rejection into
the MRST certificate argument. [Fast](Fast.lean) proves the optimized
test equivalent. [Universal](Universal.lean) assumes `remaining = true`.
[Coloring](Coloring.lean) connects transversals to colorings.
[AllPrime](AllPrime.lean) discharges the condition with `allFour` and proves
the three general statements in namespace `MRST.Middle`.

- `allPrimeUpper` gives the minimum-hit lower bound at $m+3$.
- `mixedThreshold` characterizes existence of a valid coloring for every natural interval length.
- `exactSizes` gives witnesses and matching bounds for both extremal quantities on the four intervals.

The replay requires exactly the following dependencies in the final reports.
The standard set is `propext`, `Classical.choice` and `Quot.sound`.

| Declaration | Required axioms |
|---|---|
| `MRST.Eleven.upper` | Standard set |
| `MRST.Middle.upper13`, `upper17`, `upper19`, `upper23` | Standard set plus the corresponding `testedP._native.native_decide.ax_1_1`, with P replaced by the prime |
| `MRST.Middle.allPrimeUpper`, `mixedThreshold`, `exactSizes` | Standard set plus all four native evaluation axioms |

Thus the combined result relies on Lean's native evaluation for four
finite tests. A kernel-only proof of these four tests remains outside
this replay. The archived result is the original combined proof output.
An additional interrupted clean build provides no independent success
receipt. Require verified.json from your own fresh build.

## Independent finite cross-check

With python-sat==1.9.dev25 installed, run

~~~sh
python -B independent.py > build/observed.jsonl
python -B compare_sat.py build/observed.jsonl
~~~

Create the build directory first if skipping the Lean commands.
The checker generates progression clauses independently of the Lean masks.
It requires unsatisfiability for each full interval and satisfiability
of the explicit witness on deleting the last endpoint. The [reference
results](sat.json) include clause hashes and variable counts. Timings
and internal solver statistics may vary. A matching computation is a
solver cross-check. It supplies neither an additional Lean axiom nor
a separately checked unsatisfiability trace.
