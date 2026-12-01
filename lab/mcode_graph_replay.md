# Replay of the MCode bounded-difference graph

The solver represents a binary word by its last $(k-1)D$ sites. An edge appends one bit while preserving avoidance of each prescribed progression. A cycle gives a periodic word. For a proposed maximum density $p/q$ with $q>0$, the program checks a potential $h$ on every edge $u\to v$ with appended bit $b$. The required inequality is

$$
h(v)\;\ge\;h(u)+qb-p.
$$

Summing around a cycle cancels the potential and bounds its density by $p/q$. A legal periodic word of that density supplies the matching lower bound. The density refers to infinitely growing intervals at a fixed cutoff. [Solver](../mcode-lab/probe/mcode_alpha.py) · [Raff and Zeilberger](https://arxiv.org/abs/0907.2831)

## Two verifier errors

| Class | Evidence | Failing case at revision `a43cfb2` | Repair |
|---|---|---|---|
| bug | verified | On the $k=3,D=1$ graph, the constant potential $h=2^{63}-1$ was accepted for the false upper bound zero. Adding one on an occupied edge overflowed the signed integer. | The fast verifier bounds the full arithmetic range before using NumPy. Other cases use scalar arithmetic with Python integers for integer inputs. |
| bug | verified | For periodic word `10`, three terms and step 10, the finite-segment verifier accepted the word. The occupied sites 0, 10 and 20 refute it. The separate modular verifier rejected it. | The finite-segment verifier checks every starting phase and includes the last term for every step. Reducing a step by whole periods preserves the sampled sites, so its working string also covers very large steps. |

The regression suite rebuilds small graphs independently from binary tuples and compares every state and predecessor. It checks the optimum $4/7$ for triple steps 1 and 3 against the Lean result and exercises both verifier errors. [Regression tests](../mcode-lab/probe/test_mcode_alpha.py) · [Independent Lean theorem](sparse_formal/OneThreeDensity.lean)

## Computational comparison

**computer-assisted.** The graph builder stores two signed predecessor indices per state in flat arrays. The max-plus recurrence uses two reusable score buffers. Normalized scores are narrowed losslessly before hashing. Tight-cycle reconstruction removes dead ends through the two predecessor tables and chooses the least surviving successor. This preserves the witness ordering used by the original solver.

Each timed case builds the graph, finds its maximum cycle mean, constructs and checks its potential, and extracts a witness. The benchmark then validates the witness and hashes the ordered states, both predecessor arrays, appended bits, potential, exact fraction and periodic word. The two word checks, hashing, module imports and Python startup are outside the timed interval. The peak working set measures the entire fresh process in MiB. [Benchmark](../mcode-lab/probe/benchmark_graph.py)

The table gives the median of three fresh processes per implementation and cutoff on one Windows 11 Intel Core Ultra 9 275HX workstation with Python 3.12.10, NumPy 2.5.4 and SciPy 1.18.1. Each case forbids every step from 1 through $D$.

| $k$ | $D$ | Legal states | Baseline time | Revised time | Baseline peak | Revised peak | Identical result |
|---:|---:|---:|---:|---:|---:|---:|---|
| 3 | 14 | 425,859 | 5.256 s | 1.621 s | 212.5 MiB | 130.2 MiB | $6/19$, SHA-256 `a44c863f0473e09b27dfe651a0a5ac62f5b2c6455d036a706d3be40c9fe722f0` |
| 3 | 16 | 1,794,256 | 20.917 s | 8.295 s | 659.7 MiB | 316.8 MiB | $6/19$, SHA-256 `9d40e83f2f96fdd36fdc11ea8287b45d275b7c45adb0a036535a719d9a1d7f87` |

These two solves sped up by factors of 3.24 and 2.52, respectively. Their combined bounds and witnesses have the same mathematical reach as the originals. The baseline solver's SHA-256 is `a71578084f3036db9c1fde540bfde5caaa65e2831f9043d2810b8a5d84d581ae`. The revised solver's is `c5f507bcc2e1db7ce890ccf808d52216679394ac8ba1092854e583c4ef7f1cf0`.

**verified.** A single complete replay took 219.2 seconds with the baseline solver and 169.0 seconds with the revised solver. It reproduced all 24 certificates, the 256-family table, six extended cutoffs, the period sweep through 40 and 48 comparisons of brute force with integer programming. The five JSON outputs from both runs matched the archived files byte for byte. Hashing the UTF-8 basename, a zero byte and the raw contents of each output in sorted basename order gives SHA-256 `cca34a8d91c924bff4cda66181ffa252285370899bb09fba1fa6b1b94454c7ec`. [Archived results](../mcode-lab/results) · [Complete verifier](../mcode-lab/probe/mcode_verify.py)

## Reproduction

From the repository root, use Python 3.12 with the pinned MCode dependencies. On Windows, installing the optional `psutil` package enables peak working-set reporting. The following commands materialize the previous solver in the checkout's scratch directory and run each comparison once. Repeat each command in a fresh process for repeated measurements.

```powershell
py -3.12 -m pip install -r mcode-lab/probe/requirements.txt
py -3.12 -c "import pathlib, subprocess; p=pathlib.Path('.tmp/mcode-baseline.py'); p.parent.mkdir(exist_ok=True); p.write_bytes(subprocess.check_output(['git','show','a43cfb2:mcode-lab/probe/mcode_alpha.py']))"
py -3.12 -B mcode-lab/probe/benchmark_graph.py 3 14 --solver .tmp/mcode-baseline.py
py -3.12 -B mcode-lab/probe/benchmark_graph.py 3 14
py -3.12 -B mcode-lab/probe/benchmark_graph.py 3 16 --solver .tmp/mcode-baseline.py
py -3.12 -B mcode-lab/probe/benchmark_graph.py 3 16
py -3.12 -B -m unittest discover -s mcode-lab/probe -p test_mcode_alpha.py
py -3.12 -B mcode-lab/probe/mcode_verify.py --all --output-dir .tmp/mcode-complete
```
