# Moonlab annealing for maximum 3-AP-free subsets

The executable encodes a subset of $\{0,\ldots,N-1\}$ with $N$ vertex bits and one auxiliary bit for each three-term progression with positive common difference. Translating every vertex by one gives the usual interval $[N]$. The simulator's exact ground energy is $-r_3(N)$. Its ground degeneracy counts extremal subsets. Its reported success probability is the mass on these ground states in the final simulated statevector. [Pinned Moonlab API](https://github.com/tsotchke/moonlab/blob/cd3b2347e3739327548708073d7e4ac710cc6a6c/src/algorithms/quantum_annealing.h)

## Why the reduction preserves extremizers

**derived.** For fixed vertex bits $a,b,c$, minimize over the auxiliary bit $w$ the cost

$$
2wc + 3(ab-2aw-2bw+3w).
$$

The unique minimizing choice $w=ab$ gives $2abc$. Summing over progressions and subtracting the number of selected vertices gives $E(S)=-|S|+2t(S)$, where $t(S)$ counts the progressions contained in $S$. If $S$ contains a progression, deleting any vertex of that progression removes $h\ge1$ progressions and changes the energy by $1-2h<0$. A minimizer is therefore progression-free. Among progression-free sets, exactly the largest ones minimize energy. Each admits exactly one minimizing auxiliary assignment, which gives the degeneracy claim. [QUBO construction](anneal_ap3.c)

**proof-checked.** Lean verifies the one-progression inequality and equality condition, their extension to any finite list of gadgets, and the strict energy decrease given the before-and-after counts for a deletion. The correspondence between those counts and actual sets in the preceding paragraph is a mathematical argument. The C execution and simulator numerics are checked separately. [Lean source and axiom queries](RosenbergAP3.lean)

| Lean 4.35.0 theorem in namespace `RosenbergAP3` | Output of `#print axioms` |
|---|---|
| `term_lower`, `term_eq_iff` | no axioms |
| `total_lower` | `propext` |
| `total_eq_iff`, `deleting_hit_lowers` | `propext`, `Quot.sound` |

## Input bounds and numerical checks

**verified · bug.** The original wrapper read positional arguments before checking their count and wrote a fixed 256-row progression table before determining whether the model would fit. It also retained the QUBO matrix on a donor error. The wrapper now checks the three arguments, counts the required qubits, and fills the allocated matrix directly. It returns exit code 2 for invalid input and 1 for an allocation or simulator failure. Moonlab accepts up to 32 logical qubits on native 64-bit builds and up to 10,000,000 steps. The largest admissible interval is $N=10$ with 30 qubits. At $N=11$ the encoding already needs 36 qubits. Time and memory for statevector simulation grow with the encoded size. [CLI](anneal_ap3.c) · [Pinned donor implementation](https://github.com/tsotchke/moonlab/blob/cd3b2347e3739327548708073d7e4ac710cc6a6c/src/algorithms/quantum_annealing.c)

**computer-assisted.** The short native regression exercises 21 invalid invocations and eight numerical runs. An independent Python oracle enumerates subsets directly for $1\le N\le7$ and checks the energy, degeneracy, uniform baseline and every reported ground sample. A separate run at $N=5$, $T=50$, and 2,000 steps reproduces success probability $0.934274$ and the unique optimal vertex mask 27. The annealer uses 4,096 samples and seed 142. Moonlab computes the ground energy and degeneracy by classical exhaustive enumeration after state evolution. These results concern finite, simulated systems. [Regression](check_anneal.py) · [Archived numerical outputs](../results/moonlab_anneal.out)

**verified.** A Windows replay matched all 12 JSON fields on all five archived runs, including both choices of annealing time at 20 qubits. The input schedules are listed below. Sorting the keys in each output row, using compact JSON separators and appending one LF per row gives the same SHA-256 for the replay and the archived rows, `27a4bbd87e90c351d032b09431c1829e8b5a35b0ee51aee23e1a93fe8233e786`. [Archived transcript](../results/moonlab_anneal.out)

| $N$ | Logical qubits | $T$ | Steps | Ground energy | Ground degeneracy | Ground-state probability |
|---:|---:|---:|---:|---:|---:|---:|
| 5 | 9 | 50 | 2,000 | −4 | 1 | 0.934274 |
| 6 | 12 | 50 | 2,000 | −4 | 4 | 0.780163 |
| 7 | 16 | 50 | 2,000 | −4 | 10 | 0.884551 |
| 8 | 20 | 10 | 1,000 | −4 | 25 | 0.479459 |
| 8 | 20 | 50 | 2,000 | −4 | 25 | 0.975072 |

## Reproduction on Windows

Use a MinGW-w64 GCC compiler on PATH and set the environment variable `MOONLAB_SOURCE` to a checkout of the pinned donor containing its `build_mingw/libquantumsim.dll` and import library. The tested DLL provides the statevector and QAOA entry points. The build below compiles the annealer from the pinned source because that DLL omits the annealer exports. Execute from the atlas root.

~~~powershell
$moonlab = (Resolve-Path -LiteralPath $env:MOONLAB_SOURCE).Path
$bin = Join-Path (Get-Location) '.tmp/moonlab-native'
[IO.Directory]::CreateDirectory($bin) | Out-Null
$cli = 'grok-dossier/tsotchke-lab/moonlab'
gcc -std=gnu11 -O2 -Wall -Wextra -Werror "-I$moonlab/src" -c "$cli/anneal_ap3.c" -o "$bin/anneal_ap3.o"
gcc -std=gnu11 -O2 "-I$moonlab/src" -c "$moonlab/src/algorithms/quantum_annealing.c" -o "$bin/quantum_annealing.o"
gcc "$bin/anneal_ap3.o" "$bin/quantum_annealing.o" "-L$moonlab/build_mingw" -lquantumsim -lm -o "$bin/anneal_ap3.exe"
$env:Path = "$moonlab/build_mingw;" + $env:Path
$env:OMP_NUM_THREADS = '4'
py -3.12 -B "$cli/check_anneal.py" "$bin/anneal_ap3.exe" --archive
lean +leanprover/lean4:v4.35.0 "$cli/RosenbergAP3.lean"
~~~

Omitting `--archive` runs the short regression alone. The optional full replay compares every numerical field against the five archived rows, which include two 20-qubit evolutions at $N=8$. Fixed-seed sample selection can depend on floating-point behavior across compiler and library builds. The Windows replay used MinGW-w64 GCC 16.1.0 and the donor DLL with SHA-256 `b7c52ee784d908bcc3f37f89be38a5e87e1cbee4a0e7fbcdaf2cce192d4d492b`. The archived input/output transcript has SHA-256 `9d4eb33ca0a43e9716296f9ece3d4455b735b19ce77cdb927f2010f16501f33c`. [Archived transcript](../results/moonlab_anneal.out)
