# Exact interval density for the two steps 1 and 3

Let $f(n)$ be the maximum number of occupied sites in $[0,n)$ with no occupied triple $x,x+d,x+2d$ for either $d=1$ or $d=3$. The Lean development proves
$$
4n\ \le\ 7f(n)\ \le\ 4n+8,\qquad f(7q)=4q,\qquad
\lim_{n\to\infty}f(n)/n=4/7.
$$
The additive constant eight in the upper bound is the smallest possible. On five sites, $\{0,1,3,4\}$ has four points and scaled surplus $7\cdot4-4\cdot5=8$. This formalizes the concrete pair $\{1,3\}$ from the paper. The paper derives the classification of every pair of steps and the prime-length minimizer separately. [Paper derivation](../../seats/astra-pair-formulas.md) · [Lean proof](OneThreeDensity.lean)

| Lean declaration in `SparseSteps.OneThree` | Mathematical statement |
|---|---|
| `count_seven` | Every seven-site subinterval of a legal word contains at most four occupied sites. The proof converts its seven Boolean values to the previously checked mask and applies `SparseSteps.sevenWindow`. |
| `finite_upper`, `boundary_constant_iff` | Tiling by seven-site intervals and handling each possible remainder gives the upper bound for arbitrary words. A uniform integer constant works exactly when it is at least eight. |
| `witness_legal`, `maximum_sandwich` | Rotating the certified pattern with occupied residues $\{0,2,3,5\}\pmod 7$ so it starts at residue 2 gives a legal prefix with at least $4n/7$ points for every $n$. |
| `maximum_attained`, `le_maximum`, `maximum_at_multiples` | The maximum is attained, bounds every legal word and equals $4q$ at length $7q$, including $q=0$. |
| `density_four_sevenths` | For every integer $q>0$ and $n\ge 8q$, the two cross-multiplied inequalities give $\lvert 7f(n)/n-4\rvert\le1/q$. This proves the stated limit using natural-number arithmetic. |
| `rejected_word_fails` | Repeating the originally proposed residues $\{0,1,4,5\}\pmod 7$ fails on eight sites because $1,4,7$ are all occupied. |

The proof imports the existing finite-window module and Lean’s standard library. Its finite checks use kernel reduction. The printed dependencies for the extremal density theorem are `propext`, `Classical.choice` and `Quot.sound`. The direct upper bound uses only `propext` and `Quot.sound`. [Earlier finite-window proofs](LocalWindows.lean) · [Pinned toolchain](../../lean/lean-toolchain)

From the Z-drive atlas root, the following PowerShell commands compile both modules and recheck the exported proof objects. The output directory is under the local Git directory.

```powershell
$pin = (Get-Content -LiteralPath 'lean/lean-toolchain' -Raw).Trim()
$proofOut = Join-Path (git rev-parse --absolute-git-dir) 'sparse13-proof'
[System.IO.Directory]::CreateDirectory($proofOut) | Out-Null
$oldLeanPath = $env:LEAN_PATH
try {
    $env:LEAN_PATH = $proofOut
    elan run $pin lean -o (Join-Path $proofOut 'LocalWindows.olean') lab/sparse_formal/LocalWindows.lean
    if ($LASTEXITCODE -ne 0) { throw 'LocalWindows compilation failed' }
    elan run $pin lean -o (Join-Path $proofOut 'OneThreeDensity.olean') lab/sparse_formal/OneThreeDensity.lean
    if ($LASTEXITCODE -ne 0) { throw 'OneThreeDensity compilation failed' }
    elan run $pin leanchecker OneThreeDensity
    if ($LASTEXITCODE -ne 0) { throw 'Kernel recheck failed' }
} finally {
    $env:LEAN_PATH = $oldLeanPath
}
```

Two mutation controls exercised the proof dependencies in fresh Lean sessions. Replacing eight by seven in `finite_upper` broke its small-interval proof. Replacing mask 45 by mask 51 in `witness` broke the proof of `witness_legal`.
