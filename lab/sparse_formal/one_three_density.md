# Exact finite extremum for the two steps 1 and 3

Let $f(n)$ be the maximum number of occupied sites in $[0,n)$ with no occupied triple $x,x+d,x+2d$ for either $d=1$ or $d=3$. The kernel-checked answer for every integer $n\ge0$ is
$$
f(n)=
\begin{cases}
4 & n=5,\\
\lceil 4n/7\rceil & n\ne5 .
\end{cases}
$$
It gives the following sharp finite bounds and limiting density.
$$
4n\ \le\ 7f(n)\ \le\ 4n+8,\qquad f(7q)=4q,\qquad
\lim_{n\to\infty}f(n)/n=4/7.
$$
The additive constant eight in the upper bound is the smallest possible. On five sites, $\{0,1,3,4\}$ has four points and scaled surplus $7\cdot4-4\cdot5=8$. This formalizes the concrete pair $\{1,3\}$ from the paper. The paper derives the classification of every pair of steps and the prime-length minimizer separately. [Paper derivation](../../seats/astra-pair-formulas.md) · [Lean proof](OneThreeDensity.lean)

The exceptional five-site configuration cannot recur at length twelve. If eight sites were occupied, the four-point limit on each seven-site window would force at least four occupied sites among the first five and among the last five. Avoiding three consecutive ones forces both end windows to be `11011`. This occupies sites 1, 4 and 7, a forbidden triple. Hence $f(12)\le7$. Every additional block of seven contributes at most four. Together with the matching lower construction and the surplus bound, this settles all lengths congruent to five modulo seven. The same bounds and the exact multiples of seven settle the other residue classes. Historical priority for this exact finite formula remains unverified. [Formal proof of the finite formula](OneThreeDensity.lean)

| Lean declaration in `SparseSteps.OneThree` | Mathematical statement |
|---|---|
| `maximum_formula` | The maximum is four on five sites and equals $\lfloor(4n+6)/7\rfloor$ at every other length. The numerator expresses $\lceil4n/7\rceil$ using integer division. |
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

Three mutations exercised the proof dependencies in fresh Lean sessions. Lowering the uniform boundary constant from eight to seven broke the small-interval proof. Replacing period mask 45 by mask 51 broke `witness_legal`. Removing the length-five exception from `maximum_formula` failed at the five-site equality witness. A separate dynamic program tracking the previous six binary sites matched the formula for every length from zero through 700. Run `python -B lab/tests/test_one_three_maximum.py` from the repository root to repeat that comparison. [Independent finite recurrence](../tests/test_one_three_maximum.py)
