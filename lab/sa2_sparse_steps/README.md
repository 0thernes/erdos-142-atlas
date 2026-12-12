# Sparse steps suffice at round two

**Roadmap 15 · 11 December 2026 · Alexander Stephen Donahue and the Erdős #142 project team**

[Read the paper](IntervalRate.pdf) · [LaTeX source](IntervalRate.tex) · [Projected grids](Grid.lean) · [Rate arithmetic](Rate.lean) · [Exact replay](verify.py)

For a fixed integer $k\ge 3$, let $H_k(N)$ contain the nonconstant $k$-term arithmetic progressions on $N$ consecutive integers. Start at round zero with the edge LP. Round two multiplies the edge slacks by up to two Boolean literals and requires consistent local distributions through three sites. No positive semidefinite constraint is imposed.

$$
\lim_{N\to\infty}\frac{\mathrm{SA}_2(H_k(N))}{N}
= R_k = \frac{(k-1)(k^2-3k+3)}{k^3-3k^2+5k-2}.
$$

**Status — paper-only for the general interval theorem.** The proof works unchanged if we keep only steps whose prime divisors are at most $4k^4$. For any fixed $k$, one can even choose a single infinite step set whose counting function eventually lies below any prescribed function tending to infinity. This requires all interval translates of the selected steps. The sparse-set selection can cost the explicit rate.

The proof gives a conservative finite estimate. With $J=4k^4$, $P=J!$, $\lambda=1+1/(10^8 k^{10})$, $h\ge 8k$ integral and $N\ge JP^{3h+1}$, the excess over $R_k$ is between zero and $2048k^7\lambda^{-h}$. This threshold is enormous. The formula concerns a relaxation limit, distinct from a finite optimum and from the extremal count $r_k(N)$. [Erdős Problem #142](https://www.erdosproblems.com/142) remains open.

## What changed

| Question | Evidence | Status |
| --- | --- | --- |
| Was the interval value for seven missing? | [The earlier Atlas theorem](https://github.com/0thernes/erdos-142-atlas/blob/b215cebcffe5a131b517e2074b07e4afdce244b9/lean/SA2PrimeResonanceClosure.lean) already proves the interval limit $186/229$ in its scaled moment model. Its proof uses 60 templates. The separate eleven-point cyclic value alone would not suffice. | proof-checked |
| How do all lengths fit together? | The shared Workspace argument gives separate even and odd grids, plus finite certificates for 3, 5 and 7. The projected seven-point calculation uses 15 weighted rows and 21 shapes. | proof-checked for the projected reduction |
| What was added here? | An explicit uniform rate, smooth-step restriction, one fixed step set under an arbitrary divergent budget, and a direct triple comparison in vacancy coordinates. | paper-only for the analytic claims |
| Which computations were replayed? | 99 lengths, 20,353 lifted rows, 83 altered coefficients rejected. The program expands each lifted vacancy polynomial before identifying affine shapes. | verified |

The roadmap discrepancy is a **gap** in coverage of the earlier interval theorem. The all-length proof builds on the team's *Two rounds of Sherali–Adams for arithmetic progressions and a third-round obstruction* and *A power saving on finite intervals*. The Atlas supplies earlier single-length proofs and the symmetric lower construction. Codex and ChatGPT Workspace assisted with proofs, verification and writing. Priority and independent peer review are pending.

## Reproduce

From this directory, using Lean 4.35.0 and Python 3.9 or newer, run

```sh
lean -j1 -DwarningAsError=true Grid.lean
lean -j1 -DwarningAsError=true Rate.lean
python -B verify.py
tectonic -X compile IntervalRate.tex
```

The Lean files are independent and use no Mathlib. See [the recorded axiom reports](axioms.txt) and [the finite checks](replay.txt).

* `Interval142.projectedMargin` proves the margin from the row hypotheses. `projectedExact` includes the zero-array witness. `intervalSevenProjection` proves the scaled upper inequality. The small odd cases use actual finite shape sums.
* `SparseRate.pairControl`, `finiteMargin` and `absorb` prove scalar implications for integer-scaled parameters. Common denominators suffice for rational data.
* The map from interval moments to those hypotheses, including the scale distribution, displacement estimates and padding, is proved in the paper. Lean does not verify that passage or the sparse counting corollary. A finite replay cannot establish the universal claim.

The stand-alone Lean checks do not change the release counts of either repository.
