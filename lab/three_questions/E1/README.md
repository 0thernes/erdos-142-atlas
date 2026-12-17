# Prime thresholds for bounded-degree excess entropy

[Paper](PrimeBudget.pdf) · [Source](PrimeBudget.tex) · [Lean](PrimeBudget.lean) · [Proof log](../verification.txt)

Fix $k\ge3$ and $D\ge1$, let R(n) = r_k(n), let H_D(n) maximize log2 independent-set count over induced hosts of maximum degree at most D, and put C = limsup H_D(n)/R(n).

**Paper theorem.** On any sequence attaining C > 1, take x = c ln n for any fixed c > 1. With b = -log2(1-2^(-kD)), κ = -log2(1-2^(-k)) and a = b(C-1)/(C(1-κ)), the limiting lower fraction of primes up to x for which p R(ceil(n/p))/R(n) > 1+at is at least 1-1/(c(1-t)) for each fixed 0 < t < 1-1/c. The logarithmically weighted mean ratio has lower limit at least 1+a(1-1/c).

**Single scale.** If 2^(-j) < a/2 and c > 2(1+3^j), the limiting lower ratio x R(ceil(n/x))/R(n) is at least (1+a/2)/(1+2^(-j)) > 1. This uses a fixed constant c depending on the cap and the size of the gap.

**Scope.** Lean verifies the finite weighted double count for arbitrary Boolean incidence matrices with integral weights. The paper supplies the prime-divisibility, entropy and limit arguments. All-length sharp counting remains open. Independent review and priority are outstanding. Starting point for comparison is the Atlas crossing argument at db1d1de4.

## Replay

From this directory run the following with Lean 4.35.0 and Tectonic installed.

~~~powershell
lean PrimeBudget.lean
tectonic PrimeBudget.tex
~~~

The checked theorem should report only propext and Quot.sound. The TeX run requires a local bundle or network access for missing resources. The original run issued a fontconfig warning and produced a PDF.
