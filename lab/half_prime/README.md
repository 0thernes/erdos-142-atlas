# One prime suffices for interval doubling

**Study 1.0.0 · 17 December 2026**

Alexander Stephen Donahue · Independent Researcher, Spokane, Washington · [ORCID](https://orcid.org/0009-0006-8168-9648)

[Paper](HalfPrime.pdf) · [TeX](HalfPrime.tex) · [Elementary argument](HalfPrime.lean) · [Arithmetic closure](Internal.lean) · [Refinement](Remainder.lean) · [Upper example](Endpoint.lean)

Let $r_k(n)$ be the largest size of a set in $[0,n)$ avoiding all positive-step arithmetic progressions of length $k$. Let $D_k$ be the infimum of $r_k(2n)/r_k(n)$ over positive integer $n$. Set $h=\lfloor k/2\rfloor$.

**Proof-checked.** For every integer $k\ge4$,

$$
2-\frac{1}{h-1}\le D_k\le 2-\frac1{\lceil k/2\rceil}.
$$

Lean checks the integer inequality for every length and both counts giving the upper example. The [formal companion in the Dossier](https://github.com/0thernes/erdos-142-frontier-dossier/blob/4a4c8cab757f9ad9e8d4794047f15429703b45df/lab/half_prime/README.md#real-infimum) proves the passage to the real infimum over every positive integer length. The upper example gives one member of the ratio set. The calculation alone does not show that this member is a minimum. At $k\ge9$ the lower estimate improves the three-prime bound in [the original study](https://github.com/0thernes/erdos-142-atlas/releases/tag/prime-blocks-v1.0.0). Stronger special-purpose estimates may apply at individual lengths.

The proof uses one prime between $h$ and $2h$. Take a prime digit lift, cut off any number of equal-width strips and bound the discarded mass by subadditivity. The surviving block has enough mass for a gap of length $\lfloor n/h\rfloor$. The two capacities $h$ and $h-1$ exclude every crossing progression. The Lean declaration `HalfPrime.recover` derives the previous integer estimate unconditionally from Mathlib's [Bertrand theorem](https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/Bertrand.html). The general ternary Goldbach theorem itself is outside this work.

**Proof-checked refinement.** More generally take integers $h\ge2$ with $2h\le k$. If $p+a+1=2h$, $p$ is prime, $a$ is a nonnegative integer, and $t$ is a positive integer with $ta\le p$, the bound is $2-2/(2h-1-1/t)$. At $t=1$ this recovers the first estimate. The improvement is strict for $t>1$. For $k=16$ use $p=13$, $a=2$, $t=6$ to obtain $166/89$.

**Derived on paper.** Applying the prime number theorem to the refined estimate gives the following bounds for $E_k=k^2(D_k-2+2/k)$.

| Sequence | Lower bound for liminf | Upper bound for limsup |
|---|---:|---:|
| Even $k$ | −2 | 0 |
| Odd $k$ | −4 | 2 |

The existence and value of a second-order coefficient remain open in this study. The proof leaves the triple case and the fixed-length asymptotic in [Erdős #142](https://www.erdosproblems.com/142) open.

## Replay

The two Mathlib fingerprints in the receipt are SHA-256 of the pinned Git source bytes. The first version used the hashes of a Windows checkout, which caused the Linux replay to stop at the first Mathlib source. Only a uniform CRLF checkout of those two dependencies is converted to LF for this comparison. Mixed endings and changed bytes fail. The six study and imported local files retain byte-exact checks. No theorem or paper statement changed.

[Automated checks](https://github.com/0thernes/erdos-142-atlas/actions/workflows/half-prime.yml) run when this study or either imported local source changes. The proof job recomputes the finite table, tests receipt protection and replays all eight modules. It compares six theorem dependency reports with the stored receipt. The paper job builds the manuscript twice and checks references and extracted text. The [Dossier replay](https://github.com/0thernes/erdos-142-frontier-dossier/blob/4a4c8cab757f9ad9e8d4794047f15429703b45df/lab/half_prime/replay.py) adds a ninth module for the [infimum proof](https://github.com/0thernes/erdos-142-frontier-dossier/blob/4a4c8cab757f9ad9e8d4794047f15429703b45df/lab/half_prime/Infimum.lean). Its [two-page note](https://github.com/0thernes/erdos-142-frontier-dossier/blob/4a4c8cab757f9ad9e8d4794047f15429703b45df/lab/half_prime/Infimum.pdf) describes the domains and the four additional theorems. The prime number theorem application remains on paper.

Use Python 3.10 or later, Git, Lean 4.35.0 with Lake, and Mathlib commit `56a005855ea17e0b0958f73ec801ae140b0a1679`. Use LF checkout on all platforms. Prepare Mathlib in a separate directory. From that checkout run

~~~sh
git checkout --detach 56a005855ea17e0b0958f73ec801ae140b0a1679
lake exe cache get Mathlib/NumberTheory/Bertrand.lean
~~~

From the study directory, verify the distributed bytes before compiling. The example uses a POSIX shell. Write generated files to a separate directory so a replay leaves the reference receipt and PDF unchanged.

~~~sh
sha256sum -c SHA256SUMS.txt
out=$(mktemp -d)
python -B test_half_prime.py | diff -u finite.json -
python -B replay.py --mathlib /path/to/mathlib4 --receipt "$out/actual.json"
tectonic --outdir "$out" HalfPrime.tex
~~~

The replay compares the pinned Mathlib revision, module hashes and theorem dependencies with [the reference receipt](replay.json). The local platform identifier may differ. The two original modules may sit next to the new sources as in the portable package or under `uniform_variation` and `prime_block_doubling` in the enclosing lab. Pass `--lab /path/to/lab` for a separate lab checkout. Use `--overlay` only for a matching supplemental cache. The replay trusts the compiled Mathlib prerequisites, checks the revision and four source digests, rebuilds eight modules in a fresh directory, and verifies six axiom reports against exactly `propext`, `Classical.choice` and `Quot.sound`. The two Mathlib sources are recompiled with their original module names. The setup files locate the isolated artifacts without writing into Mathlib.

The separate finite checks solve a minimum hitting-set problem on every positive-step progression. They cover 252 small pairs, 21 endpoint pairs and 3,456 parameter checks. These examples provide independent regression tests. They cannot establish a universal bound.
