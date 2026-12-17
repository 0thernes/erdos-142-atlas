# A sharp threshold for the product cardinality inequality

Alexander Stephen Donahue · Independent Researcher, Spokane, Washington · [ORCID](https://orcid.org/0009-0006-8168-9648) · 17 December 2026

[Paper](SharpCopies.pdf) · [Source](SharpCopies.tex) · [Sufficiency](SharpCopies.lean) · [Sharpness calculation](Window.lean) · [Dependencies](axioms.txt) · [Exact tests](verify.py) · [Results](checks.txt) · [Hashes](SHA256SUMS)

## What changes

The earlier [exact-cardinality paper](https://doi.org/10.5281/zenodo.25120511) used $B\delta\ge100r$ for its proof with disjoint copies. The companion scalar calculation already allowed $20r$. Here $B\delta\ge128r/9$ suffices for the same quarter-size product inequality. For order $r=9$ and density $1/4$ these three sufficient copy counts are 3600, 720 and 512 respectively.

This coefficient is sharp for the particular test on the unmodified product. For any smaller coefficient, a product of one-bit Bernoulli measures fails the test in arbitrarily high orders. Those edgeless examples still admit actual sets of the requested size. The obstruction concerns the proof technique.

On the original vertex set the second result gives all integer sizes through $\max(1,\lfloor pN/9\rfloor)$ under the comparison and rejection bounds, improving $pN/64$. The parameter $p$ from the Fourier construction depends strongly on the order. These are feasibility results for the relaxation. Erdős #142 remains open.

## What was checked

| Component | Evidence |
|---|---|
| Two positive forms, linear estimate, summation and quarter-size threshold | Proof-checked given the block data in SharpCopies.lean |
| Eventual strict energy bound for any fixed $8<c<128/9$ | Proof-checked for the displayed coefficients in Window.lean |
| Projection onto centered supports and the Bernoulli basis calculation | Written proof, with exact finite binomial matrix tests |
| Improved direct bound | Written deduction with the scalar steps checked in Lean |
| Boolean inversion, rejection estimate and transfer | See the [earlier paper](https://github.com/0thernes/erdos-142-atlas/blob/be0a8853ed3fa5db0149f0caf49dbea5c27eef53/lab/exact_cardinality/ExactSize.pdf) and [Lean transfer](https://github.com/0thernes/erdos-142-atlas/blob/be0a8853ed3fa5db0149f0caf49dbea5c27eef53/lab/exact_cardinality/Transfer.lean) |

The [later Fourier development](https://github.com/0thernes/erdos-142-atlas/tree/961b89fe1122cb024f45c682d0fd2b4b58e5863a/lab/omni_unconditional_lasserre/UnconditionalLasserre) supplies the analytic estimates for its specific law. In [MainBarrier.lean](https://github.com/0thernes/erdos-142-atlas/blob/961b89fe1122cb024f45c682d0fd2b4b58e5863a/lab/omni_unconditional_lasserre/UnconditionalLasserre/MainBarrier.lean#L1491-L1546) the two-sided comparison is internal to the proof. [FourierExtraction.lean](https://github.com/0thernes/erdos-142-atlas/blob/961b89fe1122cb024f45c682d0fd2b4b58e5863a/lab/omni_unconditional_lasserre/UnconditionalLasserre/FourierExtraction.lean#L1771-L1782) proves the kernel estimate used by the earlier rejection lemma. Combining the results across these developments is a mathematical argument outside the present Lean files.

## Reproduce

Use Python 3.10 or later and the standard library from the study directory.

~~~sh
sha256sum -c SHA256SUMS
python -I -B verify.py > actual.txt
diff -u checks.txt actual.txt
tectonic SharpCopies.tex
~~~

For the formal checks, use Lean 4.35.0 with a built [Mathlib 56a0058](https://github.com/leanprover-community/mathlib4/commit/56a005855ea17e0b0958f73ec801ae140b0a1679). From its Lake project, set STUDY to the absolute path to this folder and run

~~~sh
lake env lean -j1 -DwarningAsError=true "$STUDY/SharpCopies.lean" > actual-axioms.txt
lake env lean -j1 -DwarningAsError=true "$STUDY/Window.lean" >> actual-axioms.txt
diff -u "$STUDY/axioms.txt" actual-axioms.txt
~~~

The regression suite checks 1,125 rational block examples, 846 binomial matrix entries, three exact failing product inequalities and a deliberately overstated coupling. It does not prove the asymptotic statement by sampling.

AI-assisted research, unrefereed. No priority claim is made.
