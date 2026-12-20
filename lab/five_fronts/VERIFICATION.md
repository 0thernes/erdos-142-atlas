# Reproducing the five studies

Study edition 1.1.0 · 20 December 2026

This verification update preserves the mathematical scope and the Lean sources of [study 1.0.0](https://github.com/0thernes/erdos-142-atlas/releases/tag/five-fronts-v1.0.0). It supplies one clean replay for all four directories. Earlier transcripts are historical evidence. The particular signed-memory construction and the three-term analytic implication remain arguments in the manuscripts.

## Establish the origin of the files

Start with a fresh checkout of the [Atlas](https://github.com/0thernes/erdos-142-atlas). Resolve the study tag or a specific commit independently. Keep all four directories together. Run the commands below in lab/five_fronts with Python 3.9 or newer. Put downloads and logs outside that directory. A changed, missing or extra file will fail the inventory check. The manifest covers all files except itself and Python bytecode caches. To audit before executing any local code, use an independent tool such as sha256sum -c CHECKSUMS.sha256.

The digest verifies the bytes against a trusted copy of the manifest. An attacker who can replace both can create a new matching pair. Confirm the Git origin, object ID and release asset digest separately. These checks cannot establish authorship, originality or peer review.

## Check the recorded evidence

~~~sh
python -I -B verify.py
~~~

This checks the inventory, recorded theorem reports, archived source hashes where available, eight rejection tests, the independent circle enumeration and the rational projection estimates. The matching transcripts from 1.0.0 contain no per-source digests. The current inventory pins those sources, and recompilation tests them independently. The explanatory ring tactic message in the historical concentration transcript comes from an intermediate tactic attempt. The relevant evidence is the successful elaboration and kernel check of the final declarations.

To repeat both the exact signed-memory verifier and the numerical margin check, supply the [corrected v3 checkout](https://github.com/0thernes/erdos-142-behrend-4c-record-v3/tree/785182aff1b6a3ab93450a113e1a50b3d26dbe70). Use a separate directory for it.

~~~sh
git clone https://github.com/0thernes/erdos-142-behrend-4c-record-v3.git ../v3-review
git -C ../v3-review checkout --detach 785182aff1b6a3ab93450a113e1a50b3d26dbe70
python -I -B verify.py --v3 ../v3-review
~~~

The v3 check verifies the two Git objects and compares their contents with the files before executing the verifier. It checks 67,915 ordinary nodes, 19 marked knots and eight negative controls. The separate rational checks assume the stated derivative bounds. Neither calculation proves the analytic interpolation or compact-row hypotheses.

## Compile and replay the Lean proofs

Use elan with Lean 4.35.0. The digits proof is independent of Mathlib.

~~~sh
python -I -B replay.py digits
~~~

The other studies require a built Mathlib checkout at commit 56a005855ea17e0b0958f73ec801ae140b0a1679. For example, with Git, elan and a POSIX shell, use a fresh clone outside the study.

~~~sh
git clone https://github.com/leanprover-community/mathlib4.git ../mathlib-review
git -C ../mathlib-review checkout --detach 56a005855ea17e0b0958f73ec801ae140b0a1679
(cd ../mathlib-review && lake exe cache get)
export MATHLIB_DIR="$(cd ../mathlib-review && pwd)"
python -I -B replay.py all
~~~

In PowerShell set `$env:MATHLIB_DIR = (Resolve-Path '../mathlib-review').Path` after building the pinned checkout. Use the same Python commands. For individual checks, replace all with digits, concentration, transfer or matching. Both the root command and each directory's replay.py process complete projects. The transfer proof uses the included integer prefix of an earlier lattice argument. The odd-modulus suffix is outside this proof.

| Directory | Modules | Main formal boundary |
|---|---:|---|
| digits | 10 | The one-count digit property, injective symbol encoding and sharp uniform two-interval allowance |
| concentration | 15 | The original two-interval lower bound for Interval.r 5 with the logarithmic power −1/3 |
| transfer | 4 | The eventual bound for rothNumberNat given compact row data in every dimension |
| matching | 2 | Real scalar margins and a necessary restriction on the two-experiment method |

For each directory the runner starts in an empty temporary directory, copies the declared source files, rejects Lean warnings and unapproved axioms in reported dependencies, and requires an explicit leanchecker replay line for every module. Check the exit status and the final PASS lines. The only permitted axioms in the selected reports are propext, Classical.choice and Quot.sound. Compiled dependencies, the toolchain and the local OS are trusted. A successful run does not certify that the intended mathematics has been encoded correctly. Compare the theorem hypotheses with each manuscript.

## Rebuild the manuscripts

Use Tectonic with a TeX bundle, in a separate working copy. Run tectonic paper.tex inside digits, concentration and transfer, and tectonic Projection.tex inside matching. Include certificates.tex with the digit manuscript. TeX distributions and timestamps can change PDF bytes. The manifest identifies the deposited PDFs. Review the rendered statements and bibliography after a rebuild.

The [study guide](README.md) gives the proof boundaries and the [open combination question](https://github.com/0thernes/erdos-142-atlas/issues/20) states what connecting the two five-term results would require.
