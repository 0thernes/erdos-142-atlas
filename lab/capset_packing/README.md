# From binary flags to ternary caps

**Study 1.0.0 · 20 December 2026 · computer-assisted.** [Finite calculation](finite.txt) · [Final axiom report](AXIOMS.txt) · [Input digests](inputs.json) · [Source hashes](SHA256SUMS)

The exact calculation concerns the earlier seven-dimensional construction in the [Atlas](../capset_world_record/README.md). Keep it separate from the later [Lu v2 packet study](https://github.com/0thernes/erdos142-capset-4a-lu-v2-record/tree/a20b61c283e2d6ea4ece61b7f72f9f00ebe46764). Both concern ternary vector spaces. Neither gives the requested integer asymptotic in Erdős #142.

Read the [transfer proof](Transfer.pdf) and [source](Transfer.tex). The proof gives a uniform loss independent of the number of nested walks. The final joint-score matrix supports a strict lower bound of 2.229716338273918. The next step of size 10⁻¹⁵ is beyond this matrix's root. That upper comparison does not bound the true growth constant.

## Evidence and hypotheses

* The original [Atlas module set](https://github.com/0thernes/erdos-142-atlas/tree/923b901c363ebd728e1be241ab4dab916691bafd/lab/capset_world_record) provides the finite ingredients. inputs.json fixes the LF-normalized hashes. The independent Python calculation checks the flags, code, seven-dimensional alphabets, synchronization, all twelve logarithmic rate comparisons, round parameters and the exact walk counts by splitting the 27 steps into two halves. It compares the final four joint-score entries directly with the Lean literal.
* CapTransfer.lean proves ratesRegular, nestedRecovery, nestedCap and both endpoint implications. It establishes strictGrid by kernel calculation. The input assumptions of certificate4a are UniformPacking for the one-score exclusion procedure and FinalPacking for the joint count. The theorem recoverLu is conditional on UniformPacking. A clean axiom list does not remove these inputs.
* Transfer.tex gives the mathematical proof of the packing steps, using the [Gu argument](https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment/blob/3076b9463ac3cfccd3cc2e704c82705ba01824e6/cap-set-constant/PROOF.md) with the Atlas parameters. Its complete combinatorial construction and the derivation of the matrix from the joint count are outside Lean. This work is unrefereed. [Lu v2](https://arxiv.org/abs/2611.30110v2) reports a stronger 2.230431461.

## Replay

Use Python 3.12 with optimizations disabled, the Lean 4.36.0 toolchain via elan, and a new output directory. From this source folder run

~~~sh
python -I -B check.py ../capset_world_record
python -B replay.py ../capset_world_record ../../cap-replay
~~~

The second command includes the first, then compiles the definitions and performs seven fresh checker runs in order. A completed run writes result.json. Optional arguments to check.py are the input folder and a new JSON output path. Omitting the latter checks the saved certificate.json exactly.

## What would invalidate the evidence?

A changed normalized input digest, a discrepancy between an independently counted entry and the Lean matrix, or a nonpositive strict determinant margin invalidates the finite certificate. A single valid parameter family violating either packing premise defeats the use of the conditional implication in that family. See the final theorem in [CapTransfer.lean](CapTransfer.lean).

The saved nine declarations come from compiling the transfer against previously built inputs. A further clean run stopped at the third independent checker invocation. The complete replay command is supplied for independent use. Only a successful run produces its own result.json. Rebuild the manuscript with `tectonic Transfer.tex`. AI-assisted and unrefereed.
