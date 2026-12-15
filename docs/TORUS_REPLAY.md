# Replaying the 7-grid theorem and the torus bound

[Paper](../lab/torus7/Torus.pdf) · [Source](../lab/torus7/Torus.tex) · [Code and transcripts](../lab/torus7/README.md) · [Audit of angles 8–28](../lab/torus7/Roadmap.md)

The finite theorem says that 19 is the largest possible size of a reducible subset of the affine plane over the field of seven elements. A set is reducible if each nonempty finite subset contains a point that is not the midpoint of two different members. This rules out some configurations which contain arithmetic progressions while allowing others.

## Three checks with different scopes

| Check | How to verify it | What a pass establishes |
|---|---|---|
| Published package | From the folder below, check SHA256SUMS.txt | The bytes match the research snapshot. |
| Lean 4.35.0 | Supply the prebuilt, pinned Mathlib checkout described in the [package](../lab/torus7/README.md). | All ten files compile with warnings as errors. The script checks 25 dependency reports. |
| C++20 | Compile and run all three enumerations. | The census and both exclusions reproduce the recorded counts, ignoring elapsed time. |

~~~sh
cd lab/torus7
sha256sum -c SHA256SUMS.txt
python replay.py --mathlib /path/to/mathlib4
python replay.py --cpp
~~~

Use Git, Python 3.12, elan and a C++20 compiler. Mathlib must be at revision 56a005855ea17e0b0958f73ec801ae140b0a1679. The optional flag --march-native enables local CPU optimizations. On Windows a shell with sha256sum or the Python integrity check below suffices for the first step.

~~~python
from pathlib import Path
from hashlib import sha256

for line in Path("SHA256SUMS.txt").read_text("utf8").splitlines():
    digest, name = line.split("  ", 1)
    if sha256(Path(name).read_bytes()).hexdigest() != digest:
        raise SystemExit("Mismatch in " + name)
print("Package matches manifest")
~~~

## Reading the evidence

[Main.lean](../lab/torus7/Main.lean) proves the upper bound for every reducible set and supplies a set of size 19. [Grid.lean](../lab/torus7/Grid.lean) invokes a compiled LRAT certificate checker. Its compiler dependency is explicit in [checks.txt](../lab/torus7/checks.txt). There are no user-declared axioms or proof placeholders in these ten modules.

The census contains 8,742,384 sets of size 19 in 89 affine orbits. Two algorithms exclude a line with fibre sizes 18, 19, 19. The [direct search](../lab/torus7/Strong.md) ends with 153,963 complete peeling tests. The [projected search](../lab/torus7/Projection.md) tracks only the two larger fibres. It has 37 surviving paths after nine deletions and zero after ten. A valid order would require 38. Both methods share the mathematical reduction to affine orbits.

The [quotient proof](../lab/torus7/Quotient.lean) uses the finite hypotheses to bound a grid trace by 163. [Rigidity](../lab/torus7/Rigidity.lean) limits equality to two possible size profiles. Testing the line with sizes 19, 18, 18 could eliminate both. The paper averages grid translates to bound the area by $163/441$, improving the $2/5$ comparison in [Elsholtz and Roth, §7](https://arxiv.org/pdf/2611.40206v1#page=26). The concrete C++ exclusions and the measure argument have no end-to-end Lean proof here.

## Provenance

The [Atlas snapshot](https://github.com/0thernes/erdos-142-atlas/tree/ade992ef8b902459c094315d4ded2b89afdeb1b6/lab/torus7) and [Dossier snapshot](https://github.com/0thernes/erdos-142-frontier-dossier/tree/311bcbcb437bca1d324bf01b74027b6e46798612/lab/torus7) contain the same 28 files. Their intrinsic directory identifier is swh:1:dir:07b149ffff9733c00fdb2d3f28af91fc11acb32c. The identifier follows from the Git tree and does not attest to archive ingestion.

The results concern finite grids and a continuous extremal problem. Determining the asymptotic equivalent in Erdős #142 remains open.
