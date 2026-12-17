# Two volume bounds for the nine-step reflection-doubling tower

**15 December 2026 · computer-assisted · replay corrected 17 December 2026**

Alexander Stephen Donahue · Independent Researcher, Spokane, WA, USA · [ORCID](https://orcid.org/0009-0006-8168-9648)

[Paper](paper.pdf) · [TeX](paper.tex) · [Band comparison](Certificate.lean) · [Integer transfer](IntegerTransfer.lean) · [Primary calculation](verified.txt) · [Independent calculation](independent.txt)

## What the comparison establishes

For the five-strip construction in the paper, the middle ramp has width $43/32768$.
On the $32768 \times 128$ mesh, the two tests bound the growth rate of the untrimmed tower volumes by

$$
0.58050965917 \le \sup_{d\ge1} V_d(0)^{1/d} \le 0.58050965990.
$$

The lower endpoint exceeds the [earlier study's upper endpoint](../tower_envelope/README.md)
for the fixed parameters of [Danil Pokulevskii](https://github.com/555tery/quandle-orbit-series/tree/091d255a21a654eb91e83e3b72af43c7ea3cafca/behrend-constant-2505367)
by $44/10^{11}$. Both studies use [Deldor14's geometry](https://github.com/Deldor14/open-math-agents/tree/901dc30a656092214809e79071587d9303dc5f4b/research/erdos142-geometry-dossiers/two-state-window).
The earlier endpoint $0.58050965873$ belongs to the seven-step comparison.
The upper bounds apply to their respective operators only.

- **Verified computation.** Two implementations check 4,227,201 grid nodes and 514 bands. The minimum scaled lower and upper slacks are 313450399848 and 585465429190.
- **Proof-checked.** Lean checks the band arithmetic and comparison under the stated laws. The two `strictly_beats_pokulevskii_*` declarations compare endpoint numbers. The connection from the geometry to the operator hypotheses uses the paper and the numerical certificates.
- **Derived, conditional.** The lower rate gives the base-two threshold $2.50536707478$ and the natural-log threshold $2.08585491075$. The Lean conclusion `tower_4c_asymptotic_250536707478` requires `DiscreteTowerRealization`, $u\ge4$, $2^{u^2}\le N\le 2^{(u+1)^2}$ and the explicit size hypothesis `hM_thresh`. The classical benchmark uses a different embedding condition. Establishing the optimized discrete realization is a separate obligation. Erdős #142 remains open.

## Reproduce from a clean checkout

Run these commands here with Python 3.10+ and the toolchain in [lean-toolchain](lean-toolchain) installed via elan. The full replay needs a writable study directory and uses only the Python standard library.

```sh
python -B replay.py --check
python -B replay.py
```

The first command checks [17 tracked files](SHA256SUMS.txt) against Git bytes, allowing CRLF checkout conversion for text. It reconstructs the historical JSON from the Lean rows and checks its digest. This quick check alone does not recalculate the geometry.

The full command repeats the quick check, compiles both modules with warnings as errors, checks 27 axiom reports, regenerates the witness from the constant $10^{10}$ in nine integer steps and compares both checker outputs with the saved logs. It uses a fresh temporary directory each time. Existing local outputs are left untouched.

| Generated file | SHA-256 |
| --- | --- |
| `record_witness.bin` | `fab9ee77e4d573e609a192df8a5cd163abf9485d6402b02735f5df3334ef2d58` |
| `record_cert_data.json` | `2cb13e54209146ef933dac2c59c8a9bb1c3ece34984646c2a83e715a3ed642ce` |

The original checksum list mixed checkout-specific line endings with generated files. The corrected list covers tracked inputs only, excluding the list itself. The certificate, transfer proof, paper and recorded outputs are unchanged.
