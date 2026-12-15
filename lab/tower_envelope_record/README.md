# Behrend Constant `4c` Record: Strict Separation Above Pokulevskii's Operator Ceiling

**15 December 2026 · computer-assisted · Erdős #142 remains open.**

- **Author:** Alexander Stephen Donahue (`Independent Researcher, Spokane, Washington`, [ORCID 0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648))
- **Artifacts:** [Paper (`paper.pdf`)](paper.pdf) · [TeX (`paper.tex`)](paper.tex) · [Standalone Lean 4.35.0 (`Certificate.lean`)](Certificate.lean) · [Integer Transfer & 45-Step Log Cert (`IntegerTransfer.lean`)](IntegerTransfer.lean) · [Axiom audit (`axioms.txt`)](axioms.txt) · [Primary replay (`verified.txt`)](verified.txt) · [Independent replay (`independent.txt`)](independent.txt)

## Main Result

Retaining the exact five-strip bilinear reflection-doubling geometry of Deldor14 / Pokulevskii on the $32768 \times 128$ mesh, tightening the middle ramp from $1/256$ to $43/32768$ and jointly optimizing the seven rational operator parameters gives a new operator $T_{\mathrm{rec}}$ with certified two-sided spectral bracket

$$
0.58050965873 \;<\; \mathbf{0.58050965917} \;\le\; \sup_{d \ge 1} V_d(0)^{1/d} \;\le\; \mathbf{0.58050965990}.
$$

- **Strict separation above Pokulevskii's entire certified operator ceiling (`0.58050965873`):** $+4.4 \times 10^{-10}$ (proved inside Lean via `BandComparison.strictly_beats_pokulevskii_ceiling` and `BandComparison.strictly_beats_pokulevskii_rate`).
- **New Behrend `4c` constant bound (under the standard reflection-doubling integer transfer):**
  - Base-2 convention: $C_{4c} < \mathbf{2.50536707478}$ (beats Pokulevskii's `2.5053671906` and our earlier two-sided bound `2.50536707966`).
  - Natural-log convention: $\sqrt{8 \ln(1/\lambda_-)} < \mathbf{2.08585491075}$.
- **Deterministic pinned witness SHA-256 (9 pure-integer steps from `10^10`):**
  `fab9ee77e4d573e609a192df8a5cd163abf9485d6402b02735f5df3334ef2d58`

## Offline Replay (Python 3.10+ & Lean 4.35.0)

```sh
lean -s65536 -j1 -DwarningAsError=true Certificate.lean
python -B generate.py
python -B verify.py record_witness.bin
python -I -B independent_dual.py record_witness.bin Certificate.lean
```
