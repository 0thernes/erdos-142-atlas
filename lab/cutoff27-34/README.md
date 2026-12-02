# Exact Four-Term Cutoff Plateau at `D = 27..34` (`β₄(D) = 2/5`, Sharp Intercept `32`)

**Result (`computer-assisted` upper certificate + `proof-checked` Lean 4.35 soundness, lower witness, and sharpness).**
Closes the open four-term cutoff target at $D = 27$ (`P5 Q4a`):

$$\beta_4(D) = \frac{2}{5} \qquad \text{for all } 27 \le D \le 34,$$

with sharp universal finite inequality

$$5\,f_{4,D}(n) \le 2n + 32 \qquad (\forall n \ge 0,\ \forall D \ge 27),$$

strict drop $\beta_4(26) - \beta_4(27) = \frac{11}{27} - \frac{2}{5} = \frac{1}{135}$, resolving the previously open $[2/5, 11/27]$ bracket across all eight cutoffs $27 \le D \le 34$.

## Dual Independent Verification & Deposited Certificate

The certificate uses the exact canonical `AP4BLOCK` binary format formalized in `lab/cutoff22-future/Compression.lean` (`Cutoff22Compression.affine_of_blocks`) and linked to the already-kernel-checked period-35 witness (`lean/Cutoff27Period35.lean`) and 34-site sharpness witness (`CertificateGap.cutoff22Witness34`, $5 \cdot 20 - 2 \cdot 34 = 32$) inside [`lean/Cutoff27Plateau.lean`](../../lean/Cutoff27Plateau.lean).

| Artifact / Check | Value |
|---|---|
| Format | Canonical sorted `AP4BLOCK` (`36 + 16 * 12,892 = 206,308` bytes raw) |
| Compressed certificate | [`cert_k4_d27_2_5.ap4.xz`](cert_k4_d27_2_5.ap4.xz) (`62,172` bytes — 60.7 KB) |
| Raw `.ap4` SHA-256 | `03e42a58545a212d6de631748bddce54c175d4f18a4ad6199eb429bef75baaa7` |
| Compressed `.ap4.xz` SHA-256 | `e35e346815a29b75a65e98b1ab707b869c8083f34d4411ca3ccce7ba9bf38fe1` |
| Parameters | `D = 27`, `p = 2`, `q = 5`, `first = 72`, `block = 13`, `cap = 32` |
| Rust generator + self-check (`gen_cutoff27.rs`) | `checkpoints=12892`, `rounds=18`, `gen_visits=2364977587`, `ver_visits=2364977587`, `ver_leaves=22498`, `max=32`, `13.91s` |
| Independent Go raw-coordinate checker (`verify_cutoff27.go`) | `VERIFIED D=27 p=2 q=5 max=32 checkpoints=12892 checked=2364977034 leaves=22498`, `107.86s` |
| ISO C++20 mirror (Linux/CI) | [`verify_cutoff27.cpp`](verify_cutoff27.cpp) |
| Native Lean 4.35 checker | [`ReplayBlocks27.lean`](ReplayBlocks27.lean) |
| Lower witness (kernel-checked in Lean) | `Cutoff27Period35` (`{0,1,2,4,5,7,9,12,14,20,22,26,29,30}` mod 35, 14/35 = 2/5, admissible through `D = 34`, fails at `D = 35, n = 106`) |
| Sharpness witness (kernel-checked in Lean) | `CertificateGap.cutoff22Witness34` (`n = 34, weight = 20`, $5 \cdot 20 - 2 \cdot 34 = 32$) |

## Reproduction

```bash
# Decompress certificate
python3 -c "import lzma, pathlib; pathlib.Path('cert.ap4').write_bytes(lzma.decompress(pathlib.Path('cert_k4_d27_2_5.ap4.xz').read_bytes()))"

# Independent Go raw-coordinate verifier (tracks full 3D = 81-bit history)
go run verify_cutoff27.go cert.ap4

# Independent ISO C++20 verifier (Linux/macOS)
g++ -std=c++20 -O3 -pthread verify_cutoff27.cpp -o verify_cutoff27 && ./verify_cutoff27 cert.ap4 16

# Regenerate certificate from scratch in Rust
rustc -C opt-level=3 gen_cutoff27.rs -o gen_cutoff27 && ./gen_cutoff27 27 2 5 72 13 regen.ap4 16
```
