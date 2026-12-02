# Exact Three-Term Cutoff Plateau at `D = 52..64` (`β₃(D) = 14/65`, Sharp Intercept `466`)

**Result (`computer-assisted` upper certificate + `proof-checked` Lean 4.35 soundness, lower witness, and sharpness).**
Closes the open three-term cutoff target `CutoffDensity.Triple52` (`P5 Q3` and `Q2`):

$$\beta_3(D) = \frac{14}{65} \qquad \text{for all } 52 \le D \le 64,$$

with sharp universal finite inequality

$$65\,f_{3,D}(n) \le 14n + 466 \qquad (\forall n \ge 0,\ \forall D \ge 52),$$

strict drop $\beta_3(51) - \beta_3(52) = \frac{3}{13} - \frac{14}{65} = \frac{1}{65}$, and zero Roth escape throughout $52 \le D \le 64$.

## Mathematical Method: `(D-recent, D-blocked)` 3-AP Compression + Block Checkpointing

Full positive-prefix DP for 3-APs at $D = 52$ stores $2D = 104$ occupancy bits and reached `16,132,384` states merely at the weaker slope $11/48$. Splitting the history into:

- `recent`: the last $D = 52$ occupancy bits (ages $0 \dots 51$), and
- `blocked`: the next $D = 52$ pending-endpoint bits (offsets $+1 \dots +52$ ahead of the current site that would complete a 3-AP of step $\le 52$),

gives an **exact** state compression fitting in a single `u128` (`52 + 52 = 104` bits) with bit-shift transition:

```
new_blocked = (blocked >> g) | ((recent << (g - 1)) & mask_D)
new_recent  = ((recent << g) | 1) & mask_D
```

Soundness of this compression (`step_compress3`), independent raw-coordinate reader equivalence (`reader_at_checkpoint3`, `reader_step3`), and block-checkpoint induction (`affine_of_blocks3`) are kernel-proved in [`lean/Cutoff52Plateau.lean`](../../lean/Cutoff52Plateau.lean).

## Dual Independent Verification & Deposited Certificate

| Artifact / Check | Value |
|---|---|
| Format | Canonical sorted `AP3BLOCK` (`36 + 20 * 236,797 = 4,735,976` bytes raw) |
| Compressed certificate | [`cert_k3_d52_14_65.ap3.xz`](cert_k3_d52_14_65.ap3.xz) (`1,356,392` bytes) |
| Raw `.ap3` SHA-256 | `3e2bff5c343c30088b72097895d2beb115ecd0c1a481f950c6282e645bab1340` |
| Compressed `.ap3.xz` SHA-256 | `9de59eb4282eab9fb1d045a31b8f3aa8e3212d6fe69bcc9c7c16b1af4c4fc478` |
| Parameters | `D = 52`, `p = 14`, `q = 65`, `first = 25`, `block = 6`, `cap = 466` |
| Rust generator + self-check (`gen_cutoff52.rs`) | `checkpoints=236797`, `rounds=4`, `gen_visits=208816389`, `ver_visits=208816379`, `ver_leaves=288414`, `max=466`, `2.13s` |
| Independent Go raw-coordinate checker (`verify_cutoff52.go`) | `VERIFIED D=52 p=14 q=65 max=466 checkpoints=236797 checked=208813335 leaves=288414`, `8.69s` |
| ISO C++20 mirror (Linux/CI) | [`verify_cutoff52.cpp`](verify_cutoff52.cpp) |
| Lower witness (kernel-checked in Lean) | Period-65 `{0,1,7,8,17,18,21,22,31,32,38,39,51,53}` (14/65, admissible through `D = 64`, fails at `D = 65, n = 131`) |
| Sharpness witness (kernel-checked in Lean) | 41-site 3-AP-free word `11011000011011000000000000011011000011011` (`weight = 16`, $65 \cdot 16 - 14 \cdot 41 = 466$) |

## Reproduction

```bash
# Decompress certificate
python3 -c "import lzma, pathlib; pathlib.Path('cert.ap3').write_bytes(lzma.decompress(pathlib.Path('cert_k3_d52_14_65.ap3.xz').read_bytes()))"

# Independent Go raw-coordinate verifier (tracks full 2D = 104-bit history)
go run verify_cutoff52.go cert.ap3

# Independent ISO C++20 verifier (Linux/macOS)
g++ -std=c++20 -O3 -pthread verify_cutoff52.cpp -o verify_cutoff52 && ./verify_cutoff52 cert.ap3 16

# Regenerate certificate from scratch in Rust
rustc -C opt-level=3 gen_cutoff52.rs -o gen_cutoff52 && ./gen_cutoff52 52 14 65 25 6 regen.ap3 16
```
