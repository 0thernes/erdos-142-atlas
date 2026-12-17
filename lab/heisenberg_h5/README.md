# Exact Four-Term Maximum in `H₅` and `AG(3, 5)`: `α₄(H₅) = m₃(AG(3, 5)) = 42`

**Result (`computer-assisted` dual-language exhaustion + `proof-checked` Lean 4.35 bijection, witness, and 155-plane double counting).**
Closes open problem `P5 Q13` (and the Edel–Landjev 2010 §4.1 affine 0-plane question for $(43,3)$-caps and $(44,3)$-caps in $\mathrm{PG}(3,5)$):

$$\alpha_4(H_5) = m_3(\mathrm{AG}(3, 5)) = 42.$$

In particular, **no $(43,3)$-cap or $(44,3)$-cap in $\mathrm{PG}(3, 5)$ admits an empty projective plane (0-plane)**, completing the affine maximum of the 5-element Heisenberg right-progression model independently of Edel–Landjev Theorem 8!

[Why eleven points per plane suffice](plane_bound/README.md) · [Lean incidence proof](plane_bound/PlaneCeiling.lean) · [Two-page note](plane_bound/PlaneCeiling.pdf). The four-point line exclusions imply the planar upper bound, including after fixed-variable simplification. The three-dimensional search remains a separate step.

## Complete Self-Contained Proof Architecture

1. **Odd-modulus bijection (`lean/HeisenbergH5.lean` — `proof-checked`):**
   `T(x, y, z) = (x, y, z - 3xy) mod 5` carries 4-term distinct right progressions in $H(\mathbb{Z}/5\mathbb{Z})$ bijectively to 4-point subsets of affine lines in $\mathrm{AG}(3, 5)$ (`HeisenbergH5.h5_iff_ag35`, `card_pullback`).
2. **Lower bound `≥ 42` (`lean/HeisenbergH5.lean` + `verify_h5_witness.py` — `proof-checked`):**
   Explicit 42-point cap with horizontal `z`-slice masks `(106197, 112071, 16985808, 131076, 1215250)` (weights `11 + 11 + 8 + 2 + 10 = 42`), kernel-verified in both $\mathrm{AG}(3, 5)$ (`witnessAG42_is_3cap`) and $H_5$ (`witnessH5_42_valid`).
3. **155-plane double-counting theorem (`lean/HeisenbergH5.lean` — `proof-checked`, eliminates Edel–Landjev Theorem 8 dependence!):**
   `HeisenbergH5.cap43_has_plane_ge_10` proves that every 43-point subset $S \subseteq \mathrm{AG}(3, 5)$ intersects at least one of the 155 affine planes in $\ge 10$ points: if every plane had $X_P \le 9$, then every parallel class would force $X_P \ge 43 - 4 \cdot 9 = 7$, yielding $(X_P - 7)(X_P - 9) \le 0$ for all 155 planes, contradicting the exact incidence identity
   $$\sum_{P=1}^{155} (X_P - 7)(X_P - 9) = 6 \cdot 43 \cdot 42 - 15 \cdot 31 \cdot 43 + 63 \cdot 155 = 10836 - 19995 + 9765 = +606 > 0.$$
4. **Dual-language exhaustive 11-plane elimination (`h5_exact.rs` + independent `verify_h5_11plane.go`):**
   Fixes $z = 0$ to each of the 2 $\mathrm{AGL}(2, 5)$ orbits of 11-caps (`106197`, $|\mathrm{stab}| = 2$, size 6,000; `110485`, $|\mathrm{stab}| = 4$, size 3,000), canonicalizes $z = 1$ under all 25 shears plus $\mathrm{stab}(z=0)$, assumes $w_1 = \max(w_1, w_2, w_3, w_4)$ via $z \mapsto c z$ ($c \in \mathbb{F}_5^\times$), and runs exact oblique-line bitboard branch-and-bound over $(z=2, z=3, z=4)$.
   - **Positive control (`target = 42`):** Both Rust (`0.17s`) and Go (`0.08s`) immediately recover the valid 42-cap `(106197, 112071, 16985808, 131076, 1215250)`.
   - **`target = 44`:** Complete UNSAT across **12,786** canonical `(z=0, z=1)` pairs — Rust (`16.53s`) and Go (`24.00s`) agree to the **exact node count `5,862,973,174`**.
   - **`target = 43` (11-plane):** Complete UNSAT across **25,538** canonical `(z=0, z=1)` pairs — Rust (`90.81s`) and Go (`64.57s`) agree to the **exact node count `15,170,311,634`**.
   (Note: paired with Edel–Landjev 2010 *Des. Codes Cryptogr.* 56, Theorem 8 — every $(k,3)$-cap in $\mathrm{PG}(3,5)$ with $k \ge 41$ has an 11-plane — the dual-verified 11-plane exhaustion already closes $\alpha_4(H_5) = 42$!)
5. **Self-contained 10-plane elimination (`h5_exact.rs no11 43`):**
   Exhausts ALL 12 $\mathrm{AGL}(2, 5)$ orbits of 10-caps (`40182, 40302, 40310, 40314, 40316, 40374, 40391, 101814, 103790, 106100, 106193, 110484`, totaling all 96,600 10-caps verified by `verify_h5_witness.py`) for `target = 43` with $w_0 = 10, w_1 \in \{9, 10\}$: complete UNSAT across **128,978,013,388 nodes** in **913.75s**, removing even the external Edel–Landjev Theorem 8 dependence!

## Reproduction

```bash
# 1. Python exact check: witness42, H_5 bijection, 155-plane +606 identity, AGL(2,5) orbits
python3 -B verify_h5_witness.py

# 2. Independent Go verifier: positive control (42), 11-plane UNSAT (44 & 43)
go run verify_h5_11plane.go 42
go run verify_h5_11plane.go 44
go run verify_h5_11plane.go 43

# 3. Rust full self-contained verifier (11-plane + 10-plane no11 mode)
rustc -C opt-level=3 h5_exact.rs -o h5_exact
./h5_exact 11 44 16
./h5_exact 11 43 16
./h5_exact no11 43 16
```
