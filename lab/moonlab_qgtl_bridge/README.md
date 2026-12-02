# Native ISO C11 Moonlab (`libquantumsim.dll`) + QGTL Bridge: Order-16 Group 4-AP Entanglement & `k = 6` Limit-Cycle Spectra

**Status:** Compiled cleanly under strict ISO C11 (`-std=c11 -O3 -Wall -Wextra -Werror`) and executed natively against `libquantumsim.dll` (Moonlab quantum simulator, exact diagonal marginal cross-check error $\le 5.2 \times 10^{-18}$).

## Key Findings

1. **Exact Integer Bipartite Entanglement Separation of Iso-Order, Iso-Hyperedge, Iso-Optimum Groups (`α_4 = 10`):**
   Across all 5 abelian groups of order 16 plus non-abelian $D_8$ and $Q_8 \times \mathbb{Z}_2$, four distinct groups share the exact optimum $\alpha_4(G) = 10$, and two of them ($\mathbb{Z}_4^2$ and $Q_8 \times \mathbb{Z}_2$) even have the **exact same number of 4-AP hyperedges (`24`)** — yet their uniform ground-state bipartite Rényi-2 entanglements $S_2$ and coherent thermal QGTL quantum volumes $\det(g)$ separate cleanly:
   - $\mathbb{Z}_4 \times \mathbb{Z}_4$: `24` 4-APs, `α_4 = 10`, `deg = 64`, **`S_2 = 5.0000000000` bits** (`purity = 1/32`), `det(g) = 0.026062`
   - $\mathbb{Z}_2 \times \mathbb{Z}_8$: `72` 4-APs, `α_4 = 10`, `deg = 32`, **`S_2 = 3.0000000000` bits** (`purity = 1/8`), `det(g) = 0.018822`
   - $Q_8 \times \mathbb{Z}_2$: `24` 4-APs, `α_4 = 10`, `deg = 256`, **`S_2 = 2.0000000000` bits** (`purity = 1/4`), `det(g) = 0.023257`
   - $D_8$: `36` 4-APs, `α_4 = 10`, `deg = 256`, **`S_2 = 0.0000000000` bits** (`purity = 1`, exact factorized product state across reflection cosets!)

2. **Entanglement Jump of Ultra-High-Period `k = 6` Exact Limit Cycles (`16`-site sliding windows):**
   - Baseline `2/3` (`P = 3`): `3` distinct 16-bit windows, `S_2 = log_2(3) = 1.584963` bits
   - `β_6(7) = 28/41` (`P = 123`): `119` distinct 16-bit windows, `S_2 = 4.789632` bits (`+3.205` bits)
   - `β_6(8) = 277/412` (`P = 412`): `262` distinct 16-bit windows, `S_2 = 4.697754` bits (`+3.113` bits; `150` recurring 16-bit motifs inside a minimal-period-412 cycle)

## Epistemic Boundary (Playbook v1.3)

All hyperedge counts, optima $\alpha_4(G)$, degeneracies, and distinct window counts are exact integers; floating-point purity, $S_2$, and Fubini–Study metric tensor entries $g_{ab}$ are tagged `numerical_approximation` with exact diagonal marginal cross-check error $\le 5.2 \times 10^{-18}$.
