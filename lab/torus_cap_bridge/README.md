# Torus–Cap-Set Bridge & Pure-Kernel Lean 4 Proof of Pellegrino's Theorem (`r_3(F_3^4) = 20`)

**Author:** Alexander Stephen Donahue (`Independent Researcher, Spokane, WA, USA`; ORCID [`0009-0006-8168-9648`](https://orcid.org/0009-0006-8168-9648))  
**Status:** Preprint — not peer reviewed. Erdős Problem #142 remains **OPEN**.  
**Licenses:** Code and Lean formalization: `Apache-2.0`; Manuscripts and documentation: `CC-BY-4.0`.

## Main Machine-Checked Theorems (Lean 4.35.0, Zero Mathlib, Pure Kernel)

1. **`TorusCapBridge.reducible_iff_capSet`:** For EVERY dimension $d \in \mathbb{N}$ and EVERY subset $A \subseteq (\mathbb{Z}/3\mathbb{Z})^d$, $A$ is midpoint-reducible if and only if $A$ is a cap set (completely constructive, zero `Classical.choice`).
2. **`TorusCapBridge.cap3_le_9` & `cap3_unique_Q9`:** Every cap set in $\mathbb{F}_3^3$ has size $\le 9$, and every $9$-cap is $\mathrm{AGL}(3,3)$-equivalent to the canonical elliptic quadric $Q_9$.
3. **`TorusCapBridge.pellegrino_cap4_le_20`, `reducible4_le_20`, `pel20_is_reducible`:** Pure-kernel proof of Pellegrino's Theorem (1970): $M(3, 4) = r_3(\mathbb{F}_3^4) = 20$, with an explicit $20$-point witness.
4. **`TorusCapBridge.torus4_reducible_density`:** For EVERY integer $m \ge 1$ and EVERY midpoint-reducible subset $E \subseteq (\mathbb{Z}/(3m)\mathbb{Z})^4$, $81 |E| \le 20 (3m)^4$, certifying the 4D torus volume ceiling $v_4 \le 20/81 \approx 0.246914$.

## Independent Verification Commands

```powershell
# 1. Pure-kernel Lean 4.35.0 build, axiom audit, and fresh leanchecker
cd lean
lake build
lake env lean VerifyAxioms.lean
lake env leanchecker --fresh TorusCapBridge

# 2. Independent Python cross-check & negative controls
python verify_torus_cap_bridge.py --controls
```

## AI-Assistance Disclosure

Autonomous AI systems assisted with Lean 4 formal proof engineering and manuscript drafting under the sole author's supervision, mathematical review, and verification accountability.
