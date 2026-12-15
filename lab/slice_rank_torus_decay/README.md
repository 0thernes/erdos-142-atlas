# Zero-Mathlib Pure-Kernel Ellenberg–Gijswijt Slice-Rank Theorem & All-$d$, All-$m$ Midpoint-Reducible Torus Volume Decay

**Author:** Alexander Stephen Donahue (`Independent Researcher, Spokane, Washington, USA`; ORCID [`0009-0006-8168-9648`](https://orcid.org/0009-0006-8168-9648))  
**Status:** Preprint — not peer reviewed. Erdős Problem #142 remains **OPEN**.  
**Licenses:** Code & Lean 4 formalization: `Apache-2.0`; Manuscripts & documentation: `CC-BY-4.0`.

## Main Machine-Checked Theorems (`SliceRankTorusDecay.lean`, Lean 4.35.0, Zero Mathlib)

1. **`SliceRankTorusDecay.exists_orth_with_support_ge` & `slice_rank_diag`:** Constructive pivoted-basis linear-algebra engine over $\mathbb{F}_3$ proving Tao's diagonal-tensor slice-rank theorem $|xs| \le R_1 + R_2 + R_3$ without Mathlib.
2. **`SliceRankTorusDecay.ellenberg_gijswijt_exact` & `ellenberg_gijswijt_exp`:** Proves the Ellenberg–Gijswijt (2017) cap-set theorem $|A| \le 3 M(d)$ and exact cleared-denominator exponential bound $10^{18d} |A|^3 \le 27 \cdot 2755105^{3d}$ (i.e. $|A| \le 3 \cdot 2.755105^d$) for **every** $d \in \mathbb{N}$.
3. **`SliceRankTorusDecay.reducible_iff_capSet`:** Constructive (only `[Quot.sound]`) all-dimension equivalence between midpoint-reducible sets and cap sets in $(\mathbb{Z}/3\mathbb{Z})^d$.
4. **`SliceRankTorusDecay.torus_reducible_exp_decay_all_d`:** For **every** dimension $d \in \mathbb{N}$, **every** grid resolution $m \ge 1$, and **every** midpoint-reducible subset $E \subseteq (\mathbb{Z}/3m\mathbb{Z})^d$,
   $$1000000^{3d}\, |E|^3 \le 27 \cdot 918369^{3d}\, (3m)^{3d} \qquad \Longleftrightarrow \qquad \frac{|E|}{(3m)^d} \le 3 \cdot (0.918369)^d.$$

## Independent Verification Commands

```powershell
lake build SliceRankTorusDecay VerifyAxioms
lake env lean VerifyAxioms.lean
lake env leanchecker --fresh SliceRankTorusDecay
python -B verify_slice_rank_torus.py --controls
tectonic paper.tex
```

## AI-Assistance Disclosure

Autonomous AI systems assisted with Lean 4 formal proof engineering, verification scripting, and manuscript drafting under the sole author's supervision, mathematical review, and verification accountability.
