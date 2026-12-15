# Limitations and Honest Verification Boundaries

1. **Scope Relative to Erdős Problem #142:**
   This repository proves unconditional lower bounds (integrality gaps) against the Lasserre / Sum-of-Squares (SoS) semidefinite hierarchy for 3-AP and cap-set independent-set relaxations. It does **not** prove new upper bounds on $r_k(N)$ or resolve Erdős Problem #142.
2. **Explicit Constant Sharpness:**
   The closed-form rational pseudo-density $c_r = \frac{3}{4} p_r = \frac{3}{16 C_r^2}$ (obeying $\log(1/c_r) \le 84 r \log(2r)$) is intentionally elementary and conservative to allow completely unconditional, machine-checked verification across all orders $r \ge 1$. Sharpening the constant $84$ is possible but outside the scope of this release.
3. **Hypergraph Degree for $k$-APs ($k \ge 4$):**
   Theorem `unconditional_lasserre_interval` zeroes all $k$-AP-containing sets ($k \ge 3$) because every nontrivial $k$-AP contains a nontrivial 3-AP, and therefore proves a linear-in-$N$ Lasserre pseudo-expectation for $k$-AP-free sets at every order $r \ge 1$. Dedicated $k$-AP edge localizing inequalities (for $k \ge 4$) are not formalized here; Theorem `unconditional_lasserre_localizing` formalizes all singleton and 3-AP edge localizing inequalities.
4. **Classical Axioms:**
   Because the construction uses Mathlib's `ℝ`, `ℂ`, `Complex.exp`, and `ZMod q` Fourier characters, the `#print axioms` audit uses the three standard Lean 4 axioms `[propext, Classical.choice, Quot.sound]`, with zero `sorryAx`, zero custom axioms, and zero `Lean.ofReduceBool` (`native_decide`).
5. **Publication Status:**
   This is an independent open-science preprint and machine-checked Lean 4 release; it has not undergone journal peer review and no external DOI is fabricated.
