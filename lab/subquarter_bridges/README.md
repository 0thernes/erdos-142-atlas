# Subquarter Bridges: Erdős #160 (`s < 1/4`) & Collapse of the Adjacent-Length Ghost to `[3, 16]`

**15 December 2026 · standalone zero-Mathlib Lean 4.36.0 · Erdős #142 remains open.**

- **Author:** Alexander Stephen Donahue (`Independent Researcher, Spokane, Washington`, [ORCID 0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648))
- **Artifacts:** [Paper (`paper.pdf`)](paper.pdf) · [TeX (`paper.tex`)](paper.tex) · [`Erdos160Subquarter.lean`](Erdos160Subquarter.lean) · [`RankinK17Ghost16.lean`](RankinK17Ghost16.lean) · [`verify.py`](verify.py) · [Axiom logs](axioms_ghost16.txt)

## Summary of Machine-Checked Results

1. **Erdős #160 Unconditional Reduction & Subquarter Bridge (`Erdos160Subquarter.lean`):**
   - `erdos160_two_thirds`: For every valid $k$-coloring of $[0, N)$ in which every nonconstant 4-AP uses $\ge 3$ distinct colors, $\lfloor (2N+1)/3 \rfloor \le k \cdot r_3(\lfloor (2N+1)/3 \rfloor)$.
   - `erdos160_stretched_exp_lower` / `erdos160_subquarter_family`: Any subquarter 3-AP upper bound $s < 1/4$ immediately forces $k \ge 2^{L((2N+1)/3)/A}$, advancing the coloring exponent past `2/11` all the way up to `1/4`.
2. **Unconditional Rankin $k = 17$ Lower Bound & `[3, 16]` Ghost Collapse (`RankinK17Ghost16.lean`):**
   - `diff_mul` + `rankin_sphere_constant` + `digit_peel`: General all-degree discrete Leibniz rule, Rankin sphere-constant theorem for every degree $M \ge 0$, and general order-$r$ carry-free base-$q$ digit peeling.
   - `rankin17_asymptotic`: Unconditional 4-layer Rankin lower bound $N \le 2^{49u + 30} r_{17}(N)$ for every $u \ge 7$ and $2^{u^5} \le N \le 2^{(u+1)^5}$.
   - `not_large_L11_50_17`: Unconditional negation $\neg \mathrm{Large}(L_{11/50}, 17)$ at $L_{11/50}(n) = \lfloor (\log_2 n)^{11/50} \rfloor$.
   - `ghost_collapses_to_3_16`: Given $\mathrm{Large}(L_{11/50}, 3)$ (as supplied at $s = 11/50 < 1/4$), collapses the unnamed adjacent-length ghost from `[3, 64]` down to **`[3, 16]`**.
