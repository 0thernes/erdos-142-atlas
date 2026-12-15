# Exact-Integer Rényi-2 Entanglement Splitting of 4-AP Extremizers (`lab/renyi2_entanglement_groups/`)

**Alexander Stephen Donahue** · Independent Researcher, Spokane, Washington · [ORCID 0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648) · [0thernes](https://github.com/0thernes)

[Paper (PDF)](paper.pdf) · [LaTeX](paper.tex) · [Lean 4 proof](Renyi2EntanglementGroups.lean) · [Axiom audit](axioms.txt) · [Python verifier](verify.py) · [Checksums](SHA256SUMS.txt)

*Not peer reviewed. The asymptotic formula sought in Erdős Problem #142 remains open.*

## Summary (Playbook #39 / Anomaly #32)

Resolves the exact algebraic mechanism behind exact-integer Rényi-2 quantum entanglement splitting ($5, 3, 2, 0$ bits) across iso-order ($16$), iso-$\alpha_4$ ($10$), and iso-hyperedge ($24$) groups:

1. **Universal Equal-Rectangle Purity Law (`equal_rectangles_exact_renyi2`):** Whenever a finite bipartite incidence relation decomposes into $K$ pairwise right-disjoint complete bipartite rectangles $L_i \times R_i$ of equal cardinality $c = |L_i|\,|R_i|$, the Gram-squared purity trace satisfies $K \cdot \mathrm{Tr}((M M^T)^2) = |E|^2$, yielding exact purity $\mathrm{Tr}(\rho_L^2) = 1/K$ and exact integer Rényi-2 entropy $S_2 = b$ bits whenever $K = 2^b$.
2. **Pure-Kernel Exhaustive Order-16 Classification (`Renyi2EntanglementGroups.lean`, zero `sorry`, zero `native_decide`):**
   - $\mathbb{Z}_4 \times \mathbb{Z}_4$ (half-range): $24$ edges, $\alpha_4 = 10$, $|\mathcal{E}_4| = 64$, $\mathrm{Tr}(\rho^2) = 1/32$ ($S_2 = 5$ bits).
   - $\mathbb{Z}_4 \times \mathbb{Z}_4$ ($H = 2\mathbb{Z}_4 \times \mathbb{Z}_4$): $24$ edges, $\alpha_4 = 10$, $|\mathcal{E}_4| = 64$, $\mathrm{Tr}(\rho^2) = 1/8$ ($S_2 = 3$ bits).
   - $\mathbb{Z}_2 \times \mathbb{Z}_8$ ($H = \{0\} \times \mathbb{Z}_8$) & non-abelian modular twin $M_{16}$ ($H = \langle r \rangle$): $72$ edges, $\alpha_4 = 10$, $|\mathcal{E}_4| = 32$, $\mathrm{Tr}(\rho^2) = 1/8$ ($S_2 = 3$ bits).
   - $Q_8 \times \mathbb{Z}_2$ ($H = Q_8 \times \{0\}$): $24$ edges (iso-hyperedge with $\mathbb{Z}_4^2$), $\alpha_4 = 10$, $|\mathcal{E}_4| = 256$, $\mathrm{Tr}(\rho^2) = 1/4$ ($S_2 = 2$ bits).
   - $D_8$ (order $16$, $H = \langle r \rangle$): $36$ edges, $\alpha_4 = 10$, $|\mathcal{E}_4| = 256$, $\mathrm{Tr}(\rho^2) = 1$ ($S_2 = 0$ bits, exact product state).
3. **Sharp Non-Integer Obstructions:** A non-subgroup bipartition of $Q_8 \times \mathbb{Z}_2$ yields $\mathrm{Tr}(\rho^2) = 5/512$ (`renyi2_nonsub_not_integer`: $\forall k, 640 \cdot 2^k \neq 65536$), and in `verify.py` the quasidihedral group $QD_{16}$ yields $\mathrm{Tr}(\rho_{\langle r \rangle}^2) = 145/578$ ($S_2 \approx 1.995017 \notin \mathbb{Z}$) even across its canonical index-$2$ cyclic subgroup.

## Reproduction

```bash
lean +leanprover/lean4:v4.36.0 -DwarningAsError=true Renyi2EntanglementGroups.lean
python3 -B verify.py
tectonic paper.tex
```
