# Statement Fidelity Audit (`torus_cap_bridge`)

**Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA; ORCID `0009-0006-8168-9648`)

1. **`reducible_iff_capSet`:** Matches literal mathematical equivalence between non-midpoint-reducible subsets of `F_3^d` (`∀ a b c ∈ S, a + b + c = 0 → a = b ∧ b = c` in characteristic 3) and 3-AP-free cap sets (`∀ x y z ∈ S, x + z = 2y → x = y ∧ y = z`), universally quantified over ALL dimensions `d` and ALL subsets `S : (Fin d → F3) → Prop` (no finite truncation, no empty-set vacuity).
2. **`pellegrino_cap4_le_20` & `pel20_is_reducible`:** Certifies BOTH the upper bound `cardFin K ≤ 20` for EVERY cap set `K : Fin 81 → Bool` in `F_3^4` AND an explicit 20-point cap set `pel20` with `cardFin pel20 = 20`, establishing exact equality `r_3(F_3^4) = M(3, 4) = 20`.
3. **`torus4_reducible_density`:** For EVERY `m ≥ 1` and EVERY reducible subset `E : Fin ((3*m)^4) → Bool` of the 4D torus `(Z/(3m)Z)^4`, proves `81 * cardFin E ≤ 20 * (3 * m) ^ 4` (`v_4 ≤ 20/81`) via exact coset decomposition into `m^4` disjoint copies of `F_3^4`.
4. **Trust base:** Zero Mathlib, zero `sorry`, zero `native_decide`, zero `bv_decide`, audited by `VerifyAxioms.lean` (`[propext, Classical.choice, Quot.sound]`) and `lake env leanchecker --fresh TorusCapBridge`.
