# Non-Abelian Progression-Free Infinite Families & Complete Order-16 / Order-32 Atlases

This directory contains the exact solvers, certificate generators, and independent Safe Rust / Zig 0.17.0 / C verifiers behind the non-abelian progression-free theorems and complete group censuses at orders 16 and 32.

## Certified results (`v0.16.0`)

- **Infinite non-abelian laws (`lean/NonAbelianInfiniteAP4.lean`, `[propext, Quot.sound]` only):**
  - Dihedral groups: $\alpha_4(D_{2n}) = 2\,\alpha_4(\mathbb{Z}_n)$ for every $n \ge 1$ (giving $\alpha_4(D_{64}) = 26$).
  - Generalized quaternion groups: $\alpha_4(Q_{4n}) = \alpha_4(\mathbb{Z}_{2n}) + \alpha_4^{\mathrm{anti}}(\mathbb{Z}_{2n})$ for every $n \ge 2$ (giving $\alpha_4(Q_{64}) = 24$).
- **Infinite extraspecial 2-group escape (`lean/Extraspecial3APEscape.lean`):**
  - $\alpha_3(E_d^\pm),\,\alpha_4(E_d^\pm) \ge |E_d^\pm|/2$ for every $d \ge 1$, plus the Order-16 sign-flip separation.
- **Complete Order-16 Atlas (`lean/NonAbelianOrder16Atlas.lean`, `verify_nonabelian.rs`):**
  - All 14 isomorphism classes of order 16, all 91 pairwise non-isomorphisms, and all 42 exact $(k=3,4,5)$ maxima verified in Lean 4.35.0 and Safe Rust (`ALL 14 GROUPS, 91 NON-ISOS, AND 42 EXACT VALUES PASSED!`).
- **Complete Order-32 Atlas (`lean/NonAbelianOrder32Splitting.lean`, `verify_order32.zig`):**
  - All 51 isomorphism classes of order 32, 102 witnesses, and 7 LRAT proofs verified in Lean 4.35.0 and Zig 0.17.0 (`ALL 51 ORDER-32 GROUPS, 102 WITNESSES, AND 7 LRAT PROOFS PASSED!`, live tamper rejected).
  - Highlights: $Q_{32}$ strictly beats every abelian group of order 32 on 3-APs ($\alpha_3(Q_{32}) = 8 < 9 \le \alpha_3(A)$); $2.0\times$ quadruple 3-AP splitting ($8 < 10 < 12 < 16$); bidirectional 4-AP splitting; Pauli extraspecial $2_-^{1+4}$ gives $18 < 20$.

## Reproduction

- Safe Rust (order 16): `rustc -O verify_nonabelian.rs -o verify_nonabelian && ./verify_nonabelian`
- Zig 0.17.0 (order 32): `zig build-exe -O ReleaseSafe verify_order32.zig && ./verify_order32`
- Lean 4.35.0: `cd ../../lean && lake build NonAbelianInfiniteAP4 Extraspecial3APEscape NonAbelianOrder16Atlas NonAbelianOrder32Splitting`
