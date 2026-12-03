import Order64Abelian
import Order64AbelianExt

/-!
# Exact Infinite Non-Abelian 4-AP-Free Group Classifications: Dihedral `D_{2n}` and Generalized Quaternion `Q_{4n}`

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Zero-Mathlib, zero-`sorry`, zero-`admit`, zero-`native_decide`, strictly constructive
(`[propext, Quot.sound]`) Lean 4.35.0 formalization resolving **two complete infinite families**
of non-Abelian groups for 4-distinct-term right progressions `{a, a*g, a*g^2, a*g^3}`, together
with exact closures of two new Order-64 non-Abelian groups (`D_64 = 26` and `Q_64 = 24`):

## Theorem 1 (`dihedral_ap4_exact_all_n`): Complete Infinite Dihedral Classification
For EVERY `n ≥ 1`, let `D_{2n} = ⟨r, s | r^n = s^2 = 1, s r s = r⁻¹⟩` (`|D_{2n}| = 2n`).
Every element outside `⟨r⟩` has order 2 and cannot generate a 4-distinct-term progression, so:
```
α_4(D_{2n}) = 2 * α_4(ℤ_n)     for ALL n ≥ 1.
```
Exact corollaries:
- `exact_D8  : (dihedralGroup 4  _).ExactMax 6`
- `exact_D16 : (dihedralGroup 8  _).ExactMax 10`
- `exact_D32 : (dihedralGroup 16 _).ExactMax 16`
- `exact_D64 : (dihedralGroup 32 _).ExactMax 26`  (Order-64 non-Abelian, zero search!)

## Theorem 2 (`quaternion_ap4_exact_all_n`): Complete Infinite Generalized Quaternion Classification
For EVERY `n ≥ 2`, let `Q_{4n} = ⟨r, s | r^{2n} = 1, s^2 = r^n, s r s⁻¹ = r⁻¹⟩` (`|Q_{4n}| = 4n`).
Every element `g = s r^j` outside `⟨r⟩ ≅ ℤ_{2n}` has order 4 with `g^2 = r^n` (unique central
involution), so the cross-coset 4-APs are **precisely** the unions `{x, x r^n, y, y r^n}` of an
antipodal pair in `⟨r⟩` and an antipodal pair in `s⟨r⟩`. Defining `α_4^anti(ℤ_{2n})` as the maximum
size of a 4-AP-free subset of `ℤ_{2n}` containing no antipodal pair `{x, x + n}`, we prove:
```
α_4(Q_{4n}) = α_4(ℤ_{2n}) + α_4^anti(ℤ_{2n})     for ALL n ≥ 2.
```
Exact kernel-checked corollaries (including Order-64 non-Abelian `Q_64` via the 3-orbit `AGL(1, ℤ_16)`
parity decomposition closing `α_4^anti(ℤ_32) = 11`):
- `exact_Q8  : (quaternionGroup 2  _).ExactMax 5`   (`3 + 2`)
- `exact_Q16 : (quaternionGroup 4  _).ExactMax 8`   (`5 + 3`)
- `exact_Q32 : (quaternionGroup 8  _).ExactMax 14`  (`8 + 6`)
- `exact_Q64 : (quaternionGroup 16 _).ExactMax 24`  (`13 + 11`, Order-64 non-Abelian!)
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace NonAbelianInfiniteAP4

open Order64Abelian
open Order64AbelianExt

/-! ## Section 1. Modular Arithmetic & List Helpers -/

private theorem nodup_filter_local {α : Type} (p : α → Bool) {L : List α} (h : L.Nodup) :
    (L.filter p).Nodup := by
  induction L with
  | nil => exact List.nodup_nil
  | cons a as ih =>
    have ha := (List.nodup_cons.mp h).1
    have has := (List.nodup_cons.mp h).2
    simp only [List.filter_cons]
    cases p a with
    | false => exact ih has
    | true =>
      refine List.nodup_cons.mpr ⟨?_, ih has⟩
      intro hm
      exact ha (List.mem_filter.mp hm).1

private theorem mod_add_cancel {x y d m : Nat} (hx : x < m) (hy : y < m)
    (h : (x + d) % m = (y + d) % m) : x = y := by
  have hx1 := Nat.div_add_mod (x + d) m
  have hy1 := Nat.div_add_mod (y + d) m
  have hq : m * ((x + d) / m) + y = m * ((y + d) / m) + x := by omega
  by_cases hlt : (x + d) / m < (y + d) / m
  · have hstep : m * ((x + d) / m + 1) ≤ m * ((y + d) / m) := Nat.mul_le_mul_left m hlt
    rw [Nat.mul_add, Nat.mul_one] at hstep
    omega
  · by_cases hgt : (y + d) / m < (x + d) / m
    · have hstep : m * ((y + d) / m + 1) ≤ m * ((x + d) / m) := Nat.mul_le_mul_left m hgt
      rw [Nat.mul_add, Nat.mul_one] at hstep
      omega
    · have heq : (x + d) / m = (y + d) / m := by omega
      rw [heq] at hq
      omega

private theorem mod_add_two_sub {a b c m : Nat} (ha : a < m) (hb : b < m) :
    (c + (m - b) + (m - a) + (a + b)) % m = c % m := by
  have h : c + (m - b) + (m - a) + (a + b) = c + m + m := by omega
  rw [h, Nat.add_mod_right, Nat.add_mod_right]

private theorem mod_sub_sub_eq {a b c m : Nat} (ha : a < m) (hb : b < m) :
    (c + (m - (a + b) % m)) % m = ((c + (m - b)) % m + (m - a)) % m := by
  have hm : 0 < m := by omega
  apply mod_add_cancel (Nat.mod_lt _ hm) (Nat.mod_lt _ hm) (d := a + b)
  rw [Nat.mod_add_mod, Nat.mod_add_mod]
  have hL : (c + (m - (a + b) % m) + (a + b)) % m = c % m := by
    have h1 : (c + (m - (a + b) % m) + (a + b)) % m =
        ((c + (m - (a + b) % m)) + (a + b) % m) % m := (Nat.add_mod_mod _ _ _).symm
    rw [h1]
    have hlt : (a + b) % m < m := Nat.mod_lt _ hm
    have h2 : c + (m - (a + b) % m) + (a + b) % m = c + m := by omega
    rw [h2, Nat.add_mod_right]
  have hR : ((c + (m - b)) % m + (m - a) + (a + b)) % m = c % m := by
    have h1 : ((c + (m - b)) % m + (m - a) + (a + b)) % m =
        ((c + (m - b)) % m + ((m - a) + (a + b))) % m := by rw [Nat.add_assoc]
    rw [h1, Nat.mod_add_mod, ← Nat.add_assoc]
    exact mod_add_two_sub ha hb
  rw [hL, hR]

private theorem mod_sub_neg_eq {a b c m : Nat} (ha : a < m) (hb : b < m) :
    (c + (m - (b + (m - a)) % m)) % m = (c + (a + (m - b))) % m := by
  have hm : 0 < m := by omega
  apply mod_add_cancel (Nat.mod_lt _ hm) (Nat.mod_lt _ hm) (d := b)
  rw [Nat.mod_add_mod, Nat.mod_add_mod]
  have hR : (c + (a + (m - b)) + b) % m = (c + a) % m := by
    have h : c + (a + (m - b)) + b = c + a + m := by omega
    rw [h, Nat.add_mod_right]
  have hL : (c + (m - (b + (m - a)) % m) + b) % m = (c + a) % m := by
    apply mod_add_cancel (Nat.mod_lt _ hm) (Nat.mod_lt _ hm) (d := m - a)
    rw [Nat.mod_add_mod, Nat.mod_add_mod]
    have h1 : (c + a + (m - a)) % m = c % m := by
      have : c + a + (m - a) = c + m := by omega
      rw [this, Nat.add_mod_right]
    have h2 : (c + (m - (b + (m - a)) % m) + b + (m - a)) % m = c % m := by
      have ha1 : c + (m - (b + (m - a)) % m) + b + (m - a) =
          (c + (m - (b + (m - a)) % m)) + (b + (m - a)) := by omega
      rw [ha1, ← Nat.add_mod_mod]
      have hlt : (b + (m - a)) % m < m := Nat.mod_lt _ hm
      have ha2 : c + (m - (b + (m - a)) % m) + (b + (m - a)) % m = c + m := by omega
      rw [ha2, Nat.add_mod_right]
    rw [h1, h2]
  rw [hL, hR]

private theorem mod_sub_plus_eq {ia ib ic n m : Nat} (hm : m = 2 * n) (hn : 2 ≤ n)
    (ha : ia < m) (hb : ib < m) :
    (n + ic + (m - (ib + (m - ia)) % m)) % m = (ia + (n + ic + (m - ib)) % m) % m := by
  have hm0 : 0 < m := by omega
  apply mod_add_cancel (Nat.mod_lt _ hm0) (Nat.mod_lt _ hm0) (d := ib)
  rw [Nat.mod_add_mod, Nat.mod_add_mod]
  have hR : (ia + (n + ic + (m - ib)) % m + ib) % m = (n + ic + ia) % m := by
    calc (ia + (n + ic + (m - ib)) % m + ib) % m
        = (ia + ((n + ic + (m - ib)) % m + ib)) % m := by rw [Nat.add_assoc]
      _ = (ia + ((n + ic + (m - ib)) % m + ib) % m) % m := (Nat.add_mod_mod _ _ _).symm
      _ = (ia + (n + ic + (m - ib) + ib) % m) % m := by rw [Nat.mod_add_mod]
      _ = (ia + (n + ic + (m - ib) + ib)) % m := Nat.add_mod_mod _ _ _
      _ = (n + ic + ia + m) % m := by congr 1; omega
      _ = (n + ic + ia) % m := Nat.add_mod_right _ _
  have hL : (n + ic + (m - (ib + (m - ia)) % m) + ib) % m = (n + ic + ia) % m := by
    apply mod_add_cancel (Nat.mod_lt _ hm0) (Nat.mod_lt _ hm0) (d := m - ia)
    rw [Nat.mod_add_mod, Nat.mod_add_mod]
    have h1 : (n + ic + ia + (m - ia)) % m = (n + ic) % m := by
      have : n + ic + ia + (m - ia) = n + ic + m := by omega
      rw [this, Nat.add_mod_right]
    have h2 : (n + ic + (m - (ib + (m - ia)) % m) + ib + (m - ia)) % m = (n + ic) % m := by
      have hre : n + ic + (m - (ib + (m - ia)) % m) + ib + (m - ia) =
          (n + ic + (m - (ib + (m - ia)) % m)) + (ib + (m - ia)) := by omega
      rw [hre, ← Nat.add_mod_mod]
      have hlt : (ib + (m - ia)) % m < m := Nat.mod_lt _ hm0
      have hre2 : n + ic + (m - (ib + (m - ia)) % m) + (ib + (m - ia)) % m = n + ic + m := by omega
      rw [hre2, Nat.add_mod_right]
    rw [h1, h2]
  rw [hL, hR]

private theorem mod_quat_tft {ia ib ic n m : Nat} (hm : m = 2 * n) (hn : 2 ≤ n)
    (ha : ia < m) (hb : ib < m) :
    (n + ic + (m - (ia + ib) % m)) % m = (n + (ic + (m - ib)) % m + (m - ia)) % m := by
  have hm0 : 0 < m := by omega
  apply mod_add_cancel (Nat.mod_lt _ hm0) (Nat.mod_lt _ hm0) (d := ia + ib)
  rw [Nat.mod_add_mod, Nat.mod_add_mod]
  have hL : (n + ic + (m - (ia + ib) % m) + (ia + ib)) % m = (n + ic) % m := by
    rw [← Nat.add_mod_mod]
    have hlt : (ia + ib) % m < m := Nat.mod_lt _ hm0
    have : n + ic + (m - (ia + ib) % m) + (ia + ib) % m = n + ic + m := by omega
    rw [this, Nat.add_mod_right]
  have hR : (n + (ic + (m - ib)) % m + (m - ia) + (ia + ib)) % m = (n + ic) % m := by
    have hre : n + (ic + (m - ib)) % m + (m - ia) + (ia + ib) =
        (ic + (m - ib)) % m + (n + (m - ia) + (ia + ib)) := by omega
    rw [hre, Nat.mod_add_mod]
    have hre2 : ic + (m - ib) + (n + (m - ia) + (ia + ib)) = n + ic + m + m := by omega
    rw [hre2, Nat.add_mod_right, Nat.add_mod_right]
  rw [hL, hR]

private theorem mod_quat_ttt {ia ib ic n m : Nat} (hm : m = 2 * n) (hn : 2 ≤ n)
    (ha : ia < m) (hb : ib < m) :
    (ic + (m - (n + ib + (m - ia)) % m)) % m = (ia + (n + ic + (m - ib)) % m) % m := by
  have hm0 : 0 < m := by omega
  apply mod_add_cancel (Nat.mod_lt _ hm0) (Nat.mod_lt _ hm0) (d := n + ib)
  rw [Nat.mod_add_mod, Nat.mod_add_mod]
  have hR : (ia + (n + ic + (m - ib)) % m + (n + ib)) % m = (ic + ia) % m := by
    have hre : ia + (n + ic + (m - ib)) % m + (n + ib) =
        (n + ic + (m - ib)) % m + (ia + n + ib) := by omega
    rw [hre, Nat.mod_add_mod]
    have hre2 : n + ic + (m - ib) + (ia + n + ib) = ic + ia + m + m := by omega
    rw [hre2, Nat.add_mod_right, Nat.add_mod_right]
  have hL : (ic + (m - (n + ib + (m - ia)) % m) + (n + ib)) % m = (ic + ia) % m := by
    apply mod_add_cancel (Nat.mod_lt _ hm0) (Nat.mod_lt _ hm0) (d := m - ia)
    rw [Nat.mod_add_mod, Nat.mod_add_mod]
    have h1 : (ic + ia + (m - ia)) % m = ic % m := by
      have : ic + ia + (m - ia) = ic + m := by omega
      rw [this, Nat.add_mod_right]
    have h2 : (ic + (m - (n + ib + (m - ia)) % m) + (n + ib) + (m - ia)) % m = ic % m := by
      have hre : ic + (m - (n + ib + (m - ia)) % m) + (n + ib) + (m - ia) =
          (ic + (m - (n + ib + (m - ia)) % m)) + (n + ib + (m - ia)) := by omega
      rw [hre, ← Nat.add_mod_mod]
      have hlt : (n + ib + (m - ia)) % m < m := Nat.mod_lt _ hm0
      have hre2 : ic + (m - (n + ib + (m - ia)) % m) + (n + ib + (m - ia)) % m = ic + m := by omega
      rw [hre2, Nat.add_mod_right]
    rw [h1, h2]
  rw [hL, hR]

/-! ## Section 2. Theorem 1 — Infinite Dihedral Group Family `D_{2n}` (`α_4(D_{2n}) = 2 * α_4(ℤ_n)`) -/

/-- Multiplication in the dihedral group `D_{2n}` encoded on `Fin (2 * n)` via `encZ2`:
    `false` = rotation `r^i`, `true` = reflection `s r^i`, with `r^i s = s r^{-i}`. -/
def dihedralMul (n : Nat) (hn : 0 < n) (a b : Fin (2 * n)) : Fin (2 * n) :=
  let ia := (decElem a).val
  let ib := (decElem b).val
  match decBit a, decBit b with
  | false, false => encZ2 false ⟨(ia + ib) % n, Nat.mod_lt _ hn⟩
  | false, true  => encZ2 true  ⟨(ib + (n - ia)) % n, Nat.mod_lt _ hn⟩
  | true,  false => encZ2 true  ⟨(ia + ib) % n, Nat.mod_lt _ hn⟩
  | true,  true  => encZ2 false ⟨(ib + (n - ia)) % n, Nat.mod_lt _ hn⟩

def dihedralInv (n : Nat) (hn : 0 < n) (a : Fin (2 * n)) : Fin (2 * n) :=
  let ia := (decElem a).val
  match decBit a with
  | false => encZ2 false ⟨(n - ia) % n, Nat.mod_lt _ hn⟩
  | true  => encZ2 true  ⟨ia, (decElem a).isLt⟩

/-- The finite dihedral group `D_{2n}` of order `2 * n` (`n ≥ 1`) with all group laws proved. -/
def dihedralGroup (n : Nat) (hn : 0 < n) : FinGroup (2 * n) where
  mul := dihedralMul n hn
  one := encZ2 false ⟨0, hn⟩
  inv := dihedralInv n hn
  mul_assoc := by
    intro a b c
    have ha : (decElem a).val < n := (decElem a).isLt
    have hb : (decElem b).val < n := (decElem b).isLt
    cases hba : decBit a <;> cases hbb : decBit b <;> cases hbc : decBit c
    · simp only [dihedralMul, hba, hbb, hbc, decBit_encZ2, decElem_encZ2]
      congr 1; apply Fin.ext; simp only [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
    · simp only [dihedralMul, hba, hbb, hbc, decBit_encZ2, decElem_encZ2]
      congr 1; apply Fin.ext; exact mod_sub_sub_eq ha hb
    · simp only [dihedralMul, hba, hbb, hbc, decBit_encZ2, decElem_encZ2]
      congr 1; apply Fin.ext; simp only [Nat.mod_add_mod]
      have heq : (decElem b).val + (n - (decElem a).val) + (decElem c).val =
          (decElem b).val + (decElem c).val + (n - (decElem a).val) := by omega
      rw [heq]
    · simp only [dihedralMul, hba, hbb, hbc, decBit_encZ2, decElem_encZ2]
      congr 1; apply Fin.ext; dsimp only
      rw [mod_sub_neg_eq ha hb, Nat.add_mod_mod]
      have heq : (decElem c).val + ((decElem a).val + (n - (decElem b).val)) =
          (decElem a).val + ((decElem c).val + (n - (decElem b).val)) := by omega
      rw [heq]
    · simp only [dihedralMul, hba, hbb, hbc, decBit_encZ2, decElem_encZ2]
      congr 1; apply Fin.ext; simp only [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
    · simp only [dihedralMul, hba, hbb, hbc, decBit_encZ2, decElem_encZ2]
      congr 1; apply Fin.ext; exact mod_sub_sub_eq ha hb
    · simp only [dihedralMul, hba, hbb, hbc, decBit_encZ2, decElem_encZ2]
      congr 1; apply Fin.ext; simp only [Nat.mod_add_mod]
      have heq : (decElem b).val + (n - (decElem a).val) + (decElem c).val =
          (decElem b).val + (decElem c).val + (n - (decElem a).val) := by omega
      rw [heq]
    · simp only [dihedralMul, hba, hbb, hbc, decBit_encZ2, decElem_encZ2]
      congr 1; apply Fin.ext; dsimp only
      rw [mod_sub_neg_eq ha hb, Nat.add_mod_mod]
      have heq : (decElem c).val + ((decElem a).val + (n - (decElem b).val)) =
          (decElem a).val + ((decElem c).val + (n - (decElem b).val)) := by omega
      rw [heq]
  one_mul := by
    intro a
    have ha : (decElem a).val < n := (decElem a).isLt
    cases hba : decBit a
    · simp only [dihedralMul, decBit_encZ2, decElem_encZ2, hba, Nat.zero_add, Nat.mod_eq_of_lt ha]
      calc encZ2 false (decElem a) = encZ2 (decBit a) (decElem a) := by rw [hba]
           _ = a := encZ2_dec a
    · simp only [dihedralMul, decBit_encZ2, decElem_encZ2, hba, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt ha]
      calc encZ2 true (decElem a) = encZ2 (decBit a) (decElem a) := by rw [hba]
           _ = a := encZ2_dec a
  mul_one := by
    intro a
    have ha : (decElem a).val < n := (decElem a).isLt
    cases hba : decBit a
    · simp only [dihedralMul, decBit_encZ2, decElem_encZ2, hba, Nat.add_zero, Nat.mod_eq_of_lt ha]
      calc encZ2 false (decElem a) = encZ2 (decBit a) (decElem a) := by rw [hba]
           _ = a := encZ2_dec a
    · simp only [dihedralMul, decBit_encZ2, decElem_encZ2, hba, Nat.add_zero, Nat.mod_eq_of_lt ha]
      calc encZ2 true (decElem a) = encZ2 (decBit a) (decElem a) := by rw [hba]
           _ = a := encZ2_dec a
  inv_mul := by
    intro a
    have ha : (decElem a).val < n := (decElem a).isLt
    cases hba : decBit a
    · simp only [dihedralMul, dihedralInv, hba, decBit_encZ2, decElem_encZ2]
      congr 1; apply Fin.ext; simp only [Nat.mod_add_mod]
      have h : n - (decElem a).val + (decElem a).val = n := by omega
      rw [h, Nat.mod_self]
    · simp only [dihedralMul, dihedralInv, hba, decBit_encZ2, decElem_encZ2]
      congr 1; apply Fin.ext; dsimp only
      have h : (decElem a).val + (n - (decElem a).val) = n := by omega
      rw [h, Nat.mod_self]
  mul_inv := by
    intro a
    have ha : (decElem a).val < n := (decElem a).isLt
    cases hba : decBit a
    · simp only [dihedralMul, dihedralInv, hba, decBit_encZ2, decElem_encZ2]
      congr 1; apply Fin.ext; simp only [Nat.add_mod_mod]
      have h : (decElem a).val + (n - (decElem a).val) = n := by omega
      rw [h, Nat.mod_self]
    · simp only [dihedralMul, dihedralInv, hba, decBit_encZ2, decElem_encZ2]
      congr 1; apply Fin.ext; dsimp only
      have h : (decElem a).val + (n - (decElem a).val) = n := by omega
      rw [h, Nat.mod_self]

/-- Every reflection `g` (`decBit g = true`) in `D_{2n}` is an involution (`g^2 = 1`). -/
theorem dihedral_reflection_sq {n : Nat} (hn : 0 < n) (g : Fin (2 * n)) (hg : decBit g = true) :
    (dihedralGroup n hn).mul g g = (dihedralGroup n hn).one := by
  have hlt : (decElem g).val < n := (decElem g).isLt
  simp only [dihedralGroup, dihedralMul, hg]
  congr 1; apply Fin.ext; dsimp only
  have h : (decElem g).val + (n - (decElem g).val) = n := by omega
  rw [h, Nat.mod_self]

private theorem dihedral_rot_mul {n : Nat} (hn : 0 < n) (b : Bool) (x g : Fin n) :
    (dihedralGroup n hn).mul (encZ2 b x) (encZ2 false g) = encZ2 b ((cyclicGroup n hn).mul x g) := by
  cases b <;> simp [dihedralGroup, dihedralMul, cyclicGroup, decBit_encZ2, decElem_encZ2]

/-- Exact characterization of 4-AP-free subsets of `D_{2n}` for EVERY `n ≥ 1`:
    `S` is 4-AP-free in `D_{2n}` iff BOTH cosets `S ∩ ⟨r⟩` and `S ∩ s⟨r⟩` are 4-AP-free in `ℤ_n`. -/
theorem dihedral_ap4_iff {n : Nat} (hn : 0 < n) (S : Fin (2 * n) → Bool) :
    (dihedralGroup n hn).AP4Free S ↔
      (cyclicGroup n hn).AP4Free (fun x => S (encZ2 false x)) ∧
      (cyclicGroup n hn).AP4Free (fun x => S (encZ2 true x)) := by
  constructor
  · intro hfree
    constructor
    · intro ⟨x, g, h0, h1, h2, h3, d01, d02, d03, d12, d13, d23⟩
      apply hfree
      refine ⟨encZ2 false x, encZ2 false g, ?_⟩
      simp only [dihedral_rot_mul hn]
      exact ⟨h0, h1, h2, h3,
        fun e => d01 (encZ2_inj e).2, fun e => d02 (encZ2_inj e).2,
        fun e => d03 (encZ2_inj e).2, fun e => d12 (encZ2_inj e).2,
        fun e => d13 (encZ2_inj e).2, fun e => d23 (encZ2_inj e).2⟩
    · intro ⟨x, g, h0, h1, h2, h3, d01, d02, d03, d12, d13, d23⟩
      apply hfree
      refine ⟨encZ2 true x, encZ2 false g, ?_⟩
      simp only [dihedral_rot_mul hn]
      exact ⟨h0, h1, h2, h3,
        fun e => d01 (encZ2_inj e).2, fun e => d02 (encZ2_inj e).2,
        fun e => d03 (encZ2_inj e).2, fun e => d12 (encZ2_inj e).2,
        fun e => d13 (encZ2_inj e).2, fun e => d23 (encZ2_inj e).2⟩
  · intro ⟨hf0, hf1⟩ ⟨a, g, h0, h1, h2, h3, d01, d02, d03, d12, d13, d23⟩
    cases hbg : decBit g with
    | true =>
      have hsq : (dihedralGroup n hn).mul ((dihedralGroup n hn).mul a g) g = a := by
        rw [(dihedralGroup n hn).mul_assoc, dihedral_reflection_sq hn g hbg, (dihedralGroup n hn).mul_one]
      exact d02 hsq.symm
    | false =>
      have ha_eq : a = encZ2 (decBit a) (decElem a) := (encZ2_dec a).symm
      have hg_eq : g = encZ2 false (decElem g) := by
        calc g = encZ2 (decBit g) (decElem g) := (encZ2_dec g).symm
             _ = encZ2 false (decElem g) := by rw [hbg]
      cases hba : decBit a with
      | false =>
        rw [hba] at ha_eq
        rw [ha_eq] at h0 h1 h2 h3 d01 d02 d03 d12 d13 d23
        rw [hg_eq] at h1 h2 h3 d01 d02 d03 d12 d13 d23
        simp only [dihedral_rot_mul hn] at h0 h1 h2 h3 d01 d02 d03 d12 d13 d23
        exact hf0 ⟨decElem a, decElem g, h0, h1, h2, h3,
          fun e => d01 (congrArg (encZ2 false) e),
          fun e => d02 (congrArg (encZ2 false) e),
          fun e => d03 (congrArg (encZ2 false) e),
          fun e => d12 (congrArg (encZ2 false) e),
          fun e => d13 (congrArg (encZ2 false) e),
          fun e => d23 (congrArg (encZ2 false) e)⟩
      | true =>
        rw [hba] at ha_eq
        rw [ha_eq] at h0 h1 h2 h3 d01 d02 d03 d12 d13 d23
        rw [hg_eq] at h1 h2 h3 d01 d02 d03 d12 d13 d23
        simp only [dihedral_rot_mul hn] at h0 h1 h2 h3 d01 d02 d03 d12 d13 d23
        exact hf1 ⟨decElem a, decElem g, h0, h1, h2, h3,
          fun e => d01 (congrArg (encZ2 true) e),
          fun e => d02 (congrArg (encZ2 true) e),
          fun e => d03 (congrArg (encZ2 true) e),
          fun e => d12 (congrArg (encZ2 true) e),
          fun e => d13 (congrArg (encZ2 true) e),
          fun e => d23 (congrArg (encZ2 true) e)⟩

/-- **MAIN THEOREM 5A (EXACT INFINITE DIHEDRAL REDUCTION)**:
    For EVERY `n ≥ 1` and EVERY `M`, `α_4(ℤ_n) = M → α_4(D_{2n}) = 2 * M`. -/
theorem dihedral_ap4_exact_all_n {n M : Nat} (hn : 0 < n)
    (hC : (cyclicGroup n hn).ExactMax M) :
    (dihedralGroup n hn).ExactMax (2 * M) := by
  constructor
  · obtain ⟨S, hfree, hcard⟩ := hC.1
    refine ⟨fun i => S (decElem i), ?_, ?_⟩
    · rw [dihedral_ap4_iff hn]
      exact ⟨by simpa [decElem_encZ2] using hfree, by simpa [decElem_encZ2] using hfree⟩
    · rw [card_z2_split]
      have h0 : subsetCard (fun x => S (decElem (encZ2 false x))) = M := by
        simpa [decElem_encZ2] using hcard
      have h1 : subsetCard (fun x => S (decElem (encZ2 true x))) = M := by
        simpa [decElem_encZ2] using hcard
      rw [h0, h1]; omega
  · intro S hfree
    have ⟨hf0, hf1⟩ := (dihedral_ap4_iff hn S).mp hfree
    rw [card_z2_split]
    have h0 := hC.2 _ hf0
    have h1 := hC.2 _ hf1
    omega

/-- Order-8, 16, 32, and **Order-64 non-Abelian `D_64 = 26`** exact closures (ZERO search!). -/
theorem exact_D8  : (dihedralGroup 4  (by decide)).ExactMax 6  := dihedral_ap4_exact_all_n (by decide) exact_Z4
theorem exact_D16 : (dihedralGroup 8  (by decide)).ExactMax 10 := dihedral_ap4_exact_all_n (by decide) exact_Z8
theorem exact_D32 : (dihedralGroup 16 (by decide)).ExactMax 16 := dihedral_ap4_exact_all_n (by decide) exact_Z16
theorem exact_D64 : (dihedralGroup 32 (by decide)).ExactMax 26 := dihedral_ap4_exact_all_n (by decide) exact_Z32

/-! ## Section 3. Theorem 2 — Infinite Generalized Quaternion Group Family `Q_{4n}` (`α_4(Q_{4n}) = α_4(ℤ_{2n}) + α_4^anti(ℤ_{2n})`) -/

/-- Multiplication in the generalized quaternion group `Q_{4n}` (`|Q_{4n}| = 4n = 2 * (2n)`)
    encoded on `Fin (2 * (2 * n))` via `encZ2`:
    `false` = `r^i`, `true` = `s r^i`, with `s^2 = r^n` and `r^i s = s r^{-i}`. -/
def quatMul (n : Nat) (hn : 2 ≤ n) (a b : Fin (2 * (2 * n))) : Fin (2 * (2 * n)) :=
  let m := 2 * n
  have hm : 0 < m := by omega
  let ia := (decElem a).val
  let ib := (decElem b).val
  match decBit a, decBit b with
  | false, false => encZ2 false ⟨(ia + ib) % m, Nat.mod_lt _ hm⟩
  | false, true  => encZ2 true  ⟨(ib + (m - ia)) % m, Nat.mod_lt _ hm⟩
  | true,  false => encZ2 true  ⟨(ia + ib) % m, Nat.mod_lt _ hm⟩
  | true,  true  => encZ2 false ⟨(n + ib + (m - ia)) % m, Nat.mod_lt _ hm⟩

def quatInv (n : Nat) (hn : 2 ≤ n) (a : Fin (2 * (2 * n))) : Fin (2 * (2 * n)) :=
  let m := 2 * n
  have hm : 0 < m := by omega
  let ia := (decElem a).val
  match decBit a with
  | false => encZ2 false ⟨(m - ia) % m, Nat.mod_lt _ hm⟩
  | true  => encZ2 true  ⟨(ia + n) % m, Nat.mod_lt _ hm⟩

/-- The finite generalized quaternion group `Q_{4n}` of order `4 * n` (`n ≥ 2`) with all group laws proved. -/
def quaternionGroup (n : Nat) (hn : 2 ≤ n) : FinGroup (2 * (2 * n)) where
  mul := quatMul n hn
  one := encZ2 false ⟨0, by omega⟩
  inv := quatInv n hn
  mul_assoc := by
    intro a b c
    have ha : (decElem a).val < 2 * n := (decElem a).isLt
    have hb : (decElem b).val < 2 * n := (decElem b).isLt
    cases hba : decBit a <;> cases hbb : decBit b <;> cases hbc : decBit c
    · simp only [quatMul, hba, hbb, hbc, decBit_encZ2, decElem_encZ2]
      congr 1; apply Fin.ext; simp only [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
    · simp only [quatMul, hba, hbb, hbc, decBit_encZ2, decElem_encZ2]
      congr 1; apply Fin.ext; exact mod_sub_sub_eq ha hb
    · simp only [quatMul, hba, hbb, hbc, decBit_encZ2, decElem_encZ2]
      congr 1; apply Fin.ext; simp only [Nat.mod_add_mod]
      have heq : (decElem b).val + (2 * n - (decElem a).val) + (decElem c).val =
          (decElem b).val + (decElem c).val + (2 * n - (decElem a).val) := by omega
      rw [heq]
    · simp only [quatMul, hba, hbb, hbc, decBit_encZ2, decElem_encZ2]
      congr 1; apply Fin.ext
      exact mod_sub_plus_eq rfl hn ha hb
    · simp only [quatMul, hba, hbb, hbc, decBit_encZ2, decElem_encZ2]
      congr 1; apply Fin.ext; simp only [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
    · simp only [quatMul, hba, hbb, hbc, decBit_encZ2, decElem_encZ2]
      congr 1; apply Fin.ext
      exact mod_quat_tft rfl hn ha hb
    · simp only [quatMul, hba, hbb, hbc, decBit_encZ2, decElem_encZ2]
      congr 1; apply Fin.ext; simp only [Nat.mod_add_mod]
      have hre : n + ((decElem b).val + (decElem c).val) % (2 * n) + (2 * n - (decElem a).val) =
          ((decElem b).val + (decElem c).val) % (2 * n) + (n + (2 * n - (decElem a).val)) := by omega
      rw [hre, Nat.mod_add_mod]
      have hre2 : n + (decElem b).val + (2 * n - (decElem a).val) + (decElem c).val =
          (decElem b).val + (decElem c).val + (n + (2 * n - (decElem a).val)) := by omega
      rw [hre2]
    · simp only [quatMul, hba, hbb, hbc, decBit_encZ2, decElem_encZ2]
      congr 1; apply Fin.ext
      exact mod_quat_ttt rfl hn ha hb
  one_mul := by
    intro a
    have ha : (decElem a).val < 2 * n := (decElem a).isLt
    cases hba : decBit a
    · simp only [quatMul, decBit_encZ2, decElem_encZ2, hba, Nat.zero_add, Nat.mod_eq_of_lt ha]
      calc encZ2 false (decElem a) = encZ2 (decBit a) (decElem a) := by rw [hba]
           _ = a := encZ2_dec a
    · simp only [quatMul, decBit_encZ2, decElem_encZ2, hba, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt ha]
      calc encZ2 true (decElem a) = encZ2 (decBit a) (decElem a) := by rw [hba]
           _ = a := encZ2_dec a
  mul_one := by
    intro a
    have ha : (decElem a).val < 2 * n := (decElem a).isLt
    cases hba : decBit a
    · simp only [quatMul, decBit_encZ2, decElem_encZ2, hba, Nat.add_zero, Nat.mod_eq_of_lt ha]
      calc encZ2 false (decElem a) = encZ2 (decBit a) (decElem a) := by rw [hba]
           _ = a := encZ2_dec a
    · simp only [quatMul, decBit_encZ2, decElem_encZ2, hba, Nat.add_zero, Nat.mod_eq_of_lt ha]
      calc encZ2 true (decElem a) = encZ2 (decBit a) (decElem a) := by rw [hba]
           _ = a := encZ2_dec a
  inv_mul := by
    intro a
    have ha : (decElem a).val < 2 * n := (decElem a).isLt
    cases hba : decBit a
    · simp only [quatMul, quatInv, hba, decBit_encZ2, decElem_encZ2]
      congr 1; apply Fin.ext; simp only [Nat.mod_add_mod]
      have h : 2 * n - (decElem a).val + (decElem a).val = 2 * n := by omega
      rw [h, Nat.mod_self]
    · simp only [quatMul, quatInv, hba, decBit_encZ2, decElem_encZ2]
      congr 1; apply Fin.ext
      apply mod_add_cancel (Nat.mod_lt _ (by omega)) (by omega) (d := ((decElem a).val + n) % (2 * n))
      rw [Nat.mod_add_mod, Nat.zero_add]
      have hlt : ((decElem a).val + n) % (2 * n) < 2 * n := Nat.mod_lt _ (by omega)
      have hre : n + (decElem a).val + (2 * n - ((decElem a).val + n) % (2 * n)) + ((decElem a).val + n) % (2 * n) =
          (decElem a).val + n + 2 * n := by omega
      rw [hre, Nat.add_mod_right, Nat.mod_mod]
  mul_inv := by
    intro a
    have ha : (decElem a).val < 2 * n := (decElem a).isLt
    cases hba : decBit a
    · simp only [quatMul, quatInv, hba, decBit_encZ2, decElem_encZ2]
      congr 1; apply Fin.ext; simp only [Nat.add_mod_mod]
      have h : (decElem a).val + (2 * n - (decElem a).val) = 2 * n := by omega
      rw [h, Nat.mod_self]
    · simp only [quatMul, quatInv, hba, decBit_encZ2, decElem_encZ2]
      congr 1; apply Fin.ext; dsimp only
      have hre : n + ((decElem a).val + n) % (2 * n) + (2 * n - (decElem a).val) =
          ((decElem a).val + n) % (2 * n) + (n + (2 * n - (decElem a).val)) := by omega
      rw [hre, Nat.mod_add_mod]
      have hsum : (decElem a).val + n + (n + (2 * n - (decElem a).val)) = 2 * n + 2 * n := by omega
      rw [hsum, Nat.add_mod_right, Nat.mod_self]

/-- Antipode map `x ↦ (x + n) mod 2n` on `Fin (2 * n)`. -/
def antipode (n : Nat) (x : Fin (2 * n)) : Fin (2 * n) :=
  ⟨(x.val + n) % (2 * n), Nat.mod_lt _ (by have := x.isLt; omega)⟩

private theorem antipode_ne_self {n : Nat} (hn : 0 < n) (x : Fin (2 * n)) :
    antipode n x ≠ x := by
  intro h
  have hv : (x.val + n) % (2 * n) = x.val := congrArg Fin.val h
  have hx := x.isLt
  by_cases hlt : x.val + n < 2 * n
  · rw [Nat.mod_eq_of_lt hlt] at hv; omega
  · have hsub : (x.val + n) % (2 * n) = x.val + n - 2 * n := by
      calc (x.val + n) % (2 * n) = ((x.val + n - 2 * n) + 2 * n) % (2 * n) := by congr 1; omega
           _ = (x.val + n - 2 * n) % (2 * n) := Nat.add_mod_right _ _
           _ = x.val + n - 2 * n := Nat.mod_eq_of_lt (by omega)
    omega

/-- A subset `S : Fin (2 * n) → Bool` is antipodal-free if it contains no pair `{x, x + n}`. -/
def AntipodalFree (n : Nat) (S : Fin (2 * n) → Bool) : Prop :=
  ∀ x : Fin (2 * n), ¬ (S x = true ∧ S (antipode n x) = true)

def AntiUpperBound (n M : Nat) (hn : 0 < n) : Prop :=
  ∀ S : Fin (2 * n) → Bool, (cyclicGroup (2 * n) (by omega)).AP4Free S → AntipodalFree n S → subsetCard S ≤ M

def AntiLowerBound (n M : Nat) (hn : 0 < n) : Prop :=
  ∃ S : Fin (2 * n) → Bool, (cyclicGroup (2 * n) (by omega)).AP4Free S ∧ AntipodalFree n S ∧ subsetCard S = M

def AntiExactMax (n M : Nat) (hn : 0 < n) : Prop :=
  AntiLowerBound n M hn ∧ AntiUpperBound n M hn

private theorem quat_rot_mul {n : Nat} (hn : 2 ≤ n) (b : Bool) (x g : Fin (2 * n)) :
    (quaternionGroup n hn).mul (encZ2 b x) (encZ2 false g) =
      encZ2 b ((cyclicGroup (2 * n) (by omega)).mul x g) := by
  cases b <;> simp [quaternionGroup, quatMul, cyclicGroup, decBit_encZ2, decElem_encZ2]

/-- Key quaternion algebraic identity: for ANY `a` and ANY `g` with `decBit g = true`,
    `a * g^2 = encZ2 (decBit a) (antipode n (decElem a))`! -/
private theorem quat_sq_cross {n : Nat} (hn : 2 ≤ n) (a g : Fin (2 * (2 * n)))
    (hg : decBit g = true) :
    (quaternionGroup n hn).mul ((quaternionGroup n hn).mul a g) g =
      encZ2 (decBit a) (antipode n (decElem a)) := by
  have hsq : (quaternionGroup n hn).mul g g = encZ2 false ⟨n, by omega⟩ := by
    have hglt : (decElem g).val < 2 * n := (decElem g).isLt
    simp only [quaternionGroup, quatMul, hg]
    congr 1; apply Fin.ext; dsimp only
    have hre : n + (decElem g).val + (2 * n - (decElem g).val) = n + 2 * n := by omega
    rw [hre, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  rw [(quaternionGroup n hn).mul_assoc, hsq]
  cases hba : decBit a <;> simp only [quaternionGroup, quatMul, hba, decBit_encZ2, decElem_encZ2, antipode]

/-- **Exact Characterization of 4-AP-Free Subsets of `Q_{4n}` (`quaternion_ap4_iff`)**:
    For EVERY `n ≥ 2`, `S ⊆ Q_{4n}` is 4-AP-free iff BOTH cosets `S_0, S_1 ⊆ ℤ_{2n}` are 4-AP-free
    AND at least one of `S_0, S_1` is antipodal-free. -/
theorem quaternion_ap4_iff {n : Nat} (hn : 2 ≤ n) (S : Fin (2 * (2 * n)) → Bool) :
    (quaternionGroup n hn).AP4Free S ↔
      (cyclicGroup (2 * n) (by omega)).AP4Free (fun x => S (encZ2 false x)) ∧
      (cyclicGroup (2 * n) (by omega)).AP4Free (fun x => S (encZ2 true x)) ∧
      (AntipodalFree n (fun x => S (encZ2 false x)) ∨
       AntipodalFree n (fun x => S (encZ2 true x))) := by
  constructor
  · intro hfree
    refine ⟨?_, ?_, ?_⟩
    · intro ⟨x, g, h0, h1, h2, h3, d01, d02, d03, d12, d13, d23⟩
      apply hfree
      refine ⟨encZ2 false x, encZ2 false g, ?_⟩
      simp only [quat_rot_mul hn]
      exact ⟨h0, h1, h2, h3,
        fun e => d01 (encZ2_inj e).2, fun e => d02 (encZ2_inj e).2,
        fun e => d03 (encZ2_inj e).2, fun e => d12 (encZ2_inj e).2,
        fun e => d13 (encZ2_inj e).2, fun e => d23 (encZ2_inj e).2⟩
    · intro ⟨x, g, h0, h1, h2, h3, d01, d02, d03, d12, d13, d23⟩
      apply hfree
      refine ⟨encZ2 true x, encZ2 false g, ?_⟩
      simp only [quat_rot_mul hn]
      exact ⟨h0, h1, h2, h3,
        fun e => d01 (encZ2_inj e).2, fun e => d02 (encZ2_inj e).2,
        fun e => d03 (encZ2_inj e).2, fun e => d12 (encZ2_inj e).2,
        fun e => d13 (encZ2_inj e).2, fun e => d23 (encZ2_inj e).2⟩
    · by_cases h0 : (List.finRange (2 * n)).any (fun x => S (encZ2 false x) && S (encZ2 false (antipode n x))) = true
      · right
        rw [List.any_eq_true] at h0
        obtain ⟨x, _, hxx⟩ := h0
        simp only [Bool.and_eq_true] at hxx
        intro y ⟨hy1, hy2⟩
        let g : Fin (2 * (2 * n)) := encZ2 true ⟨(x.val + y.val) % (2 * n), Nat.mod_lt _ (by omega)⟩
        have hg_bit : decBit g = true := decBit_encZ2 true _
        have ht1 : (quaternionGroup n hn).mul (encZ2 false x) g = encZ2 true y := by
          simp only [quaternionGroup, quatMul, g, decBit_encZ2, decElem_encZ2]
          congr 1; apply Fin.ext; simp only [Nat.mod_add_mod]
          have hre : x.val + y.val + (2 * n - x.val) = y.val + 2 * n := by have := x.isLt; omega
          rw [hre, Nat.add_mod_right, Nat.mod_eq_of_lt y.isLt]
        have ht2 : (quaternionGroup n hn).mul ((quaternionGroup n hn).mul (encZ2 false x) g) g =
            encZ2 false (antipode n x) := by
          rw [quat_sq_cross hn (encZ2 false x) g hg_bit, decBit_encZ2, decElem_encZ2]
        have ht3 : (quaternionGroup n hn).mul ((quaternionGroup n hn).mul ((quaternionGroup n hn).mul (encZ2 false x) g) g) g =
            encZ2 true (antipode n y) := by
          have heq : (quaternionGroup n hn).mul ((quaternionGroup n hn).mul ((quaternionGroup n hn).mul (encZ2 false x) g) g) g =
              (quaternionGroup n hn).mul ((quaternionGroup n hn).mul (encZ2 true y) g) g := by
            rw [ht1]
          rw [heq, quat_sq_cross hn (encZ2 true y) g hg_bit, decBit_encZ2, decElem_encZ2]
        apply hfree
        refine ⟨encZ2 false x, g, ?_⟩
        dsimp only
        rw [ht3, ht2, ht1]
        refine ⟨hxx.1, hy1, hxx.2, hy2, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro e; have := (encZ2_inj e).1; cases this
        · intro e; exact antipode_ne_self (by omega) x (encZ2_inj e).2.symm
        · intro e; have := (encZ2_inj e).1; cases this
        · intro e; have := (encZ2_inj e).1; cases this
        · intro e; exact antipode_ne_self (by omega) y (encZ2_inj e).2.symm
        · intro e; have := (encZ2_inj e).1; cases this
      · left
        intro x ⟨hx1, hx2⟩
        apply h0
        rw [List.any_eq_true]
        dsimp only at hx1 hx2
        exact ⟨x, List.mem_finRange x, by rw [hx1, hx2]; rfl⟩
  · intro ⟨hf0, hf1, hanti⟩ ⟨a, g, h0, h1, h2, h3, d01, d02, d03, d12, d13, d23⟩
    cases hbg : decBit g with
    | false =>
      have ha_eq : a = encZ2 (decBit a) (decElem a) := (encZ2_dec a).symm
      have hg_eq : g = encZ2 false (decElem g) := by
        calc g = encZ2 (decBit g) (decElem g) := (encZ2_dec g).symm
             _ = encZ2 false (decElem g) := by rw [hbg]
      cases hba : decBit a with
      | false =>
        rw [hba] at ha_eq
        rw [ha_eq] at h0 h1 h2 h3 d01 d02 d03 d12 d13 d23
        rw [hg_eq] at h1 h2 h3 d01 d02 d03 d12 d13 d23
        simp only [quat_rot_mul hn] at h0 h1 h2 h3 d01 d02 d03 d12 d13 d23
        exact hf0 ⟨decElem a, decElem g, h0, h1, h2, h3,
          fun e => d01 (congrArg (encZ2 false) e),
          fun e => d02 (congrArg (encZ2 false) e),
          fun e => d03 (congrArg (encZ2 false) e),
          fun e => d12 (congrArg (encZ2 false) e),
          fun e => d13 (congrArg (encZ2 false) e),
          fun e => d23 (congrArg (encZ2 false) e)⟩
      | true =>
        rw [hba] at ha_eq
        rw [ha_eq] at h0 h1 h2 h3 d01 d02 d03 d12 d13 d23
        rw [hg_eq] at h1 h2 h3 d01 d02 d03 d12 d13 d23
        simp only [quat_rot_mul hn] at h0 h1 h2 h3 d01 d02 d03 d12 d13 d23
        exact hf1 ⟨decElem a, decElem g, h0, h1, h2, h3,
          fun e => d01 (congrArg (encZ2 true) e),
          fun e => d02 (congrArg (encZ2 true) e),
          fun e => d03 (congrArg (encZ2 true) e),
          fun e => d12 (congrArg (encZ2 true) e),
          fun e => d13 (congrArg (encZ2 true) e),
          fun e => d23 (congrArg (encZ2 true) e)⟩
    | true =>
      have ht2 : (quaternionGroup n hn).mul ((quaternionGroup n hn).mul a g) g =
          encZ2 (decBit a) (antipode n (decElem a)) := quat_sq_cross hn a g hbg
      have ht3 : (quaternionGroup n hn).mul ((quaternionGroup n hn).mul ((quaternionGroup n hn).mul a g) g) g =
          encZ2 (decBit ((quaternionGroup n hn).mul a g)) (antipode n (decElem ((quaternionGroup n hn).mul a g))) :=
        quat_sq_cross hn ((quaternionGroup n hn).mul a g) g hbg
      have hbit_t1 : decBit ((quaternionGroup n hn).mul a g) = !(decBit a) := by
        cases hba : decBit a <;> simp [quaternionGroup, quatMul, hba, hbg, decBit_encZ2]
      have ha_enc : a = encZ2 (decBit a) (decElem a) := (encZ2_dec a).symm
      have ht1_enc : (quaternionGroup n hn).mul a g =
          encZ2 (decBit ((quaternionGroup n hn).mul a g)) (decElem ((quaternionGroup n hn).mul a g)) :=
        (encZ2_dec _).symm
      rw [ht2] at h2
      rw [ht3] at h3
      cases hba : decBit a with
      | false =>
        rw [hba] at hbit_t1 ha_enc h2
        simp only [Bool.not_false] at hbit_t1
        rw [hbit_t1] at ht1_enc h3
        rw [ha_enc] at h0
        rw [ht1_enc] at h1
        cases hanti with
        | inl ha0 => exact ha0 (decElem a) ⟨h0, h2⟩
        | inr ha1 => exact ha1 (decElem ((quaternionGroup n hn).mul a g)) ⟨h1, h3⟩
      | true =>
        rw [hba] at hbit_t1 ha_enc h2
        simp only [Bool.not_true] at hbit_t1
        rw [hbit_t1] at ht1_enc h3
        rw [ha_enc] at h0
        rw [ht1_enc] at h1
        cases hanti with
        | inl ha0 => exact ha0 (decElem ((quaternionGroup n hn).mul a g)) ⟨h1, h3⟩
        | inr ha1 => exact ha1 (decElem a) ⟨h0, h2⟩

/-- **MAIN THEOREM 5B (EXACT INFINITE GENERALIZED QUATERNION CLASSIFICATION)**:
    For EVERY `n ≥ 2` and EVERY `M1, M2`,
    `α_4(ℤ_{2n}) = M1 ∧ α_4^anti(ℤ_{2n}) = M2 → α_4(Q_{4n}) = M1 + M2`. -/
theorem quaternion_ap4_exact_all_n {n M1 M2 : Nat} (hn : 2 ≤ n)
    (hC : (cyclicGroup (2 * n) (by omega)).ExactMax M1)
    (hA : AntiExactMax n M2 (by omega)) :
    (quaternionGroup n hn).ExactMax (M1 + M2) := by
  constructor
  · obtain ⟨S0, hf0, hc0⟩ := hC.1
    obtain ⟨S1, hf1, ha1, hc1⟩ := hA.1
    refine ⟨fun i => if decBit i then S1 (decElem i) else S0 (decElem i), ?_, ?_⟩
    · rw [quaternion_ap4_iff hn]
      refine ⟨?_, ?_, Or.inr ?_⟩
      · simpa [decBit_encZ2, decElem_encZ2] using hf0
      · simpa [decBit_encZ2, decElem_encZ2] using hf1
      · simpa [decBit_encZ2, decElem_encZ2] using ha1
    · rw [card_z2_split]
      have h0 : subsetCard (fun x => if decBit (encZ2 false x) then S1 (decElem (encZ2 false x))
          else S0 (decElem (encZ2 false x))) = M1 := by
        simpa [decBit_encZ2, decElem_encZ2] using hc0
      have h1 : subsetCard (fun x => if decBit (encZ2 true x) then S1 (decElem (encZ2 true x))
          else S0 (decElem (encZ2 true x))) = M2 := by
        simpa [decBit_encZ2, decElem_encZ2] using hc1
      rw [h0, h1]
  · intro S hfree
    have ⟨hf0, hf1, hanti⟩ := (quaternion_ap4_iff hn S).mp hfree
    rw [card_z2_split]
    cases hanti with
    | inl ha0 =>
      have h0 := hA.2 _ hf0 ha0
      have h1 := hC.2 _ hf1
      omega
    | inr ha1 =>
      have h0 := hC.2 _ hf0
      have h1 := hA.2 _ hf1 ha1
      omega

/-! ## Section 4. Fast Bitmask Arithmetic & Precomputed 4-AP Tables -/

private def maskSubset {m : Nat} (mask : Nat) : Fin m → Bool :=
  fun x => ((mask >>> x.val) &&& 1) == 1

private theorem bit_of_or_lt {mask k j : Nat} (hjk : j ≠ k) :
    (((mask ||| (1 <<< k)) >>> j) &&& 1) = ((mask >>> j) &&& 1) := by
  have htest : ∀ a b : Nat, ((a >>> b) &&& 1 == 1) = a.testBit b := fun a b => by
    simp [Nat.testBit, Nat.and_one_is_mod]
  have h1 : (mask ||| (1 <<< k)).testBit j = mask.testBit j := by
    rw [Nat.testBit_or, Nat.testBit_shiftLeft]
    have : (j ≥ k && Nat.testBit 1 (j - k)) = false := by
      by_cases hge : j ≥ k
      · have ht : Nat.testBit 1 (j - k) = false := by
          cases hdiff : j - k with
          | zero => omega
          | succ d =>
            rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
            have hp : 2 ≤ 2 ^ (d + 1) := by
              rw [Nat.pow_succ]
              have hpos : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
              omega
            have hdiv : 1 / 2 ^ (d + 1) = 0 := Nat.div_eq_of_lt (by omega)
            rw [hdiv]; rfl
        simp [hge, ht]
      · simp [hge]
    simp [this]
  have hlt1 : (((mask ||| (1 <<< k)) >>> j) &&& 1) < 2 := by
    rw [Nat.and_one_is_mod]; exact Nat.mod_lt _ (by decide)
  have hlt2 : ((mask >>> j) &&& 1) < 2 := by
    rw [Nat.and_one_is_mod]; exact Nat.mod_lt _ (by decide)
  have hbeq : (((mask ||| (1 <<< k)) >>> j) &&& 1 == 1) = ((mask >>> j) &&& 1 == 1) := by
    rw [htest, htest, h1]
  by_cases ha : (((mask ||| (1 <<< k)) >>> j) &&& 1) = 1
  · have hbt : (((mask ||| (1 <<< k)) >>> j) &&& 1 == 1) = true := beq_iff_eq.mpr ha
    rw [hbt] at hbeq
    have hb : ((mask >>> j) &&& 1) = 1 := beq_iff_eq.mp hbeq.symm
    omega
  · have hbf : (((mask ||| (1 <<< k)) >>> j) &&& 1 == 1) = false := beq_false_of_ne ha
    rw [hbf] at hbeq
    have hb : ((mask >>> j) &&& 1) ≠ 1 := fun e => by
      have : ((mask >>> j) &&& 1 == 1) = true := beq_iff_eq.mpr e
      rw [this] at hbeq; cases hbeq
    omega

private theorem bit_of_or_self (mask k : Nat) :
    (((mask ||| (1 <<< k)) >>> k) &&& 1) = 1 := by
  have htest : (((mask ||| (1 <<< k)) >>> k) &&& 1 == 1) = (mask ||| (1 <<< k)).testBit k := by
    simp [Nat.testBit, Nat.and_one_is_mod]
  have ht : (mask ||| (1 <<< k)).testBit k = true := by
    rw [Nat.testBit_or, Nat.testBit_shiftLeft]
    simp
  rw [ht] at htest
  exact beq_iff_eq.mp htest

private theorem bit_of_and_eq {mask pat k : Nat}
    (hand : (mask &&& pat) == pat) (hpat : pat.testBit k = true) :
    ((mask >>> k) &&& 1 == 1) = true := by
  have heq : mask &&& pat = pat := beq_iff_eq.mp hand
  have ht : (mask &&& pat).testBit k = true := by rw [heq]; exact hpat
  rw [Nat.testBit_and] at ht
  have hm : mask.testBit k = true := (Bool.and_eq_true _ _ |>.mp ht).1
  simpa [Nat.testBit, Nat.and_one_is_mod] using hm

private theorem testBit_four_or {a b c d k : Nat} (hk : k = a ∨ k = b ∨ k = c ∨ k = d) :
    ((1 <<< a) ||| (1 <<< b) ||| (1 <<< c) ||| (1 <<< d)).testBit k = true := by
  have h1 : ∀ u : Nat, (1 <<< u).testBit u = true := fun u => by
    rw [Nat.testBit_shiftLeft]; simp
  simp only [Nat.testBit_or]
  rcases hk with rfl | rfl | rfl | rfl
  · simp [h1 k]
  · simp [h1 k]
  · simp [h1 k]
  · simp [h1 k]

private theorem testBit_two_or {a b k : Nat} (hk : k = a ∨ k = b) :
    ((1 <<< a) ||| (1 <<< b)).testBit k = true := by
  have h1 : ∀ u : Nat, (1 <<< u).testBit u = true := fun u => by
    rw [Nat.testBit_shiftLeft]; simp
  simp only [Nat.testBit_or]
  rcases hk with rfl | rfl
  · simp [h1 k]
  · simp [h1 k]

private def checkAP4FreeList (m : Nat) (S : Fin m → Bool) : Bool :=
  (List.finRange m).all fun a =>
    (List.finRange m).all fun d =>
      let t0 := a.val
      let t1 := (t0 + d.val) % m
      let t2 := (t1 + d.val) % m
      let t3 := (t2 + d.val) % m
      if t0 != t1 && t0 != t2 && t0 != t3 && t1 != t2 && t1 != t3 && t2 != t3 then
        !(S a && S ⟨t1, Nat.mod_lt _ (by have := a.isLt; omega)⟩
             && S ⟨t2, Nat.mod_lt _ (by have := a.isLt; omega)⟩
             && S ⟨t3, Nat.mod_lt _ (by have := a.isLt; omega)⟩)
      else true

private theorem checkAP4FreeList_sound {m : Nat} (hm : 0 < m) (S : Fin m → Bool)
    (h : checkAP4FreeList m S = true) : (cyclicGroup m hm).AP4Free S := by
  intro ⟨a, d, h0, h1, h2, h3, d01, d02, d03, d12, d13, d23⟩
  have ha := List.all_eq_true.mp h a (List.mem_finRange a)
  have hd := List.all_eq_true.mp ha d (List.mem_finRange d)
  simp only [cyclicGroup] at h1 h2 h3 d01 d02 d03 d12 d13 d23
  have n01 : (a.val != (a.val + d.val) % m) = true := by
    simp only [bne_iff_ne]; intro e; exact d01 (Fin.ext e)
  have n02 : (a.val != ((a.val + d.val) % m + d.val) % m) = true := by
    simp only [bne_iff_ne]; intro e; exact d02 (Fin.ext e)
  have n03 : (a.val != (((a.val + d.val) % m + d.val) % m + d.val) % m) = true := by
    simp only [bne_iff_ne]; intro e; exact d03 (Fin.ext e)
  have n12 : ((a.val + d.val) % m != ((a.val + d.val) % m + d.val) % m) = true := by
    simp only [bne_iff_ne]; intro e; exact d12 (Fin.ext e)
  have n13 : ((a.val + d.val) % m != (((a.val + d.val) % m + d.val) % m + d.val) % m) = true := by
    simp only [bne_iff_ne]; intro e; exact d13 (Fin.ext e)
  have n23 : (((a.val + d.val) % m + d.val) % m != (((a.val + d.val) % m + d.val) % m + d.val) % m) = true := by
    simp only [bne_iff_ne]; intro e; exact d23 (Fin.ext e)
  simp only [n01, n02, n03, n12, n13, n23, Bool.and_true, ↓reduceIte, h0, h1, h2, h3] at hd
  cases hd

private def checkAntiFreeList (n : Nat) (S : Fin (2 * n) → Bool) : Bool :=
  (List.finRange (2 * n)).all fun x => !(S x && S (antipode n x))

private theorem checkAntiFreeList_sound {n : Nat} (S : Fin (2 * n) → Bool)
    (h : checkAntiFreeList n S = true) : AntipodalFree n S := by
  intro x ⟨h1, h2⟩
  have hx := List.all_eq_true.mp h x (List.mem_finRange x)
  simp [h1, h2] at hx

/-- Precomputed list of 4-AP bitmasks in `ℤ_m` with `1 ≤ d ≤ m / 2`. -/
private def ap4MasksGen (m : Nat) : List Nat :=
  (List.range m).flatMap fun a =>
    ((List.range (m / 2)).map (· + 1)).filterMap fun d =>
      let t1 := (a + d) % m
      let t2 := (t1 + d) % m
      let t3 := (t2 + d) % m
      if (a != t1) && (a != t2) && (a != t3) && (t1 != t2) && (t1 != t3) && (t2 != t3) then
        some ((1 <<< a) ||| (1 <<< t1) ||| (1 <<< t2) ||| (1 <<< t3))
      else none

private def has4APList (ms : List Nat) (mask : Nat) : Bool :=
  ms.any fun ap => (mask &&& ap) == ap

private theorem has4APList_sound {m mask : Nat} (hm : 0 < m) (ms : List Nat)
    (hsub_ms : ∀ ap ∈ ms, ap ∈ ap4MasksGen m) (S : Fin m → Bool)
    (hsub : ∀ x : Fin m, ((mask >>> x.val) &&& 1 == 1) = true → S x = true)
    (h : has4APList ms mask = true) : (cyclicGroup m hm).Has4AP S := by
  unfold has4APList at h
  rw [List.any_eq_true] at h
  obtain ⟨apm, hap_mem, hand⟩ := h
  have hmem : apm ∈ ap4MasksGen m := hsub_ms apm hap_mem
  unfold ap4MasksGen at hmem
  rw [List.mem_flatMap] at hmem
  obtain ⟨a0, ha0_mem, hfm⟩ := hmem
  rw [List.mem_filterMap] at hfm
  obtain ⟨d0, hd0_mem, hopt⟩ := hfm
  have ha0_lt : a0 < m := List.mem_range.mp ha0_mem
  rw [List.mem_map] at hd0_mem
  obtain ⟨k, hk_mem, rfl⟩ := hd0_mem
  have hk_lt : k < m / 2 := List.mem_range.mp hk_mem
  have hd0_lt : k + 1 < m := by omega
  let t1 := (a0 + (k + 1)) % m
  let t2 := (t1 + (k + 1)) % m
  let t3 := (t2 + (k + 1)) % m
  by_cases hcond : ((a0 != t1) && (a0 != t2) && (a0 != t3) && (t1 != t2) && (t1 != t3) && (t2 != t3)) = true
  · have hopt' : some ((1 <<< a0) ||| (1 <<< t1) ||| (1 <<< t2) ||| (1 <<< t3)) = some apm := by
      dsimp only [t1, t2, t3] at hcond ⊢
      simp only [hcond, ↓reduceIte] at hopt
      exact hopt
    injection hopt' with hEq
    subst hEq
    simp only [Bool.and_eq_true, bne_iff_ne] at hcond
    obtain ⟨⟨⟨⟨⟨d01, d02⟩, d03⟩, d12⟩, d13⟩, d23⟩ := hcond
    have b0 : ((mask >>> a0) &&& 1 == 1) = true := bit_of_and_eq hand (testBit_four_or (Or.inl rfl))
    have b1 : ((mask >>> t1) &&& 1 == 1) = true := bit_of_and_eq hand (testBit_four_or (Or.inr (Or.inl rfl)))
    have b2 : ((mask >>> t2) &&& 1 == 1) = true := bit_of_and_eq hand (testBit_four_or (Or.inr (Or.inr (Or.inl rfl))))
    have b3 : ((mask >>> t3) &&& 1 == 1) = true := bit_of_and_eq hand (testBit_four_or (Or.inr (Or.inr (Or.inr rfl))))
    refine ⟨⟨a0, ha0_lt⟩, ⟨k + 1, hd0_lt⟩, ?_⟩
    simp only [cyclicGroup]
    exact ⟨hsub ⟨a0, ha0_lt⟩ b0, hsub ⟨t1, Nat.mod_lt _ hm⟩ b1,
           hsub ⟨t2, Nat.mod_lt _ hm⟩ b2, hsub ⟨t3, Nat.mod_lt _ hm⟩ b3,
      fun e => d01 (congrArg Fin.val e),
      fun e => d02 (congrArg Fin.val e),
      fun e => d03 (congrArg Fin.val e),
      fun e => d12 (congrArg Fin.val e),
      fun e => d13 (congrArg Fin.val e),
      fun e => d23 (congrArg Fin.val e)⟩
  · exfalso
    dsimp only [t1, t2, t3] at hcond
    have hfalse : ((a0 != (a0 + (k + 1)) % m) && (a0 != ((a0 + (k + 1)) % m + (k + 1)) % m) &&
                   (a0 != (((a0 + (k + 1)) % m + (k + 1)) % m + (k + 1)) % m) &&
                   ((a0 + (k + 1)) % m != ((a0 + (k + 1)) % m + (k + 1)) % m) &&
                   ((a0 + (k + 1)) % m != (((a0 + (k + 1)) % m + (k + 1)) % m + (k + 1)) % m) &&
                   (((a0 + (k + 1)) % m + (k + 1)) % m != (((a0 + (k + 1)) % m + (k + 1)) % m + (k + 1)) % m)) = false := by
      cases h : ((a0 != (a0 + (k + 1)) % m) && (a0 != ((a0 + (k + 1)) % m + (k + 1)) % m) &&
                 (a0 != (((a0 + (k + 1)) % m + (k + 1)) % m + (k + 1)) % m) &&
                 ((a0 + (k + 1)) % m != ((a0 + (k + 1)) % m + (k + 1)) % m) &&
                 ((a0 + (k + 1)) % m != (((a0 + (k + 1)) % m + (k + 1)) % m + (k + 1)) % m) &&
                 (((a0 + (k + 1)) % m + (k + 1)) % m != (((a0 + (k + 1)) % m + (k + 1)) % m + (k + 1)) % m))
      · rfl
      · exact absurd h hcond
    simp only [hfalse, Bool.false_eq_true, ↓reduceIte] at hopt
    cases hopt

/-- Fast ternary search over `n` antipodal pairs using literal `List Nat` 4-AP bitmasks
    (zero WHNF recomputation in the Lean kernel!). -/
private def checkTernaryFast (n M : Nat) (ms : List Nat) : Nat → Nat → Nat → Bool
  | 0, mask, cnt => if cnt > M then has4APList ms mask else true
  | i + 1, mask, cnt =>
    if cnt + (i + 1) ≤ M then true
    else if has4APList ms mask then true
    else
      checkTernaryFast n M ms i mask cnt &&
      checkTernaryFast n M ms i (mask ||| (1 <<< i)) (cnt + 1) &&
      checkTernaryFast n M ms i (mask ||| (1 <<< (i + n))) (cnt + 1)

private theorem filter_disjoint_add {α : Type} (L : List α) (P Q : α → Bool)
    (hdisj : ∀ x ∈ L, (!(P x && Q x)) = true) :
    (L.filter (fun x => P x || Q x)).length = (L.filter P).length + (L.filter Q).length := by
  induction L with
  | nil => rfl
  | cons a as iha =>
    have hda := hdisj a (List.mem_cons_self ..)
    have hrest := iha (fun x hx => hdisj x (List.mem_cons_of_mem a hx))
    simp only [List.filter_cons]
    cases hPa : P a <;> cases hQa : Q a <;> simp_all <;> omega

private theorem filter_single_fin {m : Nat} (S : Fin m → Bool) (v : Nat) (hv : v < m) :
    ((List.finRange m).filter (fun x => S x && decide (x.val = v))).length =
      if S ⟨v, hv⟩ then 1 else 0 := by
  cases hSv : S ⟨v, hv⟩ with
  | false =>
    have hempty : (List.finRange m).filter (fun x => S x && decide (x.val = v)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro x _
      by_cases hxv : x.val = v
      · have heq : x = ⟨v, hv⟩ := Fin.ext hxv
        rw [heq, hSv]; simp
      · simp [hxv]
    rw [hempty]; rfl
  | true =>
    have hfilt : (List.finRange m).filter (fun x => S x && decide (x.val = v)) =
        (List.finRange m).filter (fun x => decide (x = ⟨v, hv⟩)) := by
      apply List.filter_congr
      intro x _
      by_cases hxv : x.val = v
      · have heq : x = ⟨v, hv⟩ := Fin.ext hxv
        rw [heq, hSv]; simp
      · have hne : x ≠ ⟨v, hv⟩ := fun e => hxv (congrArg Fin.val e)
        simp [hxv, hne]
    rw [hfilt]
    have h1 : ∀ (L : List (Fin m)) (a : Fin m),
        L.Nodup → a ∈ L → (L.filter (fun x => decide (x = a))).length = 1 := by
      intro L a
      induction L with
      | nil => intro _ hm; simp at hm
      | cons b bs ihL =>
        intro hnd hm
        have hb := (List.nodup_cons.mp hnd).1
        have hbs := (List.nodup_cons.mp hnd).2
        simp only [List.filter_cons]
        by_cases hba : b = a
        · subst hba
          simp only [decide_true, ↓reduceIte, List.length_cons]
          have hnil : bs.filter (fun x => decide (x = b)) = [] := by
            rw [List.filter_eq_nil_iff]
            intro x hx; simp only [decide_eq_true_eq]
            intro e; exact hb (e ▸ hx)
          rw [hnil]; rfl
        · simp only [hba, decide_false, Bool.false_eq_true, ↓reduceIte]
          have ha_bs : a ∈ bs := by
            simp only [List.mem_cons] at hm
            cases hm with
            | inl e => exact absurd e.symm hba
            | inr h => exact h
          exact ihL hbs ha_bs
    exact h1 (List.finRange m) ⟨v, hv⟩ (List.nodup_finRange m) (List.mem_finRange _)

/-- Top-level decidable indicator for the already-assigned suffix `[k, n) ∪ [n+k, 2n)`. -/
private def inDoneB (n k v : Nat) : Bool :=
  (decide (k ≤ v) && decide (v < n)) || (decide (n + k ≤ v) && decide (v < 2 * n))

private def doneCnt {n : Nat} (S : Fin (2 * n) → Bool) (k : Nat) : Nat :=
  ((List.finRange (2 * n)).filter (fun x => S x && inDoneB n k x.val)).length

private theorem inDoneB_iff (n k v : Nat) :
    inDoneB n k v = true ↔ (k ≤ v ∧ v < n) ∨ (n + k ≤ v ∧ v < 2 * n) := by
  unfold inDoneB
  simp [Bool.or_eq_true, Bool.and_eq_true]

private theorem doneCnt_step {n : Nat} (S : Fin (2 * n) → Bool) (j : Nat) (hj : j < n) :
    doneCnt S j = doneCnt S (j + 1)
      + (if S ⟨j, by omega⟩ then 1 else 0)
      + (if S ⟨j + n, by omega⟩ then 1 else 0) := by
  unfold doneCnt
  let P1 : Fin (2 * n) → Bool := fun x => S x && inDoneB n (j + 1) x.val
  let Q1 : Fin (2 * n) → Bool := fun x => S x && (decide (x.val = j) || decide (x.val = j + n))
  have heq_f : (List.finRange (2 * n)).filter (fun x => S x && inDoneB n j x.val) =
      (List.finRange (2 * n)).filter (fun x => P1 x || Q1 x) := by
    apply List.filter_congr
    intro x _
    dsimp only [P1, Q1]
    cases hSx : S x with
    | false => rfl
    | true =>
      simp only [Bool.true_and]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.or_eq_true, inDoneB_iff, decide_eq_true_eq]
      omega
  rw [heq_f, filter_disjoint_add _ P1 Q1 (by
    intro x _
    dsimp only [P1, Q1]
    cases hSx : S x with
    | false => rfl
    | true =>
      simp only [Bool.true_and]
      cases h1 : inDoneB n (j + 1) x.val with
      | false => rfl
      | true =>
        have h1p := (inDoneB_iff n (j + 1) x.val).mp h1
        have hne1 : decide (x.val = j) = false := decide_eq_false (by omega)
        have hne2 : decide (x.val = j + n) = false := decide_eq_false (by omega)
        simp [hne1, hne2])]
  let Qa : Fin (2 * n) → Bool := fun x => S x && decide (x.val = j)
  let Qb : Fin (2 * n) → Bool := fun x => S x && decide (x.val = j + n)
  have hQeq : (List.finRange (2 * n)).filter Q1 =
      (List.finRange (2 * n)).filter (fun x => Qa x || Qb x) := by
    apply List.filter_congr
    intro x _; dsimp only [Q1, Qa, Qb]
    cases S x <;> cases decide (x.val = j) <;> cases decide (x.val = j + n) <;> rfl
  rw [hQeq, filter_disjoint_add _ Qa Qb (by
    intro x _; dsimp only [Qa, Qb]
    cases hSx : S x with
    | false => rfl
    | true =>
      simp only [Bool.true_and]
      by_cases hx : x.val = j
      · have hne : decide (x.val = j + n) = false := decide_eq_false (by omega)
        simp [hne]
      · have hne : decide (x.val = j) = false := decide_eq_false hx
        simp [hne])]
  rw [filter_single_fin S j (by omega), filter_single_fin S (j + n) (by omega), Nat.add_assoc]

private theorem checkTernaryFast_sound {n M : Nat} (hn : 0 < n) (ms : List Nat)
    (hsub_ms : ∀ ap ∈ ms, ap ∈ ap4MasksGen (2 * n))
    (hchk : checkTernaryFast n M ms n 0 0 = true) :
    AntiUpperBound n M hn := by
  intro S hfree hanti
  have hpair_le : ∀ j, j < n → doneCnt S j ≤ doneCnt S (j + 1) + 1 := by
    intro j hj
    have hst := doneCnt_step S j hj
    have hna := hanti ⟨j, by omega⟩
    have hant : antipode n ⟨j, by omega⟩ = ⟨j + n, by omega⟩ := by
      apply Fin.ext; simp only [antipode]; exact Nat.mod_eq_of_lt (by omega)
    rw [hant] at hna
    cases hS1 : S ⟨j, by omega⟩ <;> cases hS2 : S ⟨j + n, by omega⟩
    · simp only [hS1, hS2, Bool.false_eq_true, ↓reduceIte] at hst; omega
    · simp only [hS1, hS2, Bool.false_eq_true, ↓reduceIte] at hst; omega
    · simp only [hS1, hS2, Bool.false_eq_true, ↓reduceIte] at hst; omega
    · exfalso; exact hna ⟨hS1, hS2⟩
  have hle_tot : ∀ j, j ≤ n → doneCnt S 0 ≤ doneCnt S j + j := by
    intro j
    induction j with
    | zero => intro _; exact Nat.le_refl _
    | succ j' ihj =>
      intro hj'
      have h1 := ihj (by omega)
      have h2 := hpair_le j' (by omega)
      omega
  have hrec : ∀ k mask cnt, k ≤ n →
      (∀ x : Fin (2 * n), ((mask >>> x.val) &&& 1 == 1) = (S x && inDoneB n k x.val)) →
      cnt = doneCnt S k →
      checkTernaryFast n M ms k mask cnt = true →
      doneCnt S 0 ≤ M := by
    intro k
    induction k with
    | zero =>
      intro mask cnt _ hmatch hcnt hc
      simp only [checkTernaryFast] at hc
      by_cases hgt : cnt > M
      · simp only [hgt, ↓reduceIte] at hc
        exfalso
        have hsub : ∀ x : Fin (2 * n), ((mask >>> x.val) &&& 1 == 1) = true → S x = true := by
          intro x hx; rw [hmatch x] at hx; exact (Bool.and_eq_true _ _ |>.mp hx).1
        exact hfree (has4APList_sound (by omega) ms hsub_ms S hsub hc)
      · omega
    | succ i ih =>
      intro mask cnt hik hmatch hcnt hc
      simp only [checkTernaryFast] at hc
      by_cases hpr : cnt + (i + 1) ≤ M
      · have htot := hle_tot (i + 1) hik
        omega
      · simp only [hpr, ↓reduceIte] at hc
        cases h4 : has4APList ms mask with
        | true =>
          exfalso
          have hsub : ∀ x : Fin (2 * n), ((mask >>> x.val) &&& 1 == 1) = true → S x = true := by
            intro x hx; rw [hmatch x] at hx; exact (Bool.and_eq_true _ _ |>.mp hx).1
          exact hfree (has4APList_sound (by omega) ms hsub_ms S hsub h4)
        | false =>
          simp only [h4, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hc
          obtain ⟨⟨hc0, hc1⟩, hc2⟩ := hc
          have hstep := doneCnt_step S i (by omega)
          have hna := hanti ⟨i, by omega⟩
          have hant : antipode n ⟨i, by omega⟩ = ⟨i + n, by omega⟩ := by
            apply Fin.ext; simp only [antipode]; exact Nat.mod_eq_of_lt (by omega)
          rw [hant] at hna
          cases hSi : S ⟨i, by omega⟩ <;> cases hSin : S ⟨i + n, by omega⟩
          · apply ih mask cnt (by omega) _ (by rw [hstep, hSi, hSin]; simp only [Bool.false_eq_true, ↓reduceIte]; omega) hc0
            intro x; rw [hmatch x]
            by_cases hxi : x.val = i
            · have hx_eq : x = ⟨i, by omega⟩ := Fin.ext hxi
              rw [hx_eq, hSi]; rfl
            · by_cases hxin : x.val = i + n
              · have hx_eq : x = ⟨i + n, by omega⟩ := Fin.ext hxin
                rw [hx_eq, hSin]; rfl
              · have heq_d : inDoneB n (i + 1) x.val = inDoneB n i x.val :=
                  Bool.eq_iff_iff.mpr (by simp only [inDoneB_iff]; omega)
                rw [heq_d]
          · apply ih (mask ||| (1 <<< (i + n))) (cnt + 1) (by omega) _ (by rw [hstep, hSi, hSin]; simp only [Bool.false_eq_true, ↓reduceIte]; omega) hc2
            intro x
            by_cases hxin : x.val = i + n
            · have hx_eq : x = ⟨i + n, by omega⟩ := Fin.ext hxin
              rw [hx_eq, bit_of_or_self, hSin]
              have hd : inDoneB n i (i + n) = true := (inDoneB_iff n i (i + n)).mpr (by omega)
              simp [hd]
            · rw [bit_of_or_lt hxin, hmatch x]
              by_cases hxi : x.val = i
              · have hx_eq : x = ⟨i, by omega⟩ := Fin.ext hxi
                rw [hx_eq, hSi]; rfl
              · have heq_d : inDoneB n (i + 1) x.val = inDoneB n i x.val :=
                  Bool.eq_iff_iff.mpr (by simp only [inDoneB_iff]; omega)
                rw [heq_d]
          · apply ih (mask ||| (1 <<< i)) (cnt + 1) (by omega) _ (by rw [hstep, hSi, hSin]; simp only [Bool.false_eq_true, ↓reduceIte]; omega) hc1
            intro x
            by_cases hxi : x.val = i
            · have hx_eq : x = ⟨i, by omega⟩ := Fin.ext hxi
              rw [hx_eq, bit_of_or_self, hSi]
              have hd : inDoneB n i i = true := (inDoneB_iff n i i).mpr (by omega)
              simp [hd]
            · rw [bit_of_or_lt hxi, hmatch x]
              by_cases hxin : x.val = i + n
              · have hx_eq : x = ⟨i + n, by omega⟩ := Fin.ext hxin
                rw [hx_eq, hSin]; rfl
              · have heq_d : inDoneB n (i + 1) x.val = inDoneB n i x.val :=
                  Bool.eq_iff_iff.mpr (by simp only [inDoneB_iff]; omega)
                rw [heq_d]
          · exfalso; exact hna ⟨hSi, hSin⟩
  have hdone0 : doneCnt S 0 = subsetCard S := by
    unfold doneCnt subsetCard
    congr 1; apply List.filter_congr
    intro x _
    have hd : inDoneB n 0 x.val = true := (inDoneB_iff n 0 x.val).mpr (by have := x.isLt; omega)
    simp [hd]
  have hdoneN : doneCnt S n = 0 := by
    unfold doneCnt
    have hnil : (List.finRange (2 * n)).filter (fun x => S x && inDoneB n n x.val) = [] := by
      rw [List.filter_eq_nil_iff]
      intro x _
      have hd : inDoneB n n x.val = false := by
        cases h : inDoneB n n x.val
        · rfl
        · exfalso; have := (inDoneB_iff n n x.val).mp h; have := x.isLt; omega
      simp [hd]
    rw [hnil]; rfl
  rw [← hdone0]
  exact hrec n 0 0 (Nat.le_refl n) (by
    intro x
    have hd : inDoneB n n x.val = false := by
      cases h : inDoneB n n x.val
      · rfl
      · exfalso; have := (inDoneB_iff n n x.val).mp h; have := x.isLt; omega
    simp [hd]) hdoneN.symm hchk

/-! ### Exact `α_4^anti(ℤ_4) = 2`, `α_4^anti(ℤ_8) = 3`, `α_4^anti(ℤ_16) = 6` (`Q_8 = 5`, `Q_16 = 8`, `Q_32 = 14`) -/

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

/-- Precomputed literal 4-AP bitmasks in `ℤ_4`, `ℤ_8`, `ℤ_16` (verified subsets of `ap4MasksGen`). -/
private def ap4Masks4 : List Nat := [15]
private def ap4Masks8 : List Nat :=
  [15, 85, 75, 30, 170, 150, 60, 45, 120, 90, 240, 180, 225, 105, 195, 210, 135, 165]
private def ap4Masks16 : List Nat :=
  [15, 85, 585, 4369, 33825, 4165, 16545, 30, 170, 1170, 8738, 2115, 8330, 33090, 60, 340,
   2340, 17476, 4230, 16660, 645, 120, 680, 4680, 34952, 8460, 33320, 1290, 240, 1360, 9360, 16920,
   1105, 2580, 480, 2720, 18720, 33840, 2210, 5160, 960, 5440, 37440, 2145, 4420, 10320, 1920, 10880,
   9345, 4290, 8840, 20640, 3840, 21760, 18690, 8580, 17680, 41280, 7680, 43520, 37380, 17160, 35360, 17025,
   15360, 21505, 9225, 34320, 5185, 34050, 30720, 43010, 18450, 3105, 10370, 2565, 61440, 20485, 36900, 6210,
   20740, 5130, 57345, 40970, 8265, 12420, 41480, 10260, 49155, 16405, 16530, 24840, 17425, 20520, 32775, 32810,
   33060, 49680, 34850, 41040]

private theorem ap4Masks4_sub  : ∀ ap ∈ ap4Masks4,  ap ∈ ap4MasksGen 4  := by decide
private theorem ap4Masks8_sub  : ∀ ap ∈ ap4Masks8,  ap ∈ ap4MasksGen 8  := by decide
private theorem ap4Masks16_sub : ∀ ap ∈ ap4Masks16, ap ∈ ap4MasksGen 16 := by decide
private theorem ap4Masks16_lt  : ∀ ap ∈ ap4Masks16, ap < 65536 := by decide

private theorem anti_upper_Z4  : AntiUpperBound 2 2 (by decide) :=
  checkTernaryFast_sound (by decide) ap4Masks4 ap4Masks4_sub (by decide)
private theorem anti_upper_Z8  : AntiUpperBound 4 3 (by decide) :=
  checkTernaryFast_sound (by decide) ap4Masks8 ap4Masks8_sub (by decide)
private theorem anti_upper_Z16 : AntiUpperBound 8 6 (by decide) :=
  checkTernaryFast_sound (by decide) ap4Masks16 ap4Masks16_sub (by decide)

private theorem anti_lower_Z4 : AntiLowerBound 2 2 (by decide) :=
  ⟨maskSubset 0x3, checkAP4FreeList_sound (by decide) _ (by decide),
   checkAntiFreeList_sound _ (by decide), by decide⟩

private theorem anti_lower_Z8 : AntiLowerBound 4 3 (by decide) :=
  ⟨maskSubset 0x7, checkAP4FreeList_sound (by decide) _ (by decide),
   checkAntiFreeList_sound _ (by decide), by decide⟩

private theorem anti_lower_Z16 : AntiLowerBound 8 6 (by decide) :=
  ⟨maskSubset 0xb7, checkAP4FreeList_sound (by decide) _ (by decide),
   checkAntiFreeList_sound _ (by decide), by decide⟩

theorem exact_Q8  : (quaternionGroup 2 (by decide)).ExactMax 5  :=
  quaternion_ap4_exact_all_n (n := 2) (by decide) exact_Z4  ⟨anti_lower_Z4,  anti_upper_Z4⟩
theorem exact_Q16 : (quaternionGroup 4 (by decide)).ExactMax 8  :=
  quaternion_ap4_exact_all_n (n := 4) (by decide) exact_Z8  ⟨anti_lower_Z8,  anti_upper_Z8⟩
theorem exact_Q32 : (quaternionGroup 8 (by decide)).ExactMax 14 :=
  quaternion_ap4_exact_all_n (n := 8) (by decide) exact_Z16 ⟨anti_lower_Z16, anti_upper_Z16⟩

/-! ### Exact `α_4^anti(ℤ_32) = 11` and Order-64 Non-Abelian `exact_Q64 : α_4(Q_64) = 24` -/

/-- Apply `AGL(1, ℤ_16)` map `x ↦ (a * x + b) mod 16` (`a` odd) to a 16-bit mask. -/
private def agl16Image (a b mask : Nat) : Nat :=
  (List.range 16).foldl (fun acc x =>
    if ((mask >>> x) &&& 1) == 1 then acc ||| (1 <<< ((a * x + b) % 16)) else acc) 0

private def z16AntiOrbits : List Nat := [0xb7, 0xdb, 0x43b]
private def oddUnits16    : List Nat := [1, 3, 5, 7, 9, 11, 13, 15]

/-- Exact orbit image generator (`3 × 8 × 16 = 384` entries). -/
private def z16OrbitTable : List Nat :=
  z16AntiOrbits.flatMap fun r =>
    oddUnits16.flatMap fun a =>
      (List.range 16).map fun b => agl16Image a b r

/-- Literal deduplicated list of all 320 `AGL(1, ℤ_16)` orbit images (verified subset of `z16OrbitTable`). -/
private def z16OrbitLit : List Nat := [
  183, 219, 231, 237, 366, 438, 462, 474, 732, 876, 924, 948, 1083, 1131, 1209, 1227,
  1251, 1257, 1464, 1593, 1689, 1713, 1752, 1761, 1848, 1896, 2103, 2166, 2199, 2229, 2262, 2418,
  2454, 2502, 2514, 2769, 2928, 3186, 3378, 3426, 3504, 3522, 3696, 3729, 3777, 3792, 4203, 4206,
  4269, 4329, 4332, 4398, 4458, 4524, 4653, 4833, 4836, 4908, 5004, 5028, 5283, 5538, 5769, 5793,
  5856, 6183, 6309, 6372, 6756, 6849, 6852, 7008, 7044, 7299, 7392, 7458, 7554, 7584, 8343, 8349,
  8391, 8403, 8406, 8412, 8538, 8658, 8664, 8733, 8796, 8913, 8916, 9048, 9306, 9666, 9672, 9816,
  10008, 10056, 10437, 10566, 11076, 11283, 11538, 11586, 11712, 11793, 11841, 12366, 12618, 12744, 12813, 12993,
  13512, 13698, 13704, 14016, 14088, 14343, 14529, 14598, 14784, 14913, 14916, 15108, 15168, 16443, 16686, 16698,
  16782, 16806, 16812, 16824, 16941, 17076, 17316, 17328, 17451, 17466, 17547, 17592, 17826, 17832, 17961, 18096,
  18471, 18567, 18612, 18993, 19332, 19344, 19587, 19632, 20016, 20112, 20619, 20874, 21132, 22152, 22563, 22566,
  22659, 23073, 23076, 23172, 23424, 23586, 23682, 24603, 24711, 24717, 24729, 24732, 25101, 25236, 25488, 25626,
  25986, 26631, 26757, 26769, 27024, 27153, 27396, 27408, 27651, 28032, 28161, 28176, 28683, 28686, 28803, 28809,
  29058, 29193, 29196, 29568, 29826, 29832, 30216, 30336, 32859, 32877, 32883, 32886, 33309, 33333, 33372, 33381,
  33393, 33396, 33564, 33612, 33624, 33648, 33819, 33867, 33882, 34152, 34632, 34656, 34869, 34902, 34932, 35094,
  35184, 35409, 35652, 35664, 35859, 35922, 36192, 36417, 36939, 36942, 36963, 36969, 37134, 37224, 37986, 38409,
  38664, 38688, 39174, 39264, 39939, 40032, 40224, 40989, 41238, 41493, 41541, 41748, 42003, 42051, 42264, 42561,
  43077, 44049, 44097, 44304, 45069, 45123, 45126, 45132, 45318, 46083, 46146, 46152, 46344, 46593, 46848, 47109,
  47169, 47172, 47364, 49197, 49206, 49209, 49422, 49434, 49458, 49464, 49677, 49701, 50202, 50472, 50697, 50976,
  51237, 51249, 51252, 51972, 52737, 53262, 53514, 53538, 53769, 53793, 54048, 54306, 54792, 54816, 55302, 55329,
  55809, 56064, 56322, 56352, 57366, 57372, 57606, 57618, 58116, 58386, 58392, 59136, 59652, 59664, 60432, 60672]

private theorem z16OrbitLit_sub : ∀ m ∈ z16OrbitLit, m ∈ z16OrbitTable := by decide

/-- All cross-coset 4-APs `(a, d, eMask, oMask)` in `ℤ_32` with odd step `d ∈ {1,3,5,7,9,11,13,15}`:
    each has 2 even elements (`eMask`) and 2 odd elements (`oMask`). -/
private def crossAPs32 : List (Nat × Nat × Nat × Nat) :=
  (List.range 32).flatMap fun a =>
    oddUnits16.map fun d =>
      let t0 := a
      let t1 := (t0 + d) % 32
      let t2 := (t1 + d) % 32
      let t3 := (t2 + d) % 32
      if a % 2 == 0 then
        (a, d, (1 <<< (t0 / 2)) ||| (1 <<< (t2 / 2)), (1 <<< (t1 / 2)) ||| (1 <<< (t3 / 2)))
      else
        (a, d, (1 <<< (t1 / 2)) ||| (1 <<< (t3 / 2)), (1 <<< (t0 / 2)) ||| (1 <<< (t2 / 2)))

private def forbiddenOddFor (e : Nat) : List Nat :=
  (crossAPs32.filter fun p => (e &&& p.2.2.1) == p.2.2.1).map fun p => p.2.2.2

/-- Literal forbidden odd-coset 2-bit patterns for the 3 canonical even orbits (32, 32, 30 ints). -/
private def forbOdd_b7 : List Nat :=
  [3, 132, 1032, 9, 8193, 6, 36, 384, 4098, 72, 528, 768, 2052, 24, 48, 288,
   1152, 1056, 2304, 6144, 2064, 4224, 9216, 1536, 4104, 8196, 12288, 18432, 32769, 32772, 32784, 33792]
private def forbOdd_db : List Nat :=
  [3, 18, 1032, 2049, 8193, 36, 264, 384, 12, 2052, 24, 144, 576, 288, 1152, 3072,
   96, 192, 2112, 4608, 2064, 9216, 24576, 768, 4104, 6144, 16386, 16392, 32769, 32772, 36864, 49152]
private def forbOdd_43b : List Nat :=
  [3, 18, 132, 36, 16416, 384, 12, 24, 8256, 576, 48, 1152, 3072, 32784, 4224, 1056,
   6144, 768, 8208, 16512, 33792, 4128, 4608, 8196, 9216, 12288, 16386, 32769, 32772, 32832]

private def forbOddLit (r : Nat) : List Nat :=
  if r == 0xb7 then forbOdd_b7 else if r == 0xdb then forbOdd_db else forbOdd_43b

private theorem forbOddLit_sub :
    ∀ r ∈ z16AntiOrbits, ∀ om ∈ forbOddLit r, om ∈ forbiddenOddFor r := by decide

private theorem forbOddLit_lt :
    ∀ r ∈ z16AntiOrbits, ∀ om ∈ forbOddLit r, om < 65536 := by decide

/-- Enumerate all `3^8` antipodal-free subsets of `ℤ_16` with exact size 6 using LITERAL lists. -/
private def checkZ16OrbitClassify (ms : List Nat) (orb : List Nat) : Nat → Nat → Nat → Bool
  | 0, mask, cnt => if cnt == 6 then (has4APList ms mask || orb.elem mask) else true
  | i + 1, mask, cnt =>
    if cnt > 6 || cnt + (i + 1) < 6 then true
    else if has4APList ms mask then true
    else
      checkZ16OrbitClassify ms orb i mask cnt &&
      checkZ16OrbitClassify ms orb i (mask ||| (1 <<< i)) (cnt + 1) &&
      checkZ16OrbitClassify ms orb i (mask ||| (1 <<< (i + 8))) (cnt + 1)

/-- For a fixed canonical even mask `e`, check every size-6 antipodal-free 4-AP-free odd mask `o`
    hits one of `forb` (using LITERAL lists!). -/
private def checkNoSize6Odd (ms : List Nat) (forb : List Nat) : Nat → Nat → Nat → Bool
  | 0, o, cnt => if cnt == 6 then (has4APList ms o || forb.any fun om => (o &&& om) == om) else true
  | i + 1, o, cnt =>
    if cnt > 6 || cnt + (i + 1) < 6 then true
    else if has4APList ms o then true
    else if forb.any (fun om => (o &&& om) == om) then true
    else
      checkNoSize6Odd ms forb i o cnt &&
      checkNoSize6Odd ms forb i (o ||| (1 <<< i)) (cnt + 1) &&
      checkNoSize6Odd ms forb i (o ||| (1 <<< (i + 8))) (cnt + 1)

private theorem h_z16_classify : checkZ16OrbitClassify ap4Masks16 z16OrbitLit 8 0 0 = true := by decide
private theorem h_z32_no_6_6 :
    z16AntiOrbits.all (fun e => checkNoSize6Odd ap4Masks16 (forbOddLit e) 8 0 0) = true := by decide

/-- Even/odd parity split of `subsetCard` on `Fin 32`. -/
private theorem card_z32_parity (S : Fin 32 → Bool) :
    subsetCard S =
      subsetCard (fun x : Fin 16 => S ⟨2 * x.val, by omega⟩)
      + subsetCard (fun x : Fin 16 => S ⟨2 * x.val + 1, by omega⟩) := by
  have hpart : ∀ (n : Nat) (f : Nat → Bool),
      ((List.range (2 * n)).filter f).length =
        ((List.range n).filter (fun i => f (2 * i))).length
        + ((List.range n).filter (fun i => f (2 * i + 1))).length := by
    intro n f
    induction n with
    | zero => rfl
    | succ k ih =>
      have h2 : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
      rw [h2, List.range_succ, List.range_succ, List.filter_append, List.filter_append,
          List.length_append, List.length_append, ih, List.range_succ,
          List.filter_append, List.filter_append, List.length_append, List.length_append]
      simp only [List.filter_cons, List.filter_nil]
      cases f (2 * k) <;> cases f (2 * k + 1) <;> simp <;> omega
  have hfin_range : ∀ {m : Nat} (P : Fin m → Bool),
      subsetCard P = ((List.range m).filter (fun i => if hi : i < m then P ⟨i, hi⟩ else false)).length := by
    intro m P
    unfold subsetCard
    have hmap : ∀ (L : List (Fin m)),
        (L.filter P).length = ((L.map Fin.val).filter (fun i => if hi : i < m then P ⟨i, hi⟩ else false)).length := by
      intro L
      induction L with
      | nil => rfl
      | cons a as ih =>
        simp only [List.map_cons, List.filter_cons, a.isLt, ↓reduceDIte]
        cases P a <;> simp [ih]
    rw [hmap (List.finRange m)]
    have hval : (List.finRange m).map Fin.val = List.range m := by
      apply List.ext_getElem
      · simp
      · intro i h1 h2; simp
    rw [hval]
  rw [hfin_range S, hfin_range (fun x : Fin 16 => S ⟨2 * x.val, by omega⟩),
      hfin_range (fun x : Fin 16 => S ⟨2 * x.val + 1, by omega⟩)]
  have h16 := hpart 16 (fun i => if hi : i < 32 then S ⟨i, hi⟩ else false)
  rw [h16]
  have hL : (List.range 16).filter (fun i => if hi : 2 * i < 32 then S ⟨2 * i, hi⟩ else false) =
      (List.range 16).filter (fun i => if hi : i < 16 then S ⟨2 * i, by omega⟩ else false) := by
    apply List.filter_congr
    intro i hi; have hlt : i < 16 := List.mem_range.mp hi
    have hlt2 : 2 * i < 32 := by omega
    simp [hlt, hlt2]
  have hR : (List.range 16).filter (fun i => if hi : 2 * i + 1 < 32 then S ⟨2 * i + 1, hi⟩ else false) =
      (List.range 16).filter (fun i => if hi : i < 16 then S ⟨2 * i + 1, by omega⟩ else false) := by
    apply List.filter_congr
    intro i hi; have hlt : i < 16 := List.mem_range.mp hi
    have hlt2 : 2 * i + 1 < 32 := by omega
    simp [hlt, hlt2]
  rw [hL, hR]

/-- Modular inverse on odd numbers mod 32 (`a * invOdd32 a ≡ 1 mod 32`). -/
private def invOdd32 (a : Nat) : Nat :=
  (a * a * a * a * a * a * a * a * a * a * a * a * a * a * a) % 32

private theorem invOdd32_spec :
    ∀ a ∈ oddUnits16, (a * invOdd32 a) % 32 = 1 := by
  decide

private theorem invOdd32_odd :
    ∀ a ∈ oddUnits16, invOdd32 a % 2 = 1 := by
  decide

private theorem agl16Image_bit_fwd (a b r : Nat) (ha : a ∈ oddUnits16)
    (y : Fin 16) :
    (((agl16Image a b r) >>> ((a * y.val + b) % 16)) &&& 1 == 1) =
      (((r >>> y.val) &&& 1) == 1) := by
  let target := (a * y.val + b) % 16
  have hfold : ∀ (L : List Nat) (acc : Nat),
      (((L.foldl (fun acc x => if ((r >>> x) &&& 1) == 1 then acc ||| (1 <<< ((a * x + b) % 16)) else acc) acc) >>> target) &&& 1 == 1) =
        (((acc >>> target) &&& 1 == 1) || L.any (fun x => (((r >>> x) &&& 1) == 1) && ((a * x + b) % 16 == target))) := by
    intro L
    induction L with
    | nil => intro acc; simp
    | cons x xs ih =>
      intro acc
      simp only [List.foldl_cons, List.any_cons, ih]
      cases hrx : (((r >>> x) &&& 1) == 1) with
      | true =>
        simp only [↓reduceIte, Bool.true_and]
        by_cases heq : (a * x + b) % 16 = target
        · rw [heq, bit_of_or_self]; simp
        · rw [bit_of_or_lt (Ne.symm heq)]
          have hb_ne : ((a * x + b) % 16 == target) = false := beq_false_of_ne heq
          simp [hb_ne]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and, Bool.false_or]
  unfold agl16Image
  rw [hfold (List.range 16) 0]
  have hz : ((0 >>> target) &&& 1 == 1) = false := by
    rw [Nat.zero_shiftRight, Nat.zero_and]; decide
  rw [hz, Bool.false_or]
  have hinv16 : (a * invOdd32 a) % 16 = 1 := by
    have h32 := invOdd32_spec a ha; omega
  have hinj : ∀ x < 16, (a * x + b) % 16 = target → x = y.val := by
    intro x hx hax
    have hax_eq : (a * x) % 16 = (a * y.val) % 16 :=
      mod_add_cancel (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (d := b) (by
        rw [Nat.mod_add_mod, Nat.mod_add_mod]; exact hax)
    have hmul : (invOdd32 a * (a * x)) % 16 = (invOdd32 a * (a * y.val)) % 16 := by
      rw [Nat.mul_mod (invOdd32 a), hax_eq, ← Nat.mul_mod]
    have hL : (invOdd32 a * (a * x)) % 16 = x := by
      rw [← Nat.mul_assoc, Nat.mul_comm (invOdd32 a) a, Nat.mul_mod (a * invOdd32 a), hinv16,
          Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt hx]
    have hR : (invOdd32 a * (a * y.val)) % 16 = y.val := by
      rw [← Nat.mul_assoc, Nat.mul_comm (invOdd32 a) a, Nat.mul_mod (a * invOdd32 a), hinv16,
          Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt y.isLt]
    omega
  cases hry : (((r >>> y.val) &&& 1) == 1) with
  | true =>
    rw [List.any_eq_true]
    exact ⟨y.val, List.mem_range.mpr y.isLt, by rw [hry]; simp [target]⟩
  | false =>
    cases hany : (List.range 16).any (fun x => (((r >>> x) &&& 1) == 1) && ((a * x + b) % 16 == target)) with
    | false => rfl
    | true =>
      exfalso
      rw [List.any_eq_true] at hany
      obtain ⟨x, hx_mem, hxc⟩ := hany
      simp only [Bool.and_eq_true, beq_iff_eq] at hxc
      have hx_eq := hinj x (List.mem_range.mp hx_mem) hxc.2
      rw [hx_eq] at hxc
      have : (((r >>> y.val) &&& 1) == 1) = true := beq_iff_eq.mpr hxc.1
      rw [hry] at this; cases this

/-- Reusable ternary size-6 soundness with monotone early pruning `Q` and leaf predicate `P` on `ℤ_16`. -/
private theorem ternary16_exact6_pruned (P Q : Nat → Bool)
    (hQ_mono : ∀ m1 m2 : Nat,
      (∀ x : Fin 16, ((m1 >>> x.val) &&& 1 == 1) = true → ((m2 >>> x.val) &&& 1 == 1) = true) →
      Q m1 = true → Q m2 = true)
    (hQP : ∀ m : Nat, Q m = true → P m = true)
    (f : Nat → Nat → Nat → Bool)
    (hf0 : ∀ mask cnt, f 0 mask cnt = if cnt == 6 then P mask else true)
    (hfs : ∀ i mask cnt, f (i + 1) mask cnt = true →
      (cnt > 6 ∨ cnt + (i + 1) < 6) ∨ Q mask = true ∨
      (f i mask cnt = true ∧ f i (mask ||| (1 <<< i)) (cnt + 1) = true ∧ f i (mask ||| (1 <<< (i + 8))) (cnt + 1) = true))
    (hchk : f 8 0 0 = true)
    (S : Fin 16 → Bool) (hanti : AntipodalFree 8 S) (hcard : subsetCard S = 6) :
    ∃ mask : Nat, (∀ x : Fin 16, ((mask >>> x.val) &&& 1 == 1) = S x) ∧ P mask = true := by
  have hdone0 : doneCnt (n := 8) S 0 = 6 := by
    rw [← hcard]; unfold doneCnt subsetCard; congr 1
    apply List.filter_congr; intro x _
    have hd : inDoneB 8 0 x.val = true := (inDoneB_iff 8 0 x.val).mpr (by have := x.isLt; omega)
    simp [hd]
  have hdone8 : doneCnt (n := 8) S 8 = 0 := by
    unfold doneCnt
    have hnil : (List.finRange 16).filter (fun x => S x && inDoneB 8 8 x.val) = [] := by
      rw [List.filter_eq_nil_iff]; intro x _
      have hd : inDoneB 8 8 x.val = false := by
        cases h : inDoneB 8 8 x.val
        · rfl
        · exfalso; have := (inDoneB_iff 8 8 x.val).mp h; have := x.isLt; omega
      simp [hd]
    rw [hnil]; rfl
  have hbounds : ∀ j, j ≤ 8 → doneCnt (n := 8) S j ≤ 6 ∧ 6 ≤ doneCnt (n := 8) S j + j := by
    intro j
    induction j with
    | zero => intro _; omega
    | succ j' ihj =>
      intro hj'
      have hprev := ihj (by omega)
      have hst := doneCnt_step (n := 8) S j' (by omega)
      have hna := hanti ⟨j', by omega⟩
      have hant : antipode 8 ⟨j', by omega⟩ = ⟨j' + 8, by omega⟩ := by
        apply Fin.ext; simp only [antipode]; exact Nat.mod_eq_of_lt (by omega)
      rw [hant] at hna
      cases h1 : S ⟨j', by omega⟩ <;> cases h2 : S ⟨j' + 8, by omega⟩
      · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at hst; omega
      · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at hst; omega
      · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at hst; omega
      · exfalso; exact hna ⟨h1, h2⟩
  let fullMask : Nat := (List.finRange 16).foldl (fun acc x => if S x then acc ||| (1 <<< x.val) else acc) 0
  have hfull_match : ∀ x : Fin 16, ((fullMask >>> x.val) &&& 1 == 1) = S x := by
    intro x
    have hfold : ∀ (L : List (Fin 16)) (acc : Nat),
        (((L.foldl (fun acc y => if S y then acc ||| (1 <<< y.val) else acc) acc) >>> x.val) &&& 1 == 1) =
          (((acc >>> x.val) &&& 1 == 1) || L.any (fun y => S y && (y.val == x.val))) := by
      intro L
      induction L with
      | nil => intro acc; simp
      | cons y ys ih =>
        intro acc
        simp only [List.foldl_cons, List.any_cons, ih]
        cases hSy : S y with
        | false => simp
        | true =>
          simp only [↓reduceIte, Bool.true_and]
          by_cases hyx : y.val = x.val
          · rw [hyx, bit_of_or_self]; simp
          · rw [bit_of_or_lt (Ne.symm hyx)]
            have hne : (y.val == x.val) = false := beq_false_of_ne hyx
            simp [hne]
    dsimp only [fullMask]
    rw [hfold (List.finRange 16) 0]
    have hz : ((0 >>> x.val) &&& 1 == 1) = false := by
      rw [Nat.zero_shiftRight, Nat.zero_and]; decide
    rw [hz, Bool.false_or]
    cases hSx : S x with
    | true =>
      rw [List.any_eq_true]
      exact ⟨x, List.mem_finRange x, by simp [hSx]⟩
    | false =>
      cases hany : (List.finRange 16).any (fun y => S y && (y.val == x.val)) with
      | false => rfl
      | true =>
        exfalso; rw [List.any_eq_true] at hany
        obtain ⟨y, _, hy⟩ := hany
        simp only [Bool.and_eq_true, beq_iff_eq] at hy
        have : y = x := Fin.ext hy.2
        rw [this, hSx] at hy; cases hy.1
  have hrec : ∀ k mask cnt, k ≤ 8 →
      (∀ x : Fin 16, ((mask >>> x.val) &&& 1 == 1) = (S x && inDoneB 8 k x.val)) →
      cnt = doneCnt (n := 8) S k → f k mask cnt = true →
      ∃ mfin : Nat, (∀ x : Fin 16, ((mfin >>> x.val) &&& 1 == 1) = S x) ∧ P mfin = true := by
    intro k
    induction k with
    | zero =>
      intro mask cnt _ hmatch hcnt hc
      rw [hf0] at hc
      have hc6 : (cnt == 6) = true := beq_iff_eq.mpr (by omega)
      simp only [hc6, ↓reduceIte] at hc
      refine ⟨mask, ?_, hc⟩
      intro x; rw [hmatch x]
      have hd : inDoneB 8 0 x.val = true := (inDoneB_iff 8 0 x.val).mpr (by have := x.isLt; omega)
      simp [hd]
    | succ i ih =>
      intro mask cnt hik hmatch hcnt hc
      have hbi := hbounds (i + 1) hik
      have hbr := hfs i mask cnt hc
      rcases hbr with hbad | hqm | ⟨hc0, hc1, hc2⟩
      · omega
      · refine ⟨fullMask, hfull_match, hQP fullMask (hQ_mono mask fullMask ?_ hqm)⟩
        intro x hx; rw [hfull_match x]; rw [hmatch x] at hx; exact (Bool.and_eq_true _ _ |>.mp hx).1
      · have hst := doneCnt_step (n := 8) S i (by omega)
        have hna := hanti ⟨i, by omega⟩
        have hant : antipode 8 ⟨i, by omega⟩ = ⟨i + 8, by omega⟩ := by
          apply Fin.ext; simp only [antipode]; exact Nat.mod_eq_of_lt (by omega)
        rw [hant] at hna
        cases hSi : S ⟨i, by omega⟩ <;> cases hSin : S ⟨i + 8, by omega⟩
        · apply ih mask cnt (by omega) _ (by rw [hst, hSi, hSin]; simp only [Bool.false_eq_true, ↓reduceIte]; omega) hc0
          intro x; rw [hmatch x]
          by_cases h1 : x.val = i
          · have hx_eq : x = ⟨i, by omega⟩ := Fin.ext h1
            rw [hx_eq, hSi]; rfl
          · by_cases h2 : x.val = i + 8
            · have hx_eq : x = ⟨i + 8, by omega⟩ := Fin.ext h2
              rw [hx_eq, hSin]; rfl
            · have heq : inDoneB 8 (i + 1) x.val = inDoneB 8 i x.val :=
                Bool.eq_iff_iff.mpr (by simp only [inDoneB_iff]; omega)
              rw [heq]
        · apply ih (mask ||| (1 <<< (i + 8))) (cnt + 1) (by omega) _ (by rw [hst, hSi, hSin]; simp only [Bool.false_eq_true, ↓reduceIte]; omega) hc2
          intro x
          by_cases h2 : x.val = i + 8
          · have hx_eq : x = ⟨i + 8, by omega⟩ := Fin.ext h2
            rw [hx_eq, bit_of_or_self, hSin]
            have hd : inDoneB 8 i (i + 8) = true := (inDoneB_iff 8 i (i + 8)).mpr (by omega)
            simp [hd]
          · rw [bit_of_or_lt h2, hmatch x]
            by_cases h1 : x.val = i
            · have hx_eq : x = ⟨i, by omega⟩ := Fin.ext h1
              rw [hx_eq, hSi]; rfl
            · have heq : inDoneB 8 (i + 1) x.val = inDoneB 8 i x.val :=
                Bool.eq_iff_iff.mpr (by simp only [inDoneB_iff]; omega)
              rw [heq]
        · apply ih (mask ||| (1 <<< i)) (cnt + 1) (by omega) _ (by rw [hst, hSi, hSin]; simp only [Bool.false_eq_true, ↓reduceIte]; omega) hc1
          intro x
          by_cases h1 : x.val = i
          · have hx_eq : x = ⟨i, by omega⟩ := Fin.ext h1
            rw [hx_eq, bit_of_or_self, hSi]
            have hd : inDoneB 8 i i = true := (inDoneB_iff 8 i i).mpr (by omega)
            simp [hd]
          · rw [bit_of_or_lt h1, hmatch x]
            by_cases h2 : x.val = i + 8
            · have hx_eq : x = ⟨i + 8, by omega⟩ := Fin.ext h2
              rw [hx_eq, hSin]; rfl
            · have heq : inDoneB 8 (i + 1) x.val = inDoneB 8 i x.val :=
                Bool.eq_iff_iff.mpr (by simp only [inDoneB_iff]; omega)
              rw [heq]
        · exfalso; exact hna ⟨hSi, hSin⟩
  exact hrec 8 0 0 (Nat.le_refl 8) (by
    intro x
    have hd : inDoneB 8 8 x.val = false := by
      cases h : inDoneB 8 8 x.val
      · rfl
      · exfalso; have := (inDoneB_iff 8 8 x.val).mp h; have := x.isLt; omega
    simp [hd]) hdone8.symm hchk

private theorem and_pat_mono16 {pat m1 m2 : Nat} (hpat : pat < 65536)
    (hsub : ∀ x : Fin 16, ((m1 >>> x.val) &&& 1 == 1) = true → ((m2 >>> x.val) &&& 1 == 1) = true)
    (h1 : (m1 &&& pat) == pat) : (m2 &&& pat) == pat := by
  rw [beq_iff_eq]
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_and]
  cases hpk : pat.testBit k with
  | false => simp
  | true =>
    have hk16 : k < 16 := by
      by_cases hlt : k < 16
      · exact hlt
      · exfalso
        have hp : 2 ^ 16 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow] at hpk
        have hdiv : pat / 2 ^ k = 0 := Nat.div_eq_of_lt (by omega)
        rw [hdiv] at hpk; cases hpk
    have hb1 : ((m1 >>> k) &&& 1 == 1) = true := bit_of_and_eq h1 hpk
    have hb2 : ((m2 >>> k) &&& 1 == 1) = true := hsub ⟨k, hk16⟩ hb1
    have hm2 : m2.testBit k = true := by simpa [Nat.testBit, Nat.and_one_is_mod] using hb2
    simp [hm2]

/-- **Exact Upper Bound `α_4^anti(ℤ_32) ≤ 11`** via 3-orbit `AGL(1, ℤ_16)` parity reduction. -/
theorem anti_upper_Z32 : AntiUpperBound 16 11 (by decide) := by
  intro S hfree hanti
  let E : Fin 16 → Bool := fun x => S ⟨2 * x.val, by omega⟩
  let O : Fin 16 → Bool := fun x => S ⟨2 * x.val + 1, by omega⟩
  have hE_free : (cyclicGroup 16 (by decide)).AP4Free E := by
    intro ⟨a, d, h0, h1, h2, h3, d01, d02, d03, d12, d13, d23⟩
    apply hfree
    refine ⟨⟨2 * a.val, by omega⟩, ⟨2 * d.val, by omega⟩, ?_⟩
    simp only [cyclicGroup] at h0 h1 h2 h3 d01 d02 d03 d12 d13 d23 ⊢
    have e1 : (2 * a.val + 2 * d.val) % 32 = 2 * ((a.val + d.val) % 16) := by omega
    have e2 : ((2 * a.val + 2 * d.val) % 32 + 2 * d.val) % 32 =
        2 * (((a.val + d.val) % 16 + d.val) % 16) := by omega
    have e3 : (((2 * a.val + 2 * d.val) % 32 + 2 * d.val) % 32 + 2 * d.val) % 32 =
        2 * ((((a.val + d.val) % 16 + d.val) % 16 + d.val) % 16) := by omega
    refine ⟨h0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have : (⟨(2 * a.val + 2 * d.val) % 32, by omega⟩ : Fin 32) =
        ⟨2 * ((a.val + d.val) % 16), by omega⟩ := Fin.ext e1
      rw [this]; exact h1
    · have : (⟨((2 * a.val + 2 * d.val) % 32 + 2 * d.val) % 32, by omega⟩ : Fin 32) =
        ⟨2 * (((a.val + d.val) % 16 + d.val) % 16), by omega⟩ := Fin.ext e2
      rw [this]; exact h2
    · have : (⟨(((2 * a.val + 2 * d.val) % 32 + 2 * d.val) % 32 + 2 * d.val) % 32, by omega⟩ : Fin 32) =
        ⟨2 * ((((a.val + d.val) % 16 + d.val) % 16 + d.val) % 16), by omega⟩ := Fin.ext e3
      rw [this]; exact h3
    · intro h; apply d01; apply Fin.ext; have hv := congrArg Fin.val h; dsimp only at hv ⊢; omega
    · intro h; apply d02; apply Fin.ext; have hv := congrArg Fin.val h; dsimp only at hv ⊢; omega
    · intro h; apply d03; apply Fin.ext; have hv := congrArg Fin.val h; dsimp only at hv ⊢; omega
    · intro h; apply d12; apply Fin.ext; have hv := congrArg Fin.val h; dsimp only at hv ⊢; omega
    · intro h; apply d13; apply Fin.ext; have hv := congrArg Fin.val h; dsimp only at hv ⊢; omega
    · intro h; apply d23; apply Fin.ext; have hv := congrArg Fin.val h; dsimp only at hv ⊢; omega
  have hO_free : (cyclicGroup 16 (by decide)).AP4Free O := by
    intro ⟨a, d, h0, h1, h2, h3, d01, d02, d03, d12, d13, d23⟩
    apply hfree
    refine ⟨⟨2 * a.val + 1, by omega⟩, ⟨2 * d.val, by omega⟩, ?_⟩
    simp only [cyclicGroup] at h0 h1 h2 h3 d01 d02 d03 d12 d13 d23 ⊢
    have e1 : (2 * a.val + 1 + 2 * d.val) % 32 = 2 * ((a.val + d.val) % 16) + 1 := by omega
    have e2 : ((2 * a.val + 1 + 2 * d.val) % 32 + 2 * d.val) % 32 =
        2 * (((a.val + d.val) % 16 + d.val) % 16) + 1 := by omega
    have e3 : (((2 * a.val + 1 + 2 * d.val) % 32 + 2 * d.val) % 32 + 2 * d.val) % 32 =
        2 * ((((a.val + d.val) % 16 + d.val) % 16 + d.val) % 16) + 1 := by omega
    refine ⟨h0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have : (⟨(2 * a.val + 1 + 2 * d.val) % 32, by omega⟩ : Fin 32) =
        ⟨2 * ((a.val + d.val) % 16) + 1, by omega⟩ := Fin.ext e1
      rw [this]; exact h1
    · have : (⟨((2 * a.val + 1 + 2 * d.val) % 32 + 2 * d.val) % 32, by omega⟩ : Fin 32) =
        ⟨2 * (((a.val + d.val) % 16 + d.val) % 16) + 1, by omega⟩ := Fin.ext e2
      rw [this]; exact h2
    · have : (⟨(((2 * a.val + 1 + 2 * d.val) % 32 + 2 * d.val) % 32 + 2 * d.val) % 32, by omega⟩ : Fin 32) =
        ⟨2 * ((((a.val + d.val) % 16 + d.val) % 16 + d.val) % 16) + 1, by omega⟩ := Fin.ext e3
      rw [this]; exact h3
    · intro h; apply d01; apply Fin.ext; have hv := congrArg Fin.val h; dsimp only at hv ⊢; omega
    · intro h; apply d02; apply Fin.ext; have hv := congrArg Fin.val h; dsimp only at hv ⊢; omega
    · intro h; apply d03; apply Fin.ext; have hv := congrArg Fin.val h; dsimp only at hv ⊢; omega
    · intro h; apply d12; apply Fin.ext; have hv := congrArg Fin.val h; dsimp only at hv ⊢; omega
    · intro h; apply d13; apply Fin.ext; have hv := congrArg Fin.val h; dsimp only at hv ⊢; omega
    · intro h; apply d23; apply Fin.ext; have hv := congrArg Fin.val h; dsimp only at hv ⊢; omega
  have hE_anti : AntipodalFree 8 E := by
    intro x ⟨h1, h2⟩
    apply hanti ⟨2 * x.val, by omega⟩
    have hant : antipode 16 ⟨2 * x.val, by omega⟩ = ⟨2 * (antipode 8 x).val, by omega⟩ := by
      apply Fin.ext; simp only [antipode]; omega
    rw [hant]; exact ⟨h1, h2⟩
  have hO_anti : AntipodalFree 8 O := by
    intro x ⟨h1, h2⟩
    apply hanti ⟨2 * x.val + 1, by omega⟩
    have hant : antipode 16 ⟨2 * x.val + 1, by omega⟩ = ⟨2 * (antipode 8 x).val + 1, by omega⟩ := by
      apply Fin.ext; simp only [antipode]; omega
    rw [hant]; exact ⟨h1, h2⟩
  have hE_le : subsetCard E ≤ 6 := anti_upper_Z16 E hE_free hE_anti
  have hO_le : subsetCard O ≤ 6 := anti_upper_Z16 O hO_free hO_anti
  rw [card_z32_parity S]
  change subsetCard E + subsetCard O ≤ 11
  by_cases h12 : subsetCard E = 6 ∧ subsetCard O = 6
  · exfalso
    obtain ⟨hE6, hO6⟩ := h12
    have hmono_tbl : ∀ m1 m2 : Nat,
        (∀ x : Fin 16, ((m1 >>> x.val) &&& 1 == 1) = true → ((m2 >>> x.val) &&& 1 == 1) = true) →
        has4APList ap4Masks16 m1 = true → has4APList ap4Masks16 m2 = true := by
      intro m1 m2 hsub hm1
      unfold has4APList at hm1 ⊢
      rw [List.any_eq_true] at hm1 ⊢
      obtain ⟨p, hp_mem, hand1⟩ := hm1
      exact ⟨p, hp_mem, and_pat_mono16 (ap4Masks16_lt p hp_mem) hsub hand1⟩
    -- 1. Classify E into one of the 3 canonical AGL(1, Z_16) orbits via h_z16_classify!
    obtain ⟨mE, hmE_match, hcls⟩ := ternary16_exact6_pruned
      (fun m => has4APList ap4Masks16 m || z16OrbitLit.elem m)
      (fun m => has4APList ap4Masks16 m)
      hmono_tbl
      (fun m hm => by simp [hm])
      (checkZ16OrbitClassify ap4Masks16 z16OrbitLit)
      (fun _ _ => rfl)
      (fun i mask cnt hc => by
        simp only [checkZ16OrbitClassify] at hc
        by_cases h1 : cnt > 6 ∨ cnt + (i + 1) < 6
        · exact Or.inl h1
        · have hb1 : (decide (cnt > 6) || decide (cnt + (i + 1) < 6)) = false := by
            have ha : decide (cnt > 6) = false := decide_eq_false (by omega)
            have hb : decide (cnt + (i + 1) < 6) = false := decide_eq_false (by omega)
            simp [ha, hb]
          simp only [hb1, Bool.false_eq_true, ↓reduceIte] at hc
          cases hq : has4APList ap4Masks16 mask with
          | true => exact Or.inr (Or.inl rfl)
          | false =>
            simp only [hq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hc
            exact Or.inr (Or.inr ⟨hc.1.1, hc.1.2, hc.2⟩))
      h_z16_classify E hE_anti hE6
    rw [Bool.or_eq_true] at hcls
    cases hcls with
    | inl h4ap =>
      exact hE_free (has4APList_sound (by decide) ap4Masks16 ap4Masks16_sub E
        (fun x hx => by rw [← hmE_match x]; exact hx) h4ap)
    | inr horb =>
      have hmE_mem : mE ∈ z16OrbitTable := z16OrbitLit_sub mE (List.mem_of_elem_eq_true horb)
      unfold z16OrbitTable at hmE_mem
      rw [List.mem_flatMap] at hmE_mem
      obtain ⟨r, hr_mem, ha_fm⟩ := hmE_mem
      rw [List.mem_flatMap] at ha_fm
      obtain ⟨a, ha_mem, hb_mp⟩ := ha_fm
      rw [List.mem_map] at hb_mp
      obtain ⟨b, hb_mem, hmE_eq⟩ := hb_mp
      have hb_lt : b < 16 := List.mem_range.mp hb_mem
      have hinv32 : (a * invOdd32 a) % 32 = 1 := invOdd32_spec a ha_mem
      have ha_odd : a % 2 = 1 := by
        simp only [oddUnits16, List.mem_cons, List.not_mem_nil, or_false] at ha_mem
        rcases ha_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      -- 2. Pull back S along the Z_32 affine automorphism phi(z) = (a * z + 2 * b) % 32!
      let phi (z : Nat) : Fin 32 := ⟨(a * z + 2 * b) % 32, Nat.mod_lt _ (by decide)⟩
      let S' : Fin 32 → Bool := fun z => S (phi z.val)
      let O' : Fin 16 → Bool := fun y => S' ⟨2 * y.val + 1, by omega⟩
      have hS'_even : ∀ y : Fin 16, S' ⟨2 * y.val, by omega⟩ = (((r >>> y.val) &&& 1) == 1) := by
        intro y
        dsimp only [S', phi]
        have h2eq : (a * (2 * y.val) + 2 * b) % 32 = 2 * ((a * y.val + b) % 16) := by
          have : a * (2 * y.val) + 2 * b = 2 * (a * y.val + b) := by
            rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm a 2, Nat.mul_assoc]
          rw [this]; omega
        have hfin : (⟨(a * (2 * y.val) + 2 * b) % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32) =
            ⟨2 * ((a * y.val + b) % 16), by omega⟩ := Fin.ext h2eq
        rw [hfin]
        change E ⟨(a * y.val + b) % 16, Nat.mod_lt _ (by decide)⟩ = (((r >>> y.val) &&& 1) == 1)
        rw [← hmE_match ⟨(a * y.val + b) % 16, Nat.mod_lt _ (by decide)⟩, ← hmE_eq]
        exact agl16Image_bit_fwd a b r ha_mem y
      have hS'_free : (cyclicGroup 32 (by decide)).AP4Free S' := by
        intro ⟨u, d, h0, h1, h2, h3, d01, d02, d03, d12, d13, d23⟩
        apply hfree
        let u' : Fin (2 * 16) := phi u.val
        let d' : Fin (2 * 16) := ⟨(a * d.val) % 32, Nat.mod_lt _ (by decide)⟩
        have hstep : ∀ v : Nat, phi ((v + d.val) % 32) = (cyclicGroup (2 * 16) (by decide)).mul (phi v) d' := by
          intro v
          apply Fin.ext; simp only [phi, d', cyclicGroup]
          rw [Nat.add_mod (a * ((v + d.val) % 32)), Nat.mul_mod a, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod,
              Nat.mul_add]
          change (a * v + a * d.val + 2 * b) % 32 = ((a * v + 2 * b) % 32 + a * d.val % 32) % 32
          rw [← Nat.add_mod]; congr 1; omega
        have ht1 : phi ((u.val + d.val) % 32) = (cyclicGroup (2 * 16) (by decide)).mul u' d' := hstep u.val
        have ht2 : phi (((u.val + d.val) % 32 + d.val) % 32) =
            (cyclicGroup (2 * 16) (by decide)).mul ((cyclicGroup (2 * 16) (by decide)).mul u' d') d' := by
          rw [hstep, ht1]
        have ht3 : phi ((((u.val + d.val) % 32 + d.val) % 32 + d.val) % 32) =
            (cyclicGroup (2 * 16) (by decide)).mul ((cyclicGroup (2 * 16) (by decide)).mul ((cyclicGroup (2 * 16) (by decide)).mul u' d') d') d' := by
          rw [hstep, ht2]
        have hphi_inj : ∀ x y : Fin 32, phi x.val = phi y.val → x = y := by
          intro x y hxy
          have hv : (a * x.val + 2 * b) % 32 = (a * y.val + 2 * b) % 32 := congrArg Fin.val hxy
          have hax : (a * x.val) % 32 = (a * y.val) % 32 :=
            mod_add_cancel (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (d := 2 * b) (by
              rw [Nat.mod_add_mod, Nat.mod_add_mod]; exact hv)
          have hmul : (invOdd32 a * (a * x.val)) % 32 = (invOdd32 a * (a * y.val)) % 32 := by
            rw [Nat.mul_mod (invOdd32 a), hax, ← Nat.mul_mod]
          have hL : (invOdd32 a * (a * x.val)) % 32 = x.val := by
            rw [← Nat.mul_assoc, Nat.mul_comm (invOdd32 a) a, Nat.mul_mod (a * invOdd32 a), hinv32,
                Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt x.isLt]
          have hR : (invOdd32 a * (a * y.val)) % 32 = y.val := by
            rw [← Nat.mul_assoc, Nat.mul_comm (invOdd32 a) a, Nat.mul_mod (a * invOdd32 a), hinv32,
                Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt y.isLt]
          apply Fin.ext; omega
        refine ⟨u', d', h0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [← ht1]; exact h1
        · rw [← ht2]; exact h2
        · rw [← ht3]; exact h3
        · intro e; rw [← ht1] at e; exact d01 (hphi_inj _ _ e)
        · intro e; rw [← ht2] at e; exact d02 (hphi_inj _ _ e)
        · intro e; rw [← ht3] at e; exact d03 (hphi_inj _ _ e)
        · intro e; rw [← ht2, ← ht1] at e; exact d12 (hphi_inj _ _ e)
        · intro e; rw [← ht3, ← ht1] at e; exact d13 (hphi_inj _ _ e)
        · intro e; rw [← ht3, ← ht2] at e; exact d23 (hphi_inj _ _ e)
      have hO'_anti : AntipodalFree 8 O' := by
        intro y ⟨hy1, hy2⟩
        apply hanti (phi (2 * y.val + 1))
        have hant : antipode 16 (phi (2 * y.val + 1)) = phi (2 * (antipode 8 y).val + 1) := by
          apply Fin.ext; simp only [antipode, phi]
          change ((a * (2 * y.val + 1) + 2 * b) % 32 + 16) % 32 =
              (a * (2 * ((y.val + 8) % 16) + 1) + 2 * b) % 32
          have h16 : (a * 16) % 32 = 16 := by omega
          have hdiff : (2 * ((y.val + 8) % 16) + 1) % 32 = (2 * y.val + 1 + 16) % 32 := by omega
          calc ((a * (2 * y.val + 1) + 2 * b) % 32 + 16) % 32
              = ((a * (2 * y.val + 1) + 2 * b) % 32 + (a * 16) % 32) % 32 := by rw [h16]
            _ = (a * (2 * y.val + 1) + 2 * b + a * 16) % 32 := (Nat.add_mod _ _ _).symm
            _ = (a * (2 * y.val + 1 + 16) + 2 * b) % 32 := by
                congr 1; rw [Nat.mul_add a (2 * y.val + 1) 16]; omega
            _ = ((a * (2 * y.val + 1 + 16)) % 32 + (2 * b) % 32) % 32 := Nat.add_mod _ _ _
            _ = ((a % 32 * ((2 * y.val + 1 + 16) % 32)) % 32 + (2 * b) % 32) % 32 := by rw [Nat.mul_mod]
            _ = ((a % 32 * ((2 * ((y.val + 8) % 16) + 1) % 32)) % 32 + (2 * b) % 32) % 32 := by rw [← hdiff]
            _ = ((a * (2 * ((y.val + 8) % 16) + 1)) % 32 + (2 * b) % 32) % 32 := by rw [← Nat.mul_mod]
            _ = (a * (2 * ((y.val + 8) % 16) + 1) + 2 * b) % 32 := (Nat.add_mod _ _ _).symm
        rw [hant]; exact ⟨hy1, hy2⟩
      have hO'_card : subsetCard O' = 6 := by
        let f : Fin 16 → Fin 16 := fun y => ⟨((a * (2 * y.val + 1) + 2 * b) % 32) / 2, by omega⟩
        let g : Fin 16 → Fin 16 := fun x => ⟨((invOdd32 a * (2 * x.val + 1 + 32 - 2 * b)) % 32) / 2, by omega⟩
        have hinv_odd : invOdd32 a % 2 = 1 := invOdd32_odd a ha_mem
        have hodd_mul : ∀ u v : Nat, u % 2 = 1 → v % 2 = 1 → (u * v) % 2 = 1 := by
          intro u v hu hv; rw [Nat.mul_mod, hu, hv]
        have hodd_f : ∀ y : Fin 16, (a * (2 * y.val + 1) + 2 * b) % 32 % 2 = 1 := by
          intro y
          have h32_2 : (a * (2 * y.val + 1) + 2 * b) % 32 % 2 = (a * (2 * y.val + 1) + 2 * b) % 2 := by omega
          rw [h32_2, Nat.add_mod, hodd_mul a (2 * y.val + 1) ha_odd (by omega)]
          omega
        have hodd_g : ∀ x : Fin 16, (invOdd32 a * (2 * x.val + 1 + 32 - 2 * b)) % 32 % 2 = 1 := by
          intro x
          have h32_2 : (invOdd32 a * (2 * x.val + 1 + 32 - 2 * b)) % 32 % 2 =
              (invOdd32 a * (2 * x.val + 1 + 32 - 2 * b)) % 2 := by omega
          rw [h32_2]
          exact hodd_mul (invOdd32 a) (2 * x.val + 1 + 32 - 2 * b) hinv_odd (by omega)
        have hO'_eq : ∀ y : Fin 16, O' y = O (f y) := by
          intro y; dsimp only [O', O, S', phi, f]
          congr 1; apply Fin.ext; dsimp only; have ho := hodd_f y; omega
        have hgf : ∀ y : Fin 16, g (f y) = y := by
          intro y; apply Fin.ext; simp only [f, g]
          have ho := hodd_f y
          have h2f : 2 * ((a * (2 * y.val + 1) + 2 * b) % 32 / 2) + 1 = (a * (2 * y.val + 1) + 2 * b) % 32 := by omega
          rw [h2f]
          have hmod : ((a * (2 * y.val + 1) + 2 * b) % 32 + 32 - 2 * b) % 32 = (a * (2 * y.val + 1)) % 32 := by omega
          rw [Nat.mul_mod (invOdd32 a), hmod, ← Nat.mul_mod, ← Nat.mul_assoc,
              Nat.mul_comm (invOdd32 a) a, Nat.mul_mod (a * invOdd32 a), hinv32,
              Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt (by have := y.isLt; omega)]
          omega
        have hfg : ∀ x : Fin 16, f (g x) = x := by
          intro x; apply Fin.ext; simp only [f, g]
          have ho := hodd_g x
          have h2g : 2 * ((invOdd32 a * (2 * x.val + 1 + 32 - 2 * b)) % 32 / 2) + 1 =
              (invOdd32 a * (2 * x.val + 1 + 32 - 2 * b)) % 32 := by omega
          rw [h2g, Nat.add_mod, Nat.mul_mod a, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod,
              ← Nat.mul_assoc, Nat.add_mod (a * invOdd32 a * _), Nat.mul_mod (a * invOdd32 a),
              hinv32, Nat.one_mul, Nat.mod_mod, ← Nat.add_mod]
          have : (2 * x.val + 1 + 32 - 2 * b + 2 * b) % 32 = 2 * x.val + 1 := by
            have := x.isLt; omega
          rw [this]; omega
        have hlen_sub : ∀ (A B : List (Fin 16)), A.Nodup → (∀ x ∈ A, x ∈ B) → A.length ≤ B.length := by
          intro A
          induction A with
          | nil => intro _ _ _; exact Nat.zero_le _
          | cons u us ihA =>
            intro B hndA hsA
            have hu := (List.nodup_cons.mp hndA).1
            have hus := (List.nodup_cons.mp hndA).2
            have huB : u ∈ B := hsA u (List.mem_cons_self ..)
            have h1 := ihA (B.erase u) hus (fun z hz =>
              (List.mem_erase_of_ne (fun e => hu (by rw [← e]; exact hz))).mpr (hsA z (List.mem_cons_of_mem u hz)))
            have h2 := List.length_erase_of_mem huB
            have hpos : 1 ≤ B.length := by cases B with | nil => simp at huB | cons _ _ => simp
            simp only [List.length_cons]; omega
        have hmap_nd : ∀ (hfun hinv : Fin 16 → Fin 16), (∀ z, hinv (hfun z) = z) →
            ∀ L : List (Fin 16), L.Nodup → (L.map hfun).Nodup := by
          intro hfun hinv hlinv L
          induction L with
          | nil => intro _; exact List.nodup_nil
          | cons u us ihL =>
            intro hnd; refine List.nodup_cons.mpr ⟨?_, ihL (List.nodup_cons.mp hnd).2⟩
            intro hmem; rw [List.mem_map] at hmem
            obtain ⟨v, hv, hfv⟩ := hmem
            have huv : v = u := by
              calc v = hinv (hfun v) := (hlinv v).symm
                   _ = hinv (hfun u) := congrArg hinv hfv
                   _ = u := hlinv u
            exact (List.nodup_cons.mp hnd).1 (huv ▸ hv)
        have hbij : subsetCard O' = subsetCard O := by
          unfold subsetCard
          have hle1 : ((List.finRange 16).filter O').length ≤ ((List.finRange 16).filter O).length := by
            have hnd1 := hmap_nd f g hgf _ (nodup_filter_local O' (List.nodup_finRange 16))
            have hsub : ∀ x ∈ ((List.finRange 16).filter O').map f, x ∈ (List.finRange 16).filter O := by
              intro x hx; rw [List.mem_map] at hx; obtain ⟨y, hy, rfl⟩ := hx
              rw [List.mem_filter] at hy ⊢; exact ⟨List.mem_finRange _, by rw [← hO'_eq y]; exact hy.2⟩
            simpa using hlen_sub _ _ hnd1 hsub
          have hle2 : ((List.finRange 16).filter O).length ≤ ((List.finRange 16).filter O').length := by
            have hnd2 := hmap_nd g f hfg _ (nodup_filter_local O (List.nodup_finRange 16))
            have hsub : ∀ x ∈ ((List.finRange 16).filter O).map g, x ∈ (List.finRange 16).filter O' := by
              intro x hx; rw [List.mem_map] at hx; obtain ⟨y, hy, rfl⟩ := hx
              rw [List.mem_filter] at hy ⊢; exact ⟨List.mem_finRange _, by rw [hO'_eq (g y), hfg y]; exact hy.2⟩
            simpa using hlen_sub _ _ hnd2 hsub
          omega
        rw [hbij, hO6]
      -- 3. Apply h_z32_no_6_6 at canonical orbit representative `r`!
      have hchk_r : checkNoSize6Odd ap4Masks16 (forbOddLit r) 8 0 0 = true :=
        List.all_eq_true.mp h_z32_no_6_6 r hr_mem
      have hmono_forb : ∀ m1 m2 : Nat,
          (∀ x : Fin 16, ((m1 >>> x.val) &&& 1 == 1) = true → ((m2 >>> x.val) &&& 1 == 1) = true) →
          (has4APList ap4Masks16 m1 || (forbOddLit r).any fun om => (m1 &&& om) == om) = true →
          (has4APList ap4Masks16 m2 || (forbOddLit r).any fun om => (m2 &&& om) == om) = true := by
        intro m1 m2 hsub hm
        rw [Bool.or_eq_true] at hm ⊢
        cases hm with
        | inl h4 => exact Or.inl (hmono_tbl m1 m2 hsub h4)
        | inr hf =>
          right
          rw [List.any_eq_true] at hf ⊢
          obtain ⟨om, hom_mem, hand1⟩ := hf
          exact ⟨om, hom_mem, and_pat_mono16 (forbOddLit_lt r hr_mem om hom_mem) hsub hand1⟩
      obtain ⟨mO', hmO'_match, hres⟩ := ternary16_exact6_pruned
        (fun o => has4APList ap4Masks16 o || (forbOddLit r).any fun om => (o &&& om) == om)
        (fun o => has4APList ap4Masks16 o || (forbOddLit r).any fun om => (o &&& om) == om)
        hmono_forb
        (fun _ h => h)
        (checkNoSize6Odd ap4Masks16 (forbOddLit r))
        (fun _ _ => rfl)
        (fun i o cnt hc => by
          simp only [checkNoSize6Odd] at hc
          by_cases h1 : cnt > 6 ∨ cnt + (i + 1) < 6
          · exact Or.inl h1
          · have hb1 : (decide (cnt > 6) || decide (cnt + (i + 1) < 6)) = false := by
              have ha : decide (cnt > 6) = false := decide_eq_false (by omega)
              have hb : decide (cnt + (i + 1) < 6) = false := decide_eq_false (by omega)
              simp [ha, hb]
            simp only [hb1, Bool.false_eq_true, ↓reduceIte] at hc
            cases h4 : has4APList ap4Masks16 o with
            | true => exact Or.inr (Or.inl (by simp))
            | false =>
              simp only [h4, Bool.false_eq_true, ↓reduceIte] at hc
              cases hf : (forbOddLit r).any (fun om => (o &&& om) == om) with
              | true => exact Or.inr (Or.inl (by simp))
              | false =>
                simp only [hf, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hc
                exact Or.inr (Or.inr ⟨hc.1.1, hc.1.2, hc.2⟩))
        hchk_r O' hO'_anti hO'_card
      rw [Bool.or_eq_true] at hres
      cases hres with
      | inl h4o =>
        have hO'_has := has4APList_sound (by decide) ap4Masks16 ap4Masks16_sub O'
          (fun x hx => by rw [← hmO'_match x]; exact hx) h4o
        obtain ⟨u, d, h0, h1, h2, h3, d01, d02, d03, d12, d13, d23⟩ := hO'_has
        apply hS'_free
        refine ⟨⟨2 * u.val + 1, by omega⟩, ⟨2 * d.val, by omega⟩, ?_⟩
        simp only [cyclicGroup] at h0 h1 h2 h3 d01 d02 d03 d12 d13 d23 ⊢
        have e1 : (2 * u.val + 1 + 2 * d.val) % 32 = 2 * ((u.val + d.val) % 16) + 1 := by omega
        have e2 : ((2 * u.val + 1 + 2 * d.val) % 32 + 2 * d.val) % 32 =
            2 * (((u.val + d.val) % 16 + d.val) % 16) + 1 := by omega
        have e3 : (((2 * u.val + 1 + 2 * d.val) % 32 + 2 * d.val) % 32 + 2 * d.val) % 32 =
            2 * ((((u.val + d.val) % 16 + d.val) % 16 + d.val) % 16) + 1 := by omega
        refine ⟨h0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · have : (⟨(2 * u.val + 1 + 2 * d.val) % 32, by omega⟩ : Fin 32) =
            ⟨2 * ((u.val + d.val) % 16) + 1, by omega⟩ := Fin.ext e1
          rw [this]; exact h1
        · have : (⟨((2 * u.val + 1 + 2 * d.val) % 32 + 2 * d.val) % 32, by omega⟩ : Fin 32) =
            ⟨2 * (((u.val + d.val) % 16 + d.val) % 16) + 1, by omega⟩ := Fin.ext e2
          rw [this]; exact h2
        · have : (⟨(((2 * u.val + 1 + 2 * d.val) % 32 + 2 * d.val) % 32 + 2 * d.val) % 32, by omega⟩ : Fin 32) =
            ⟨2 * ((((u.val + d.val) % 16 + d.val) % 16 + d.val) % 16) + 1, by omega⟩ := Fin.ext e3
          rw [this]; exact h3
        · intro h; apply d01; apply Fin.ext; have hv := congrArg Fin.val h; dsimp only at hv ⊢; omega
        · intro h; apply d02; apply Fin.ext; have hv := congrArg Fin.val h; dsimp only at hv ⊢; omega
        · intro h; apply d03; apply Fin.ext; have hv := congrArg Fin.val h; dsimp only at hv ⊢; omega
        · intro h; apply d12; apply Fin.ext; have hv := congrArg Fin.val h; dsimp only at hv ⊢; omega
        · intro h; apply d13; apply Fin.ext; have hv := congrArg Fin.val h; dsimp only at hv ⊢; omega
        · intro h; apply d23; apply Fin.ext; have hv := congrArg Fin.val h; dsimp only at hv ⊢; omega
      | inr hforb =>
        rw [List.any_eq_true] at hforb
        obtain ⟨om, hom_lit, hand_o⟩ := hforb
        have hom_mem : om ∈ forbiddenOddFor r := forbOddLit_sub r hr_mem om hom_lit
        unfold forbiddenOddFor at hom_mem
        rw [List.mem_map] at hom_mem
        obtain ⟨⟨a0, d0, eM, oM⟩, hq_f, rfl⟩ := hom_mem
        rw [List.mem_filter] at hq_f
        obtain ⟨hq_mem, hand_e⟩ := hq_f
        unfold crossAPs32 at hq_mem
        rw [List.mem_flatMap] at hq_mem
        obtain ⟨a1, ha1_mem, hd1_mp⟩ := hq_mem
        rw [List.mem_map] at hd1_mp
        obtain ⟨d1, hd1_mem, htuple⟩ := hd1_mp
        have ha1_lt : a1 < 32 := List.mem_range.mp ha1_mem
        have hd1_odd : d1 % 2 = 1 ∧ d1 < 16 := by
          simp only [oddUnits16, List.mem_cons, List.not_mem_nil, or_false] at hd1_mem
          rcases hd1_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        let t1 := (a1 + d1) % 32
        let t2 := (t1 + d1) % 32
        let t3 := (t2 + d1) % 32
        have hS'_ev : ∀ v : Nat, ∀ hv : v < 32, v % 2 = 0 → ((r >>> (v / 2)) &&& 1 == 1) = true → S' ⟨v, hv⟩ = true := by
          intro v hv hev hbit
          have hfeq : (⟨v, hv⟩ : Fin 32) = ⟨2 * (v / 2), by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hfeq, hS'_even ⟨v / 2, by omega⟩]; exact hbit
        have hS'_od : ∀ v : Nat, ∀ hv : v < 32, v % 2 = 1 → ((mO' >>> (v / 2)) &&& 1 == 1) = true → S' ⟨v, hv⟩ = true := by
          intro v hv hodd hbit
          have hfeq : (⟨v, hv⟩ : Fin 32) = ⟨2 * (v / 2) + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hfeq]
          change O' ⟨v / 2, by omega⟩ = true
          rw [← hmO'_match ⟨v / 2, by omega⟩]; exact hbit
        have hdist : a1 ≠ t1 ∧ a1 ≠ t2 ∧ a1 ≠ t3 ∧ t1 ≠ t2 ∧ t1 ≠ t3 ∧ t2 ≠ t3 := by
          dsimp only [t1, t2, t3]; omega
        apply hS'_free
        refine ⟨⟨a1, ha1_lt⟩, ⟨d1, by omega⟩, ?_⟩
        simp only [cyclicGroup]
        have h4in : S' ⟨a1, ha1_lt⟩ = true ∧ S' ⟨t1, Nat.mod_lt _ (by decide)⟩ = true ∧
            S' ⟨t2, Nat.mod_lt _ (by decide)⟩ = true ∧ S' ⟨t3, Nat.mod_lt _ (by decide)⟩ = true := by
          by_cases ha_ev : a1 % 2 = 0
          · have hbe : (a1 % 2 == 0) = true := beq_iff_eq.mpr ha_ev
            simp only [hbe, ↓reduceIte, Prod.mk.injEq] at htuple
            obtain ⟨_, _, rfl, rfl⟩ := htuple
            have he0 : ((r >>> (a1 / 2)) &&& 1 == 1) = true := bit_of_and_eq hand_e (testBit_two_or (Or.inl rfl))
            have he2 : ((r >>> (t2 / 2)) &&& 1 == 1) = true := bit_of_and_eq hand_e (testBit_two_or (Or.inr rfl))
            have ho1 : ((mO' >>> (t1 / 2)) &&& 1 == 1) = true := bit_of_and_eq hand_o (testBit_two_or (Or.inl rfl))
            have ho3 : ((mO' >>> (t3 / 2)) &&& 1 == 1) = true := bit_of_and_eq hand_o (testBit_two_or (Or.inr rfl))
            exact ⟨hS'_ev a1 ha1_lt ha_ev he0,
                   hS'_od t1 (by dsimp only [t1]; omega) (by dsimp only [t1]; omega) ho1,
                   hS'_ev t2 (by dsimp only [t2]; omega) (by dsimp only [t1, t2]; omega) he2,
                   hS'_od t3 (by dsimp only [t3]; omega) (by dsimp only [t1, t2, t3]; omega) ho3⟩
          · have hbe : (a1 % 2 == 0) = false := beq_false_of_ne ha_ev
            simp only [hbe, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at htuple
            obtain ⟨_, _, rfl, rfl⟩ := htuple
            have he1 : ((r >>> (t1 / 2)) &&& 1 == 1) = true := bit_of_and_eq hand_e (testBit_two_or (Or.inl rfl))
            have he3 : ((r >>> (t3 / 2)) &&& 1 == 1) = true := bit_of_and_eq hand_e (testBit_two_or (Or.inr rfl))
            have ho0 : ((mO' >>> (a1 / 2)) &&& 1 == 1) = true := bit_of_and_eq hand_o (testBit_two_or (Or.inl rfl))
            have ho2 : ((mO' >>> (t2 / 2)) &&& 1 == 1) = true := bit_of_and_eq hand_o (testBit_two_or (Or.inr rfl))
            exact ⟨hS'_od a1 ha1_lt (by omega) ho0,
                   hS'_ev t1 (by dsimp only [t1]; omega) (by dsimp only [t1]; omega) he1,
                   hS'_od t2 (by dsimp only [t2]; omega) (by dsimp only [t1, t2]; omega) ho2,
                   hS'_ev t3 (by dsimp only [t3]; omega) (by dsimp only [t1, t2, t3]; omega) he3⟩
        exact ⟨h4in.1, h4in.2.1, h4in.2.2.1, h4in.2.2.2,
          fun e => hdist.1 (congrArg Fin.val e),
          fun e => hdist.2.1 (congrArg Fin.val e),
          fun e => hdist.2.2.1 (congrArg Fin.val e),
          fun e => hdist.2.2.2.1 (congrArg Fin.val e),
          fun e => hdist.2.2.2.2.1 (congrArg Fin.val e),
          fun e => hdist.2.2.2.2.2 (congrArg Fin.val e)⟩
  · omega

/-- Concrete 11-element antipodal-free 4-AP-free witness in `ℤ_32`:
    `{0, 1, 2, 4, 8, 10, 13, 14, 15, 19, 23}` (mask `0x0088e517`). -/
theorem anti_lower_Z32 : AntiLowerBound 16 11 (by decide) :=
  ⟨maskSubset 0x0088e517, checkAP4FreeList_sound (by decide) _ (by decide),
   checkAntiFreeList_sound _ (by decide), by decide⟩

theorem exact_anti_Z32 : AntiExactMax 16 11 (by decide) :=
  ⟨anti_lower_Z32, anti_upper_Z32⟩

/-- **Order-64 Non-Abelian Closure (`exact_Q64`)**: `α_4(Q_64) = 13 + 11 = 24`! -/
theorem exact_Q64 : (quaternionGroup 16 (by decide)).ExactMax 24 :=
  quaternion_ap4_exact_all_n (n := 16) (by decide) exact_Z32 exact_anti_Z32

end NonAbelianInfiniteAP4
