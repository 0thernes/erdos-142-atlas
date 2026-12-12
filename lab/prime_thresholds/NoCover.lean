-- SPDX-License-Identifier: MIT OR Apache-2.0
-- Alexander Stephen Donahue, 2026
import Propagation
import LowerLCM
import Mathlib.Data.Nat.Prime.Basic

namespace FourTwo
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem lcm_le {B M : ℕ} (hM : 0 < M) (hm : ∀ d, 1 ≤ d → d ≤ B → d ∣ M) :
    lcmThrough B ≤ M := by
  apply Nat.le_of_dvd hM
  induction B with
  | zero => exact one_dvd M
  | succ B ih =>
    apply Nat.lcm_dvd
    · exact ih (fun d h g => hm d h (by omega))
    · exact hm _ (by omega) le_rfl

def mark (d a : ℕ) : ℕ := if d ∣ a then 1 else 0
def score (a : ℕ) := mark 5 a + mark 7 a + mark 8 a + mark 9 a + mark 11 a + mark 13 a

theorem short_count : ∀ i ∈ List.range 28, score (i+1) ≤ 1 := by
  have h : (List.range 28).all (fun i => decide (score (i+1) ≤ 1)) = true := by decide +kernel
  exact fun i hi => of_decide_eq_true (List.all_eq_true.mp h i hi)

theorem packing {a b c B : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hua : a < 29) (hub : b < 174) (huc : c < 174) (hB : 15 ≤ B)
    (cover : ∀ d, 1 ≤ d → d ≤ B → d ∣ a ∨ d ∣ b ∨ d ∣ c) : False := by
  have long : ∀ i ∈ List.range 173, decide (score (i+1) ≤ 2) = true :=
    List.all_eq_true.mp (by decide +kernel)
  have h1 := short_count (a-1) (List.mem_range.mpr (by omega))
  have h2 := of_decide_eq_true (long (b-1) (List.mem_range.mpr (by omega)))
  have h3 := of_decide_eq_true (long (c-1) (List.mem_range.mpr (by omega)))
  rw [Nat.sub_add_cancel ha] at h1
  rw [Nat.sub_add_cancel hb] at h2
  rw [Nat.sub_add_cancel hc] at h3
  unfold score at h1 h2 h3
  have unit : ∀ d, 1 ≤ d → d ≤ B → 1 ≤ mark d a + mark d b + mark d c := by
    intro d hd he
    unfold mark
    rcases cover d hd he with h|h|h <;> rw [ite_eq_left h] <;> omega
  have := unit 5 (by omega) (by omega)
  have := unit 7 (by omega) (by omega)
  have := unit 8 (by omega) (by omega)
  have := unit 9 (by omega) (by omega)
  have := unit 11 (by omega) (by omega)
  have := unit 13 (by omega) (by omega)
  omega

theorem in_table {p : ℕ} (prime : Nat.Prime p) (hp : 29 ≤ p) (hu : p < 73) :
    p ∈ small := by
  have h : (List.range 73).all (fun t => decide (Nat.Prime t → 29 ≤ t → t ∈ small)) = true :=
    by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h p (List.mem_range.mpr hu)) prime hp

/-- One of the distances is short. In the two-distance case pad with 1. -/
theorem no_cover {p L j a b c : ℕ} (prime : Nat.Prime p) (hp : 29 ≤ p)
    (hlen : p ≤ 3*L+3) (hj : 1 ≤ j) (hlim : L+j ≤ p)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hua : a < p) (hub : b < j*p) (huc : c < j*p)
    (supply : c = 1 ∨ p-1 ≤ 2*L+j)
    (cover : ∀ d, 1 ≤ d → d ≤ L+j-1 → d ∣ a ∨ d ∣ b ∨ d ∣ c) : False := by
  have pos := Nat.mul_pos (Nat.mul_pos ha hb) hc
  have dvd : ∀ d, 1 ≤ d → d ≤ L+j-1 → d ∣ a*b*c := by
    intro d hd hu
    rcases cover d hd hu with h|h|h
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _
    · exact dvd_mul_of_dvd_right h _
  have two : a*b < j*p^2 := by
    rw [show j*p^2 = p*(j*p) by ring]
    exact Nat.mul_lt_mul_of_lt_of_lt hua hub
  have three : a*b*c < j^2*p^3 := by
    rw [show j^2*p^3 = j*p^2*(j*p) by ring]
    exact Nat.mul_lt_mul_of_lt_of_lt two huc
  by_cases big : 73 ≤ p
  · have := Grid142.lower_lcm (by omega : 1 ≤ L+j-1) pos dvd
    have := growth big hlen hj
    omega
  have row := List.all_eq_true.mp (base_cases p (in_table prime hp (by omega)))
    (j-1) (List.mem_range.mpr (by omega))
  simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq,
    Nat.sub_add_cancel hj] at row
  rcases supply with rfl | hs
  · have := lcm_le pos (B := (p-1)/3+(j-1)) (fun d hd hu => dvd d hd (by omega))
    rw [Nat.mul_one] at this
    omega
  · rcases row.2 with lower | ⟨⟨eq, hjj⟩, e⟩
    · have := lcm_le pos (B := max ((p-1)/3+(j-1)) ((p+j)/2-1))
        (fun d hd hu => dvd d hd (by omega))
      omega
    · subst p
      exact packing ha hb hc hua (by omega) (by omega) (by omega) cover

#print axioms lcm_le
#print axioms packing
#print axioms in_table
#print axioms no_cover
end FourTwo
