import AvoiderEnforcerTheory

/-!
# Complete All-`N` Classification of Strict Avoider–Enforcer 3-AP Games (Theorem B.4)

Proves the exact winner for EVERY `N : Nat` and BOTH starting players from 4 tiny base DAGs
(`1 + 13 + 23 + 63` core states) plus universal Step-2 Parity Monotonicity (`enforcer_step2_monotonicity`)
and `+1`-Shift Duality (`enforcer_shift1_af_to_ef`):
- Avoider-first `k = 3`: Enforcer wins iff `N = 5 ∨ 7 ≤ N` (Avoider wins iff `N ≤ 4 ∨ N = 6`).
- Enforcer-first `k = 3`: Enforcer wins iff `N = 6 ∨ 8 ≤ N` (Avoider wins iff `N ≤ 5 ∨ N = 7`).
-/

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 1000000

namespace AvoiderEnforcer

def dag_k3_N4_EF_AV : List AvStep := [
  .pair 0 0 false [(0,1),(2,3)]
]

def dag_k3_N5_AF_ENF : List EnfStep := [
  .pigeon 3 24 true [(2,0,1)] [],
  .enfMove 3 8 4 1,
  .pigeon 17 10 true [(2,0,2)] [],
  .enfMove 17 2 3 5,
  .pigeon 5 8 false [(1,0,1),(4,0,2)] [],
  .avBranch 1 8 false [(1,3),(2,9),(4,8)],
  .enfMove 1 0 3 11,
  .enfMove 3 16 3 1,
  .pigeon 10 17 true [(2,1,1)] [],
  .enfMove 10 1 4 17,
  .pigeon 6 16 false [(0,0,1),(3,1,1)] [],
  .avBranch 2 16 false [(0,15),(2,21),(3,20)],
  .enfMove 2 0 4 23,
  .pigeon 6 17 true [(3,1,1)] [],
  .enfMove 6 1 4 27,
  .pigeon 5 24 true [(1,0,1)] [],
  .enfMove 5 16 3 31,
  .avBranch 4 1 false [(1,29),(3,22),(4,34)],
  .enfMove 4 0 0 35,
  .avBranch 0 0 true [(0,13),(1,25),(2,37)]
]

def dag_k3_N7_EF_AV : List AvStep := [
  .pair 2 5 true [(3,5),(4,6)],
  .pair 2 9 true [(2,4),(5,6)],
  .pair 33 70 true [(3,4)],
  .pair 33 84 true [(1,3)],
  .enfBranch 33 68 false [(1,5),(3,0),(4,7)],
  .avMove 2 17 6 10,
  .pair 2 33 true [(2,3),(4,6)],
  .pair 18 69 true [(3,5)],
  .pair 18 97 true [(2,3)],
  .enfBranch 18 65 false [(2,15),(3,0),(5,17)],
  .avMove 2 65 4 19,
  .enfBranch 2 1 false [(2,1),(3,3),(4,11),(5,13),(6,21)],
  .avMove 0 1 1 23,
  .pair 1 6 true [(3,6),(4,5)],
  .pair 1 10 true [(2,4),(5,6)],
  .pair 1 18 true [(3,6),(2,5)],
  .pair 1 34 true [(2,4),(3,6)],
  .pair 1 66 true [(2,4),(3,5)],
  .enfBranch 1 2 false [(2,27),(3,29),(4,31),(5,33),(6,35)],
  .avMove 0 2 0 37,
  .pair 0 4 true [(0,6),(4,5),(1,3)],
  .pair 0 8 true [(0,1),(2,4),(5,6)],
  .enfBranch 0 0 true [(0,25),(1,39),(2,41),(3,43)]
]

def dag_k3_N8_AF_ENF : List EnfStep := [
  .pigeon 35 208 true [(2,0,1),(3,1,2)] [],
  .enfMove 35 144 6 1,
  .pigeon 67 176 true [(2,0,1),(3,0,3)] [],
  .enfMove 67 144 5 5,
  .pigeon 11 144 false [(2,0,1),(6,0,3),(5,1,2)] [],
  .avBranch 3 144 false [(2,0),(3,9),(5,3),(6,7)],
  .enfMove 3 128 4 11,
  .pigeon 5 160 true [(1,0,1),(4,0,2)] [(0,3)],
  .enfMove 5 128 5 15,
  .pigeon 13 162 true [(4,0,2),(6,0,3)] [],
  .enfMove 13 130 5 19,
  .pigeon 41 134 true [(6,0,3),(4,3,1)] [],
  .enfMove 41 130 2 23,
  .pigeon 25 130 false [(2,0,2),(6,0,3),(5,3,1)] [],
  .avBranch 9 130 false [(2,21),(4,27),(5,25),(6,0)],
  .enfMove 9 128 1 29,
  .pigeon 49 130 false [(2,0,2),(3,3,1),(6,4,1)] [],
  .pigeon 81 130 false [(2,0,2),(3,0,3),(5,4,1)] [],
  .avBranch 17 130 false [(2,0),(3,27),(5,33),(6,35)],
  .enfMove 17 128 1 37,
  .enfMove 35 192 4 1,
  .pigeon 37 200 true [(1,0,1),(4,0,2)] [],
  .enfMove 37 192 3 43,
  .pigeon 41 196 true [(1,1,2),(4,3,1)] [],
  .enfMove 41 192 2 47,
  .pigeon 49 194 true [(2,0,2),(3,3,1)] [],
  .enfMove 49 192 1 51,
  .avBranch 33 192 false [(1,41),(2,45),(3,49),(4,53)],
  .enfMove 33 128 6 55,
  .pigeon 69 162 true [(4,0,2),(3,0,3)] [],
  .enfMove 69 130 5 59,
  .pigeon 97 134 true [(3,0,3),(4,4,1)] [],
  .enfMove 97 130 2 63,
  .avBranch 65 130 false [(2,61),(3,0),(4,35),(5,65)],
  .enfMove 65 128 1 67,
  .avBranch 1 128 false [(1,13),(2,17),(3,31),(4,39),(5,57),(6,69)],
  .enfMove 1 0 7 71,
  .pigeon 70 161 true [(3,1,1),(4,2,2)] [],
  .enfMove 70 33 7 75,
  .enfMove 97 132 1 63,
  .pigeon 22 33 false [(3,1,1),(7,1,3),(6,2,2)] [],
  .avBranch 6 33 false [(3,0),(4,81),(6,77),(7,80)],
  .enfMove 6 1 5 83,
  .pigeon 10 65 true [(2,1,1),(5,1,2)] [(1,3)],
  .enfMove 10 1 6 87,
  .pigeon 26 69 true [(5,1,2),(7,1,3)] [],
  .enfMove 26 5 6 91,
  .pigeon 74 176 true [(0,0,3),(2,1,1)] [],
  .enfMove 74 160 4 95,
  .pigeon 50 5 false [(3,1,2),(7,1,3),(6,4,1)] [],
  .avBranch 18 5 false [(3,93),(5,99),(6,98),(7,0)],
  .enfMove 18 1 2 101,
  .pigeon 70 160 false [(0,0,1),(3,1,1),(4,2,2)] [],
  .pigeon 69 160 false [(1,0,1),(4,0,2),(3,0,3)] [],
  .avBranch 34 5 false [(3,0),(4,99),(6,106),(7,108)],
  .enfMove 34 1 2 109,
  .enfMove 70 129 5 75,
  .pigeon 74 145 true [(2,1,1),(5,1,2)] [],
  .enfMove 74 129 4 115,
  .avBranch 66 129 true [(2,113),(3,117)],
  .enfMove 66 1 7 119,
  .avBranch 2 1 false [(2,85),(3,89),(4,103),(5,111),(6,121),(7,70)],
  .enfMove 2 0 0 123,
  .enfMove 5 32 7 15,
  .pigeon 6 96 true [(0,0,1),(3,1,1)] [(1,3)],
  .enfMove 6 32 6 129,
  .pigeon 12 160 true [(1,1,1),(4,2,1)] [(0,3)],
  .enfMove 12 32 7 133,
  .enfMove 34 4 0 109,
  .pigeon 49 134 true [(3,3,1),(6,4,1)] [],
  .enfMove 49 6 7 139,
  .pigeon 133 104 true [(1,0,1),(4,0,2)] [],
  .enfMove 133 96 3 143,
  .pigeon 41 6 false [(6,0,3),(4,3,1),(7,3,2)] [],
  .pigeon 97 6 false [(3,0,3),(4,4,1),(7,5,1)] [],
  .avBranch 33 6 false [(3,147),(4,141),(6,149),(7,146)],
  .enfMove 33 4 1 151,
  .pigeon 20 32 false [(0,0,2),(3,2,1),(6,2,2)] [(1,3)],
  .avBranch 4 32 false [(0,127),(1,131),(3,135),(4,155),(6,138),(7,154)],
  .enfMove 4 0 5 157,
  .pigeon 11 208 true [(2,0,1),(5,1,2)] [],
  .enfMove 11 192 4 161,
  .pigeon 13 224 true [(1,0,1),(4,0,2)] [],
  .enfMove 13 192 5 165,
  .pigeon 25 194 true [(2,0,2),(5,3,1)] [],
  .enfMove 25 192 1 169,
  .avBranch 9 192 false [(1,163),(2,167),(4,171),(5,49)],
  .enfMove 9 64 7 173,
  .enfMove 10 64 0 87,
  .pigeon 12 65 true [(1,1,1),(4,2,1)] [(3,2)],
  .enfMove 12 64 0 179,
  .pigeon 24 65 true [(2,2,1),(5,3,1)] [(1,3)],
  .enfMove 24 2 7 184,
  .pigeon 20 34 true [(0,0,2),(3,2,1),(6,2,2)] [],
  .enfMove 20 2 5 187,
  .enfMove 17 2 7 37,
  .avBranch 8 64 false [(0,175),(1,177),(2,181),(4,186),(5,190),(7,192)],
  .enfMove 8 0 6 193,
  .avBranch 0 0 true [(0,73),(1,125),(2,159),(3,195)]
]

private def aps_4_3 : List Nat := [7, 14]
private def aps_5_3 : List Nat := [7, 21, 14, 28]
private def aps_7_3 : List Nat := [7, 21, 73, 14, 42, 28, 84, 56, 112]
private def aps_8_3 : List Nat := [7, 21, 73, 14, 42, 146, 28, 84, 56, 168, 112, 224]

theorem k3_N4_EF_avoider : AvoiderWins 4 3 false 0 0 := checkAvDAG_sound (by omega) (aps := aps_4_3) (steps := dag_k3_N4_EF_AV) rfl
theorem k3_N5_AF_enforcer : EnforcerWins 5 3 true 0 0 := checkEnfDAG_sound (aps := aps_5_3) (steps := dag_k3_N5_AF_ENF) rfl
theorem k3_N7_EF_avoider : AvoiderWins 7 3 false 0 0 := checkAvDAG_sound (by omega) (aps := aps_7_3) (steps := dag_k3_N7_EF_AV) rfl
theorem k3_N8_AF_enforcer : EnforcerWins 8 3 true 0 0 := checkEnfDAG_sound (aps := aps_8_3) (steps := dag_k3_N8_AF_ENF) rfl

-- Derived small Avoider wins via Step-2 contrapositive & +1-shift contrapositive
theorem k3_N6_AF_avoider : AvoiderWins 6 3 true 0 0 := avoider_shift1_ef_to_af 6 3 k3_N7_EF_avoider
theorem k3_N5_EF_avoider : AvoiderWins 5 3 false 0 0 := avoider_step2_down 5 3 false k3_N7_EF_avoider
theorem k3_N4_AF_avoider : AvoiderWins 4 3 true 0 0 := avoider_shift1_ef_to_af 4 3 k3_N5_EF_avoider
theorem k3_N3_AF_avoider : AvoiderWins 3 3 true 0 0 := avoider_shift1_ef_to_af 3 3 k3_N4_EF_avoider
theorem k3_N3_EF_avoider : AvoiderWins 3 3 false 0 0 := avoider_step2_down 3 3 false k3_N5_EF_avoider
theorem k3_N2_AF_avoider : AvoiderWins 2 3 true 0 0 := avoider_shift1_ef_to_af 2 3 k3_N3_EF_avoider
theorem k3_N2_EF_avoider : AvoiderWins 2 3 false 0 0 := avoider_step2_down 2 3 false k3_N4_EF_avoider
theorem k3_N1_AF_avoider : AvoiderWins 1 3 true 0 0 := avoider_shift1_ef_to_af 1 3 k3_N2_EF_avoider
theorem k3_N1_EF_avoider : AvoiderWins 1 3 false 0 0 := avoider_step2_down 1 3 false k3_N3_EF_avoider
theorem k3_N0_AF_avoider : AvoiderWins 0 3 true 0 0 := avoider_shift1_ef_to_af 0 3 k3_N1_EF_avoider
theorem k3_N0_EF_avoider : AvoiderWins 0 3 false 0 0 := avoider_step2_down 0 3 false k3_N2_EF_avoider

theorem k3_N6_EF_enforcer : EnforcerWins 6 3 false 0 0 := enforcer_shift1_af_to_ef 5 3 k3_N5_AF_enforcer
theorem k3_N7_AF_enforcer : EnforcerWins 7 3 true 0 0 := enforcer_step2_monotonicity 5 3 true k3_N5_AF_enforcer
theorem k3_N8_EF_enforcer : EnforcerWins 8 3 false 0 0 := enforcer_step2_monotonicity 6 3 false k3_N6_EF_enforcer
theorem k3_N9_EF_enforcer : EnforcerWins 9 3 false 0 0 := enforcer_shift1_af_to_ef 8 3 k3_N8_AF_enforcer

/-- **HEADLINE THEOREM B.4a (Complete All-`N` Strict Avoider–Enforcer `k = 3`, Avoider-first):** -/
theorem ae_k3_avoiderFirst_complete (N : Nat) :
    EnforcerWins N 3 true 0 0 ↔ (N = 5 ∨ 7 ≤ N) := by
  constructor
  · intro hE
    match N with
    | 0 => exact absurd hE (fun h => not_both_win h k3_N0_AF_avoider)
    | 1 => exact absurd hE (fun h => not_both_win h k3_N1_AF_avoider)
    | 2 => exact absurd hE (fun h => not_both_win h k3_N2_AF_avoider)
    | 3 => exact absurd hE (fun h => not_both_win h k3_N3_AF_avoider)
    | 4 => exact absurd hE (fun h => not_both_win h k3_N4_AF_avoider)
    | 5 => exact Or.inl rfl
    | 6 => exact absurd hE (fun h => not_both_win h k3_N6_AF_avoider)
    | n + 7 => exact Or.inr (by omega)
  · rintro (rfl | hge)
    · exact k3_N5_AF_enforcer
    · by_cases hodd : N % 2 = 1
      · have h := enforcer_step2_iter 5 3 true k3_N5_AF_enforcer ((N - 5) / 2)
        have heq : 5 + 2 * ((N - 5) / 2) = N := by omega
        rwa [heq] at h
      · have h := enforcer_step2_iter 8 3 true k3_N8_AF_enforcer ((N - 8) / 2)
        have heq : 8 + 2 * ((N - 8) / 2) = N := by omega
        rwa [heq] at h

/-- **HEADLINE THEOREM B.4b (Complete All-`N` Strict Avoider–Enforcer `k = 3`, Enforcer-first):** -/
theorem ae_k3_enforcerFirst_complete (N : Nat) :
    EnforcerWins N 3 false 0 0 ↔ (N = 6 ∨ 8 ≤ N) := by
  constructor
  · intro hE
    match N with
    | 0 => exact absurd hE (fun h => not_both_win h k3_N0_EF_avoider)
    | 1 => exact absurd hE (fun h => not_both_win h k3_N1_EF_avoider)
    | 2 => exact absurd hE (fun h => not_both_win h k3_N2_EF_avoider)
    | 3 => exact absurd hE (fun h => not_both_win h k3_N3_EF_avoider)
    | 4 => exact absurd hE (fun h => not_both_win h k3_N4_EF_avoider)
    | 5 => exact absurd hE (fun h => not_both_win h k3_N5_EF_avoider)
    | 6 => exact Or.inl rfl
    | 7 => exact absurd hE (fun h => not_both_win h k3_N7_EF_avoider)
    | n + 8 => exact Or.inr (by omega)
  · rintro (rfl | hge)
    · exact k3_N6_EF_enforcer
    · by_cases heven : N % 2 = 0
      · have h := enforcer_step2_iter 6 3 false k3_N6_EF_enforcer ((N - 6) / 2)
        have heq : 6 + 2 * ((N - 6) / 2) = N := by omega
        rwa [heq] at h
      · have h := enforcer_step2_iter 9 3 false k3_N9_EF_enforcer ((N - 9) / 2)
        have heq : 9 + 2 * ((N - 9) / 2) = N := by omega
        rwa [heq] at h

/-- **Explicit Non-Monotonic Parity Flip (`k = 3`):** `4:AV, 5:ENF, 6:AV, 7:ENF` (AF) & `5:AV, 6:ENF, 7:AV, 8:ENF` (EF). -/
theorem ae_k3_nonmonotonic_parity_flip :
    AvoiderWins 4 3 true 0 0 ∧ EnforcerWins 5 3 true 0 0 ∧
    AvoiderWins 6 3 true 0 0 ∧ EnforcerWins 7 3 true 0 0 ∧
    AvoiderWins 5 3 false 0 0 ∧ EnforcerWins 6 3 false 0 0 ∧
    AvoiderWins 7 3 false 0 0 ∧ EnforcerWins 8 3 false 0 0 :=
  ⟨k3_N4_AF_avoider, k3_N5_AF_enforcer, k3_N6_AF_avoider, k3_N7_AF_enforcer,
   k3_N5_EF_avoider, k3_N6_EF_enforcer, k3_N7_EF_avoider, k3_N8_EF_enforcer⟩

end AvoiderEnforcer
