import Lean
set_option autoImplicit false
set_option warningAsError true
namespace FourC.CyclicColoring

theorem no_wrap (M delta k : Int) (hM : 0 < M)
    (hlo : -M < delta) (hhi : delta < M) (he : delta = M*k) : delta = 0 := by
  by_cases hk : k=0
  · simp [hk] at he; exact he
  · have hcases : k≤ -1 ∨ 1≤k := by omega
    cases hcases with
    | inl h =>
      have hp := Int.mul_le_mul_of_nonneg_left h (show 0≤M by omega)
      have hn : M * (-1) = -M := by simp
      rw [hn] at hp
      omega
    | inr h =>
      have hp := Int.mul_le_mul_of_nonneg_left h (show 0≤M by omega)
      rw [Int.mul_one] at hp
      omega

theorem interval_embedding (N M x y z k : Int) (hn : 0<N) (hm : 2*N-1≤M)
    (hx : 0≤x ∧ x<N) (hy : 0≤y ∧ y<N) (hz : 0≤z ∧ z<N)
    (he : x+z-2*y=M*k) : x+z=2*y := by
  have h:=no_wrap M (x+z-2*y) k (by omega) (by omega) (by omega) he
  omega

theorem shift_exists (M a z : Nat) (ha : a<M) (hz : z<M) :
    ∃ t : Nat, t<M ∧ (a+t)%M=z := by
  by_cases h : a≤z
  · refine ⟨z-a, by omega, ?_⟩
    have he : a+(z-a)=z := by omega
    rw [he,Nat.mod_eq_of_lt hz]
  · refine ⟨M+z-a, by omega, ?_⟩
    have he : a+(M+z-a)=z+M := by omega
    rw [he,Nat.add_mod_right,Nat.mod_eq_of_lt hz]

theorem shift_unique (M a z t u : Nat) (ha : a<M) (ht : t<M) (hu : u<M)
    (h1 : (a+t)%M=z) (h2 : (a+u)%M=z) : t=u := by
  by_cases htl : a+t<M
  · rw [Nat.mod_eq_of_lt htl] at h1
    by_cases hul : a+u<M
    · rw [Nat.mod_eq_of_lt hul] at h2; omega
    · rw [Nat.mod_eq_sub_mod (show a+u≥M by omega),Nat.mod_eq_of_lt (show a+u-M<M by omega)] at h2
      omega
  · rw [Nat.mod_eq_sub_mod (show a+t≥M by omega),Nat.mod_eq_of_lt (show a+t-M<M by omega)] at h1
    by_cases hul : a+u<M
    · rw [Nat.mod_eq_of_lt hul] at h2; omega
    · rw [Nat.mod_eq_sub_mod (show a+u≥M by omega),Nat.mod_eq_of_lt (show a+u-M<M by omega)] at h2
      omega

end FourC.CyclicColoring
#print axioms FourC.CyclicColoring.no_wrap
#print axioms FourC.CyclicColoring.interval_embedding
#print axioms FourC.CyclicColoring.shift_exists
#print axioms FourC.CyclicColoring.shift_unique
