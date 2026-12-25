import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

open scoped BigOperators
namespace SeparableShellBarrier

/-- Algebraic core: guard loss plus coordinate-fiber loss implies a square-root-log wall. -/
theorem loss_wall (L X F H d c : ℝ) (hc : 0<c) (hx : 0<=X)
    (hF : d*c<=F) (hL : F+X<=L) (hH : H<=(d+1)*X+F) :
    4*c*H <= 4*c*L+L^2 := by
  have h1 : H <= d*X+L := by linarith
  have h2 := mul_le_mul_of_nonneg_right (show d*c <= L-X by linarith) hx
  have h3 := mul_le_mul_of_nonneg_left h1 (show 0<=4*c by positivity)
  nlinarith [sq_nonneg (L-2*X)]

/-- Mixed-radix, single-coordinate-fiber bound. All lower digits require guard
space; the leading digit is allowed to fill its whole radix. The cardinality
premise is satisfied by any shell that is injective under deletion of a
largest-alphabet coordinate. No assumption of a quadratic norm is needed. -/
theorem mixed_shell_wall (d : Nat) (b m : Fin d → ℝ) (B Mtop M K : ℝ)
    (hm : ∀ i, 2<=m i) (hguard : ∀ i, (3/2:ℝ)*m i<=b i)
    (hmt : 2<=Mtop) (hbt : Mtop<=B) (hMtop : Mtop<=M) (hM : ∀ i, m i<=M)
    (hK : 0<K) (hcard : K*M<=Mtop*∏ i, m i) :
    let N := B*∏ i, b i
    let L := Real.log (N/K)
    let c := Real.log (3/2:ℝ)
    4*c*Real.log N <= 4*c*L+L^2 := by
  classical
  have hmpos : ∀ i, 0<m i := fun i => lt_of_lt_of_le (by norm_num) (hm i)
  have hbpos : ∀ i, 0<b i := fun i => lt_of_lt_of_le (mul_pos (by norm_num : (0:ℝ)<3/2) (hmpos i)) (hguard i)
  have hMpos : 0<M := by linarith
  have htpos : 0<Mtop := by linarith
  have hBpos : 0<B := by linarith
  let P := Mtop*∏ i, m i
  let N := B*∏ i, b i
  let H := Real.log N
  let X := Real.log M
  let F := H-Real.log P
  let L := Real.log (N/K)
  let c := Real.log (3/2:ℝ)
  have hmprod : 0 < ∏ i,m i := Finset.prod_pos (fun i _ => hmpos i)
  have hbprod : 0 < ∏ i,b i := Finset.prod_pos (fun i _ => hbpos i)
  have hPpos : 0<P := mul_pos htpos hmprod
  have hNpos : 0<N := mul_pos hBpos hbprod
  have hc : 0<c := Real.log_pos (by norm_num)
  have hx : 0<=X := Real.log_nonneg (by linarith)
  have hlogP : Real.log P = Real.log Mtop+∑ i,Real.log (m i) := by
    dsimp [P]
    rw [Real.log_mul htpos.ne' hmprod.ne', Real.log_prod (fun i _ => (hmpos i).ne')]
  have hlogN : H = Real.log B+∑ i,Real.log (b i) := by
    dsimp [H,N]
    rw [Real.log_mul hBpos.ne' hbprod.ne', Real.log_prod (fun i _ => (hbpos i).ne')]
  have hcardlog := Real.log_le_log (mul_pos hK hMpos) hcard
  rw [Real.log_mul hK.ne' hMpos.ne', ← show X=Real.log M from rfl] at hcardlog
  have hL : F+X<=L := by
    dsimp [F,L,H]
    rw [Real.log_div hNpos.ne' hK.ne']
    linarith
  have hmtlog : Real.log Mtop<=X := Real.log_le_log htpos hMtop
  have hlogs : (∑ i,Real.log (m i)) <= (d:ℝ)*X := by
    calc
      _ <= ∑ _ : Fin d, X := Finset.sum_le_sum (fun i _ => Real.log_le_log (hmpos i) (hM i))
      _ = _ := by simp
  have hH : H<=((d:ℝ)+1)*X+F := by
    dsimp [F]
    rw [hlogP]
    linarith
  have hguardlog : ∀ i, c+Real.log (m i)<=Real.log (b i) := by
    intro i
    have hh := Real.log_le_log (mul_pos (by norm_num : (0:ℝ)<3/2) (hmpos i)) (hguard i)
    rwa [Real.log_mul (by norm_num : (3/2:ℝ)≠0) (hmpos i).ne'] at hh
  have hsum : (d:ℝ)*c+∑ i,Real.log (m i) <= ∑ i,Real.log (b i) := by
    have hh := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hguardlog i)
    simpa [Finset.sum_add_distrib] using hh
  have hlead : Real.log Mtop<=Real.log B := Real.log_le_log htpos hbt
  have hF : (d:ℝ)*c<=F := by
    dsimp [F]
    rw [hlogN,hlogP]
    linarith
  exact loss_wall L X F H (d:ℝ) c hc hx hF hL hH

#print axioms loss_wall
#print axioms mixed_shell_wall
/-- An injective one-coordinate score makes each shell fiber at most singleton.
The explicit injection fills the deleted coordinate with an arbitrary digit. -/
theorem shell_card_fiber {I : Type*} [Fintype I] [DecidableEq I]
    (m : I → Nat) (f : ∀ i, Fin (m i) → ℝ) (hf : ∀ i, Function.Injective (f i))
    (S : Finset (∀ i, Fin (m i))) (t : ℝ)
    (hs : ∀ x ∈ S, ∑ i,f i (x i) = t) (j : I) :
    S.card*m j <= ∏ i,m i := by
  classical
  let E : S × Fin (m j) → (∀ i, Fin (m i)) := fun x => Function.update x.1.val j x.2
  have hi : Function.Injective E := by
    intro x y h
    have hother : ∀ i, i≠j → x.1.val i = y.1.val i := by
      intro i hij
      simpa only [E,Function.update_of_ne hij] using congrFun h i
    have hsum : (∑ i ∈ Finset.univ.erase j, f i (x.1.val i)) =
        ∑ i ∈ Finset.univ.erase j, f i (y.1.val i) := by
      apply Finset.sum_congr rfl
      intro i hm
      rw [hother i (Finset.mem_erase.mp hm).1]
    have hx := hs x.1.val x.1.property
    have hy := hs y.1.val y.1.property
    have hxe := Finset.sum_erase_add (s:=Finset.univ) (fun i => f i (x.1.val i)) (Finset.mem_univ j)
    have hye := Finset.sum_erase_add (s:=Finset.univ) (fun i => f i (y.1.val i)) (Finset.mem_univ j)
    have hj : x.1.val j = y.1.val j := hf j (by linarith)
    apply Prod.ext
    · apply Subtype.ext
      funext i
      by_cases hijd : i=j
      · subst i; exact hj
      · exact hother i hijd
    · simpa only [E,Function.update_self] using congrFun h j
  simpa [Fintype.card_pi] using Fintype.card_le_of_injective E hi

#print axioms shell_card_fiber
/-- Actual mixed-radix shell with coordinatewise injective scores. The largest
alphabet index j is a supplied maximum witness; no special role for the top digit. -/
theorem actual_shell_wall (d : Nat) (b m : Option (Fin d) → Nat)
    (f : ∀ i, Fin (m i) → ℝ) (hf : ∀ i, Function.Injective (f i))
    (S : Finset (∀ i, Fin (m i))) (t : ℝ) (hs : ∀ x ∈ S, ∑ i,f i (x i) = t)
    (hn : S.Nonempty) (j : Option (Fin d)) (hmax : ∀ i, m i<=m j)
    (hm : ∀ i, 2<=m i) (hguard : ∀ i : Fin d, 2*m (some i)-1<=b (some i))
    (hbt : m none<=b none) :
    let N := (b none:ℝ)*∏ i : Fin d, (b (some i):ℝ)
    let L := Real.log (N/(S.card:ℝ))
    let c := Real.log (3/2:ℝ)
    4*c*Real.log N <= 4*c*L+L^2 := by
  have hguardR : ∀ i : Fin d, (3/2:ℝ)*(m (some i):ℝ)<=(b (some i):ℝ) := by
    intro i
    have h1 : 2*m (some i)<=b (some i)+1 := by have := hm (some i); have := hguard i; omega
    have h2 : (2:ℝ)*(m (some i):ℝ)<=(b (some i):ℝ)+1 := by exact_mod_cast h1
    have h3 : (2:ℝ)<=(m (some i):ℝ) := by exact_mod_cast hm (some i)
    linarith
  have hcn := shell_card_fiber m f hf S t hs j
  rw [Fintype.prod_option] at hcn
  have hcr : (S.card:ℝ)*(m j:ℝ)<=(m none:ℝ)*∏ i : Fin d, (m (some i):ℝ) := by exact_mod_cast hcn
  exact mixed_shell_wall d (fun i => (b (some i):ℝ)) (fun i => (m (some i):ℝ))
    (b none:ℝ) (m none:ℝ) (m j:ℝ) (S.card:ℝ)
    (fun i => by exact_mod_cast hm (some i)) hguardR
    (by exact_mod_cast hm none) (by exact_mod_cast hbt) (by exact_mod_cast hmax none)
    (fun i => by exact_mod_cast hmax (some i)) (by exact_mod_cast hn.card_pos) hcr

/-- Exact finite wall in closed square-root form. -/
theorem explicit_loss_wall (L H c : ℝ) (hc : 0<c) (hL : 0<=L)
    (hw : 4*c*H<=4*c*L+L^2) : Real.sqrt (4*c*H+4*c^2)-2*c<=L := by
  have hsq : 4*c*H+4*c^2 <= (L+2*c)^2 := by nlinarith
  have hlc : 0<=L+2*c := by linarith
  have h := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq hlc] at h
  linarith

#print axioms actual_shell_wall
#print axioms explicit_loss_wall
end SeparableShellBarrier


