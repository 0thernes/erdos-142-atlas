import CRTCarryRepair
namespace FourC.CRTCarryRepair
set_option maxHeartbeats 3000000
inductive Inv : Bool → Bool → Bool → Int → Bool → Prop
| diag (s : Bool) : Inv s s s 0 false
| flagged : Inv false true false (-1) true

theorem checked_step {s₁ s₂ s₃ : Bool} {x y z : Nat} {c : Int}
 (h : check s₁ s₂ s₃ c = true)
 (hx : x ∈ digits s₁) (hy : y ∈ digits s₂) (hz : z ∈ digits s₃) :
 flag s₁ s₂ s₃ x y z c = true :=
 List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h x hx) y hy) z hz

theorem preserve {s₁ s₂ s₃ f : Bool} {c c' : Int} {x y z : Nat}
 (h : Inv s₁ s₂ s₃ c f)
 (hx : x ∈ digits s₁) (hy : y ∈ digits s₂) (hz : z ∈ digits s₃)
 (hc : residual x y z c = 45*c') :
 Inv (advance s₁ x) (advance s₂ y) (advance s₃ z) c' (f || !(x == y && y == z)) := by
 have hm : residual x y z c % 45 = 0 := by rw [hc, Int.mul_emod_right]
 cases h with
 | diag s =>
   by_cases hs : x=y ∧ y=z
   · obtain ⟨hxy,hyz⟩ := hs
     subst x
     subst z
     have hc0 : c'=0 := by simp [residual] at hc; omega
     subst c'
     simpa using Inv.diag (advance s₁ y)
   · have hck : check s₁ s₁ s₁ 0 = true := by cases s₁ <;> first | exact diagonalT | exact diagonalU
     have hf := checked_step hck hx hy hz
     simp [flag, hm, hs] at hf
     obtain ⟨⟨⟨hr,hax⟩,hay⟩,haz⟩ := hf
     have hc1 : c' = -1 := by omega
     subst c'
     have hb : (!(x == y && y == z)) = true := by
       by_cases hxy : x=y <;> by_cases hyz : y=z <;> simp_all
     rw [hb]
     simpa [hax,hay,haz] using Inv.flagged
 | flagged =>
   have hf := checked_step flagged hx hy hz
   simp [flag,hm] at hf
   obtain ⟨⟨⟨hr,hax⟩,hay⟩,haz⟩ := hf
   have hc1 : c' = -1 := by omega
   subst c'
   simpa [hax,hay,haz] using Inv.flagged

def Valid : Bool → List Nat → Prop
| _, [] => True
| s, x::xs => x ∈ digits s ∧ Valid (advance s x) xs

def value : List Nat → Int
| [] => 0
| x::xs => (x:Int) + 45 * value xs

theorem path_sound (n : Nat) :
 ∀ (xs ys zs : List Nat) (s₁ s₂ s₃ f : Bool) (c : Int),
 xs.length=n → ys.length=n → zs.length=n →
 Valid s₁ xs → Valid s₂ ys → Valid s₃ zs → Inv s₁ s₂ s₃ c f →
 value xs+value zs-2*value ys+c=0 → f=false ∧ xs=ys ∧ ys=zs := by
 induction n with
 | zero =>
   intro xs ys zs s₁ s₂ s₃ f c lx ly lz vx vy vz inv eq
   cases xs <;> cases ys <;> cases zs <;> simp_all [value,Valid]
   cases inv <;> simp_all
 | succ n ih =>
   intro xs ys zs s₁ s₂ s₃ f c lx ly lz vx vy vz inv eq
   cases xs with
   | nil => simp at lx
   | cons x xs =>
     cases ys with
     | nil => simp at ly
     | cons y ys =>
       cases zs with
       | nil => simp at lz
       | cons z zs =>
         simp [Valid] at vx vy vz
         simp at lx ly lz
         let c' : Int := -(value xs + value zs - 2*value ys)
         have hc : residual x y z c = 45*c' := by simp [residual,c',value] at eq ⊢; omega
         have inv' := preserve inv vx.1 vy.1 vz.1 hc
         have ht : value xs+value zs-2*value ys+c'=0 := by simp [c']; omega
         obtain ⟨hf,hxy,hyz⟩ := ih xs ys zs _ _ _ _ _ lx ly lz vx.2 vy.2 vz.2 inv' ht
         simp at hf
         simp [hf,hxy,hyz]

theorem all_length_AP_free {xs ys zs : List Nat} (s : Bool)
 (lx : xs.length = ys.length) (lz : zs.length = ys.length)
 (vx : Valid s xs) (vy : Valid s ys) (vz : Valid s zs)
 (eq : value xs+value zs=2*value ys) : xs=ys ∧ ys=zs := by
 have eq' : value xs+value zs-2*value ys+0=0 := by omega
 exact (path_sound ys.length xs ys zs s s s false 0 lx rfl lz vx vy vz (Inv.diag s) eq').2

theorem value_injective {xs ys : List Nat} (s : Bool)
 (h : xs.length = ys.length) (vx : Valid s xs) (vy : Valid s ys)
 (eq : value xs = value ys) : xs=ys := by
 have e : value xs+value xs=2*value ys := by omega
 exact (all_length_AP_free s h h vx vy vx e).1

theorem digit_bound {s : Bool} {x : Nat} (h : x ∈ digits s) : x < 45 := by
 cases s <;> simp [digits,T,U] at h
 all_goals omega

theorem value_bound (xs : List Nat) (s : Bool) (h : Valid s xs) :
 0 ≤ value xs ∧ value xs < (45:Int)^xs.length := by
 induction xs generalizing s with
 | nil => simp [value]
 | cons x xs ih =>
   have ⟨hx,ht⟩ := h
   have hd := digit_bound hx
   have ⟨ha,hb⟩ := ih (advance s x) ht
   simp [value, Int.pow_succ]
   omega

#print axioms value_injective
#print axioms digit_bound
#print axioms value_bound
#print axioms checked_step
#print axioms preserve
#print axioms path_sound
#print axioms all_length_AP_free
end FourC.CRTCarryRepair
