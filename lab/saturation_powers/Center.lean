-- SPDX-License-Identifier: Apache-2.0 OR MIT
import PathBound
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace SlotBound
def Center (A : List Nat) (x : Nat) : Prop :=
  ∃ a b : Int, a+2*b=(x:Int) ∧ a ∈ sitesOf A 1 ∧ a+b ∈ sitesOf A 1 ∧
    a+3*b ∈ sitesOf A 1 ∧ a+4*b ∈ sitesOf A 1

theorem centerBound (xs : List Nat) (nd : xs.Nodup) (A0 : List Nat) (hm0 : 0 < A0.length)
    (h : ∀ x ∈ xs, Center A0 x) : xs.length^10 ≤ 2^24 * A0.length^19 := by
  classical
  let A := sitesOf A0 1
  let m := A0.length
  have ha : A.length = m := by simp [A,m,sitesOf]
  have hm : 0 < m := hm0
  have sel (x : Nat) : ∃ a b : Int, x ∈ xs → a+2*b=(x:Int) ∧ a ∈ A ∧ a+b ∈ A ∧
      a+3*b ∈ A ∧ a+4*b ∈ A := by
    by_cases hx : x ∈ xs
    · obtain ⟨a,b,ha'⟩ := h x hx
      exact ⟨a,b,fun _ => ha'⟩
    · exact ⟨0,0,fun e => False.elim (hx e)⟩
  let a x := Classical.choose (sel x)
  let b x := Classical.choose (Classical.choose_spec (sel x))
  have H (x : Nat) (hx : x ∈ xs) : a x+2*b x=(x:Int) ∧ a x ∈ A ∧ a x+b x ∈ A ∧
      a x+3*b x ∈ A ∧ a x+4*b x ∈ A := Classical.choose_spec (Classical.choose_spec (sel x)) hx
  have ma (x) (hx : x ∈ xs) := (H x hx).2.1
  obtain ⟨u,su,lu,du⟩ := heavy a a A A m hm ha ha xs ma ma
  let v := glue u u a a
  have nv : v.Nodup := ndGlue (nd.sublist su) (nd.sublist su) _ _
  have l : xs.length^2 ≤ 8 * m * v.length := by
    have h : xs.length * u.length ≤ 4*m * v.length :=
      grow u u a a _ _ (fun x hx => (du x hx).1)
    rw [Nat.pow_two]
    apply Nat.le_trans (Nat.mul_le_mul_left _ lu)
    rw [Nat.mul_left_comm xs.length 2]
    exact Nat.le_trans (Nat.mul_le_mul_left 2 h) (by
      rw [← Nat.mul_assoc, ← Nat.mul_assoc]; exact Nat.le_refl _)
  let X (j : Int) (z : Nat × Nat) := a z.1 + j*b z.1
  let Y (j : Int) (z : Nat × Nat) := a z.2 + j*b z.2
  let S (z : Nat × Nat) := (X 4 z,Y 4 z)
  let T (z : Nat × Nat) := (X 3 z,Y 4 z)
  have sites (z : Nat × Nat) (hz : z ∈ v) : z.1 ∈ xs ∧ z.2 ∈ xs ∧ a z.1 = a z.2 :=
    ⟨su.subset (memGlue.mp hz).1.1, su.subset (memGlue.mp hz).1.2, (memGlue.mp hz).2⟩
  obtain ⟨w,sw,lw,dw⟩ := heavy S T (box A A) (box A A) (m*m) (Nat.mul_pos hm hm)
    (by rw [lenBox,ha]) (by rw [lenBox,ha]) v
    (fun z h' => memBox.mpr ⟨(H _ (sites z h').1).2.2.2.2, (H _ (sites z h').2.1).2.2.2.2⟩)
    (fun z h' => memBox.mpr ⟨(H _ (sites z h').1).2.2.2.1, (H _ (sites z h').2.1).2.2.2.2⟩)
  have nw := nv.sublist sw
  have good (z) (hz : z ∈ w) := sites z (sw.subset hz)
  have info (z) (hz : z ∈ w) : a z.1 = a z.2 ∧
      a z.1+2*b z.1=(z.1:Int) ∧ a z.2+2*b z.2=(z.2:Int) :=
    ⟨(good z hz).2.2,(H _ (good z hz).1).1,(H _ (good z hz).2.1).1⟩
  let F (j : Int) (z : Nat × Nat) := X 4 z - j * Y 4 z
  let G (j : Int) (z : Nat × Nat) := 4*X 3 z - j * Y 4 z
  let d := 4*(m*m)
  let q : Trail w S (F 1) v.length d m 0 := {
    X := Nat × Nat
    Y := Int × Int
    paths := w
    labels := box A A
    last := id
    code := fun z => (a z.1+b z.1,a z.2+b z.2)
    distinct := nw
    lower := by simp
    size := by simp [ha]
    inside := fun _ hz => hz
    words := fun z hz => memBox.mpr ⟨(H _ (good z hz).1).2.2.1, (H _ (good z hz).2.1).2.2.1⟩
    fixed := by
      intro z hz t ht e
      have ez := info z hz
      have et := info t ht
      obtain ⟨h1,h2⟩ := Prod.mk.inj e
      simp only [id,F,X,Y]
      omega
    recover := by
      intro z hz t ht e he
      have ez := info z hz
      have et := info t ht
      obtain ⟨h1,h2⟩ := Prod.mk.inj e
      obtain ⟨h3,h4⟩ := Prod.mk.inj he
      simp only [id,X,Y] at h3 h4
      exact Prod.ext (by omega) (by omega) }
  let move {r : Nat} (i j : Int) (eq : j = 3*i) (Q : Trail w S (F i) v.length d m r) :
      Trail w T (G j) v.length d m (r+1) :=
    Q.step nw (fun z hz => (dw z hz).1)
      (by intro z _ t _ e; exact congrArg (fun pair : Int × Int => pair.1-i*pair.2) e)
      (fun z => a z.1) A ha (fun z hz => ma _ (good z hz).1) T (G j)
      (by
        intro z _ t _ he e
        have iden (y : Nat × Nat) : G j y = 3*F i y + a y.1 := by
          simp only [G,F,X,eq,Int.mul_sub,Int.mul_add,Int.mul_assoc]
          omega
        rw [iden,iden,he,e])
      (by
        intro z hz t ht he e
        have ez := info z hz
        have et := info t ht
        obtain ⟨h1,h2⟩ := Prod.mk.inj he
        simp only [X,Y] at h1 h2
        exact Prod.ext (by omega) (by omega))
  let q2 := (move 1 3 rfl q).step nw (fun z hz => (dw z hz).2)
    (by intro z _ t _ e; exact congrArg (fun pair : Int × Int => 4*pair.1-3*pair.2) e)
    (Y 3) A ha (fun z hz => (H _ (good z hz).2.1).2.2.2.1) S (F 2)
    (by
      intro z hz t ht he e
      have ez := info z hz
      have et := info t ht
      simp only [F,G,X,Y] at he e ⊢
      omega)
    (by
      intro z hz t ht he e
      have ez := info z hz
      have et := info t ht
      obtain ⟨h1,h2⟩ := Prod.mk.inj he
      simp only [X,Y] at h1 h2 e
      exact Prod.ext (by omega) (by omega))
  let q4 := (move 2 6 rfl q2).step nw (fun z hz => (dw z hz).2)
    (by intro z _ t _ e; exact congrArg (fun pair : Int × Int => 4*pair.1-6*pair.2) e)
    (Y 3) A ha (fun z hz => (H _ (good z hz).2.1).2.2.2.1)
    (fun z => ((z.1:Int),(0:Int))) (fun z => (z.1:Int))
    (by
      intro z hz t ht he e
      have ez := info z hz
      have et := info t ht
      simp only [G,X,Y] at he e
      omega)
    (by
      intro z hz t ht he e
      have ez := info z hz
      have et := info t ht
      have h1 : z.1 = t.1 := by have := (Prod.mk.inj he).1; omega
      have ea : a z.1 = a t.1 := congrArg a h1
      simp only [Y] at e
      exact Prod.ext h1 (by omega))
  have count : w.length * v.length^4 ≤ (4*(m*m))^4 * (m^4*(m*m)) :=
    q4.finish (fun _ _ _ _ e => Prod.ext e rfl)
  have l5 : v.length^5 ≤ 2 * ((4*(m*m))^4 * (m^4*(m*m))) := by
    rw [Nat.pow_succ, Nat.mul_comm]
    apply Nat.le_trans (Nat.mul_le_mul_right _ lw)
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left 2 count
  calc
    xs.length^10 = (xs.length^2)^5 := Nat.pow_mul _ 2 5
    _ ≤ (8*m*v.length)^5 := Nat.pow_le_pow_left l _
    _ = (8*m)^5 * v.length^5 := Nat.mul_pow _ _ _
    _ ≤ (8*m)^5 * (2 * ((4*(m*m))^4 * (m^4*(m*m)))) := Nat.mul_le_mul_left _ l5
    _ = 2^24 * m^19 := by simp only [Nat.mul_pow]; grind

#print axioms centerBound
end SlotBound
