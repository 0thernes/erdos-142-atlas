-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Compress
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace SlotBound
variable {α : Type} {m : Nat}

private theorem budget {p m D E U W F : Nat}
    (hD : p*D ≤ 4*(m*m)*(m*m))
    (hE : p*E ≤ 8*(m*m)*(m*m))
    (hU : p*U ≤ 16*(m*D)*(m*m))
    (hW : p*W ≤ 32*(m*E)*(m*m))
    (hF : p*F ≤ 64*(m*U)*(m*W))
    (h : p ≤ 32*(m*F)) : p^6 ≤ 2^25*m^17 := by
  have link {r s : Nat} (k : p*r ≤ 16*(m*s)*(m*m)) (l : p*s ≤ 4*(m*m)*(m*m)) :
      p^2*r ≤ 64*m^7 := by
    calc
      _ = p*(p*r) := by rw [Nat.pow_two,Nat.mul_assoc]
      _ ≤ p*(16*(m*s)*(m*m)) := Nat.mul_le_mul_left _ k
      _ = 16*m^3*(p*s) := by grind
      _ ≤ 16*m^3*(4*(m*m)*(m*m)) := Nat.mul_le_mul_left _ l
      _ = _ := by grind
  have hu := link hU hD
  have hw : p^2*W ≤ 256*m^7 := by
    calc
      _ = p*(p*W) := by rw [Nat.pow_two,Nat.mul_assoc]
      _ ≤ p*(32*(m*E)*(m*m)) := Nat.mul_le_mul_left _ hW
      _ = 32*m^3*(p*E) := by grind
      _ ≤ 32*m^3*(8*(m*m)*(m*m)) := Nat.mul_le_mul_left _ hE
      _ = _ := by grind
  calc
    p^6 = p^5 * p := Nat.pow_succ _ _
    _ ≤ p^5 * (32*(m*F)) := Nat.mul_le_mul_left _ h
    _ = 32*m*p^4 * (p*F) := by grind
    _ ≤ 32*m*p^4 * (64*(m*U)*(m*W)) := Nat.mul_le_mul_left _ hF
    _ = 2048*m^3*((p^2*U)*(p^2*W)) := by grind
    _ ≤ 2048*m^3*((64*m^7)*(256*m^7)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hu hw)
    _ = _ := by grind

/-- A three-projection estimate with fourth projection 3a-b injective. -/
theorem forkBound (xs : List α) (nd : xs.Nodup) (a b : α → Int)
    (A B C : List Int) (ha : A.length = m) (hb : B.length = m) (hc : C.length = m)
    (hm : 0 < m) (ma : ∀ x ∈ xs, a x ∈ A) (mb : ∀ x ∈ xs, b x ∈ B)
    (mc : ∀ x ∈ xs, a x + b x ∈ C)
    (inj : ∀ x ∈ xs, ∀ y ∈ xs, 3*a x - b x = 3*a y - b y → x=y) :
    xs.length^12 ≤ 2^43 * m^23 := by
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
  let c (x : α) := a x + b x
  have sites (z : α × α) (h : z ∈ v) : z.1 ∈ xs ∧ z.2 ∈ xs ∧ a z.1 = a z.2 :=
    ⟨su.subset (memGlue.mp h).1.1, su.subset (memGlue.mp h).1.2, (memGlue.mp h).2⟩
  by_cases empty : v.length = 0
  · rw [empty,Nat.mul_zero] at l
    have h0 : xs.length = 0 := by
      by_cases he : xs.length = 0
      · exact he
      have hp := Nat.pow_pos (n:=2) (Nat.pos_of_ne_zero he)
      omega
    simp [h0]
  have same (z) (hz : z ∈ v) (t) (ht : t ∈ v)
      (ea : a z.1 = a t.1) (eb : b z.1 = b t.1) (ec : b z.2 = b t.2) : z=t := by
    obtain ⟨z1,z2,za⟩ := sites z hz
    obtain ⟨t1,t2,ta⟩ := sites t ht
    exact Prod.ext (inj _ z1 _ t1 (by omega)) (inj _ z2 _ t2 (by omega))
  let D (z : α × α) := b z.2 - b z.1
  let E (z : α × α) := b z.1 + c z.2
  let U (z : α × α) := c z.2 - b z.1
  let W (z : α × α) := b z.1 + b z.2
  let F (z : α × α) := c z.1 + 2*U z
  have s0 := List.Sublist.refl v
  obtain ⟨v1,lD,sub1,half1,boundD,memD⟩ := compress v (nv.sublist s0) (box B B) (box C C)
    (fun z => (b z.1,b z.2)) (fun z => (c z.1,c z.2)) D (by omega)
    (by
      intro z hz
      have h0 := s0.subset hz
      exact memBox.mpr ⟨mb _ (sites z h0).1, mb _ (sites z h0).2.1⟩)
    (by
      intro z hz
      have h0 := s0.subset hz
      exact memBox.mpr ⟨mc _ (sites z h0).1, mc _ (sites z h0).2.1⟩)
    (by
      intro z hz t ht e
      have ez := (sites z (s0.subset hz)).2.2
      have et := (sites t (s0.subset ht)).2.2
      obtain ⟨i1,i2⟩ := Prod.mk.inj e
      simp only [D] at i1 i2 ⊢
      omega)
    (by
      intro z hz t ht e
      have ez := (sites z (s0.subset hz)).2.2
      have et := (sites t (s0.subset ht)).2.2
      obtain ⟨i1,i2⟩ := Prod.mk.inj e
      simp only [D,c] at i1 i2 ⊢
      omega)
    (by
      intro z hz t ht e e2
      have ez := (sites z (s0.subset hz)).2.2
      have et := (sites t (s0.subset ht)).2.2
      obtain ⟨i1,i2⟩ := Prod.mk.inj e
      obtain ⟨i3,i4⟩ := Prod.mk.inj e2
      simp only [c] at i1 i2 i3 i4
      exact same z (s0.subset hz) t (s0.subset ht) (by omega) (by omega) (by omega))
  have s1 := sub1.trans s0
  simp only [lenBox,hb,hc] at boundD
  obtain ⟨v2,lE,sub2,half2,boundE,memE⟩ := compress v1 (nv.sublist s1) (box B C) (box B C)
    (fun z => (b z.1,c z.2)) (fun z => (b z.2,c z.1)) E (by omega)
    (by
      intro z hz
      have h0 := s1.subset hz
      exact memBox.mpr ⟨mb _ (sites z h0).1, mc _ (sites z h0).2.1⟩)
    (by
      intro z hz
      have h0 := s1.subset hz
      exact memBox.mpr ⟨mb _ (sites z h0).2.1, mc _ (sites z h0).1⟩)
    (by
      intro z hz t ht e
      have ez := (sites z (s1.subset hz)).2.2
      have et := (sites t (s1.subset ht)).2.2
      obtain ⟨i1,i2⟩ := Prod.mk.inj e
      simp only [E,c] at i1 i2 ⊢
      omega)
    (by
      intro z hz t ht e
      have ez := (sites z (s1.subset hz)).2.2
      have et := (sites t (s1.subset ht)).2.2
      obtain ⟨i1,i2⟩ := Prod.mk.inj e
      simp only [E,c] at i1 i2 ⊢
      omega)
    (by
      intro z hz t ht e e2
      have ez := (sites z (s1.subset hz)).2.2
      have et := (sites t (s1.subset ht)).2.2
      obtain ⟨i1,i2⟩ := Prod.mk.inj e
      obtain ⟨i3,i4⟩ := Prod.mk.inj e2
      simp only [c] at i1 i2 i3 i4
      exact same z (s1.subset hz) t (s1.subset ht) (by omega) (by omega) (by omega))
  have s2 := sub2.trans s1
  simp only [lenBox,hb,hc] at boundE
  obtain ⟨v3,lU,sub3,half3,boundU,memU⟩ := compress v2 (nv.sublist s2) (box A lD) (box C B)
    (fun z => (a z.1,D z)) (fun z => (c z.2,b z.1)) U (by omega)
    (by
      intro z hz
      have h0 := s2.subset hz
      exact memBox.mpr ⟨ma _ (sites z h0).1, memD z (sub2.subset hz)⟩)
    (by
      intro z hz
      have h0 := s2.subset hz
      exact memBox.mpr ⟨mc _ (sites z h0).2.1, mb _ (sites z h0).1⟩)
    (by
      intro z hz t ht e
      have ez := (sites z (s2.subset hz)).2.2
      have et := (sites t (s2.subset ht)).2.2
      obtain ⟨i1,i2⟩ := Prod.mk.inj e
      simp only [U,D,c] at i1 i2 ⊢
      omega)
    (by
      intro z hz t ht e
      have ez := (sites z (s2.subset hz)).2.2
      have et := (sites t (s2.subset ht)).2.2
      obtain ⟨i1,i2⟩ := Prod.mk.inj e
      simp only [U,c] at i1 i2 ⊢
      omega)
    (by
      intro z hz t ht e e2
      have ez := (sites z (s2.subset hz)).2.2
      have et := (sites t (s2.subset ht)).2.2
      obtain ⟨i1,i2⟩ := Prod.mk.inj e
      obtain ⟨i3,i4⟩ := Prod.mk.inj e2
      simp only [D,c] at i1 i2 i3 i4
      exact same z (s2.subset hz) t (s2.subset ht) (by omega) (by omega) (by omega))
  have s3 := sub3.trans s2
  simp only [lenBox,ha,hb,hc] at boundU
  obtain ⟨v4,lW,sub4,half4,boundW,memW⟩ := compress v3 (nv.sublist s3) (box A lE) (box B B)
    (fun z => (a z.1,E z)) (fun z => (b z.1,b z.2)) W (by omega)
    (by
      intro z hz
      have h0 := s3.subset hz
      exact memBox.mpr ⟨ma _ (sites z h0).1, memE z (sub3.subset hz)⟩)
    (by
      intro z hz
      have h0 := s3.subset hz
      exact memBox.mpr ⟨mb _ (sites z h0).1, mb _ (sites z h0).2.1⟩)
    (by
      intro z hz t ht e
      have ez := (sites z (s3.subset hz)).2.2
      have et := (sites t (s3.subset ht)).2.2
      obtain ⟨i1,i2⟩ := Prod.mk.inj e
      simp only [W,E,c] at i1 i2 ⊢
      omega)
    (by
      intro z hz t ht e
      have ez := (sites z (s3.subset hz)).2.2
      have et := (sites t (s3.subset ht)).2.2
      obtain ⟨i1,i2⟩ := Prod.mk.inj e
      simp only [W] at i1 i2 ⊢
      omega)
    (by
      intro z hz t ht e e2
      have ez := (sites z (s3.subset hz)).2.2
      have et := (sites t (s3.subset ht)).2.2
      obtain ⟨i1,i2⟩ := Prod.mk.inj e
      obtain ⟨i3,i4⟩ := Prod.mk.inj e2
      simp only [E,c] at i1 i2 i3 i4
      exact same z (s3.subset hz) t (s3.subset ht) (by omega) (by omega) (by omega))
  have s4 := sub4.trans s3
  simp only [lenBox,ha,hb] at boundW
  obtain ⟨v5,lF,sub5,half5,boundF,memF⟩ := compress v4 (nv.sublist s4) (box C lU) (box C lW)
    (fun z => (c z.1,U z)) (fun z => (c z.2,W z)) F (by omega)
    (by
      intro z hz
      have h0 := s4.subset hz
      exact memBox.mpr ⟨mc _ (sites z h0).1, memU z (sub4.subset hz)⟩)
    (by
      intro z hz
      have h0 := s4.subset hz
      exact memBox.mpr ⟨mc _ (sites z h0).2.1, memW z hz⟩)
    (by
      intro z hz t ht e
      have ez := (sites z (s4.subset hz)).2.2
      have et := (sites t (s4.subset ht)).2.2
      obtain ⟨i1,i2⟩ := Prod.mk.inj e
      simp only [F,U,c] at i1 i2 ⊢
      omega)
    (by
      intro z hz t ht e
      have ez := (sites z (s4.subset hz)).2.2
      have et := (sites t (s4.subset ht)).2.2
      obtain ⟨i1,i2⟩ := Prod.mk.inj e
      simp only [F,W,U,c] at i1 i2 ⊢
      omega)
    (by
      intro z hz t ht e e2
      have ez := (sites z (s4.subset hz)).2.2
      have et := (sites t (s4.subset ht)).2.2
      obtain ⟨i1,i2⟩ := Prod.mk.inj e
      obtain ⟨i3,i4⟩ := Prod.mk.inj e2
      simp only [W,U,c] at i1 i2 i3 i4
      exact same z (s4.subset hz) t (s4.subset ht) (by omega) (by omega) (by omega))
  have s5 := sub5.trans s4
  simp only [lenBox,hc] at boundF
  have tail : v5.length ≤ m*lF.length := by
    rw [← hb, ← lenBox B]
    refine coding (nv.sublist s5) (box B lF) (fun z => (b z.2,F z)) ?_ ?_
    · intro z hz
      exact memBox.mpr ⟨mb _ (sites z (s5.subset hz)).2.1,memF z hz⟩
    intro z hz t ht e
    obtain ⟨e1,e2⟩ := Prod.mk.inj e
    have ez := sites z (s5.subset hz)
    have et := sites t (s5.subset ht)
    simp only [F,U,c] at e2
    have first := inj _ ez.1 _ et.1 (by omega)
    exact same z (s5.subset hz) t (s5.subset ht) (congrArg a first) (congrArg b first) e1
  have advance {a b u l r i : Nat} (hx : a ≤ i*b) (hy : b*u ≤ 4*l*r) :
      a*u ≤ (i*4)*l*r := by
    apply Nat.le_trans (Nat.mul_le_mul_right _ hx)
    rw [Nat.mul_assoc i b, Nat.mul_assoc i 4 l, Nat.mul_assoc i]
    exact Nat.mul_le_mul_left _ hy
  have h6 := budget boundD
    (advance (i:=2) half1 boundE)
    (advance (a:=v.length) (i:=4) (by omega) boundU)
    (advance (a:=v.length) (i:=8) (by omega) boundW)
    (advance (a:=v.length) (i:=16) (by omega) boundF)
    (by omega)
  calc
    xs.length^12 = (xs.length^2)^6 := Nat.pow_mul _ 2 6
    _ ≤ (8*m*v.length)^6 := Nat.pow_le_pow_left l _
    _ = (8*m)^6 * v.length^6 := Nat.mul_pow _ _ _
    _ ≤ (8*m)^6 * (2^25*m^17) := Nat.mul_le_mul_left _ h6
    _ = 2^43*m^23 := by grind

theorem forkHit (xs : List Nat) (nd : xs.Nodup) (X Y Z : List Int)
    (hX : X.length = m) (hY : Y.length = m) (hZ : Z.length = m)
    (hm : 0 < m) (r : Int) (hr : r = 2 ∨ r = 6)
    (h : ∀ x ∈ xs, Hit X Y Z r x) :
    xs.length^12 ≤ 2^43 * m^23 := by
  classical
  have sel (x : Nat) : ∃ a b : Int, x ∈ xs →
      a ∈ X ∧ b ∈ Y ∧ a+b ∈ Z ∧ 3*a-b = r*(x:Int) := by
    by_cases hx : x ∈ xs
    · obtain ⟨a,b,ha⟩ := h x hx
      exact ⟨a,b,fun _ => ha⟩
    · exact ⟨0,0,fun e => False.elim (hx e)⟩
  let a x := Classical.choose (sel x)
  let b x := Classical.choose (Classical.choose_spec (sel x))
  have H (x : Nat) (hx : x ∈ xs) :
      a x ∈ X ∧ b x ∈ Y ∧ a x+b x ∈ Z ∧ 3*a x-b x = r*(x:Int) :=
    Classical.choose_spec (Classical.choose_spec (sel x)) hx
  apply forkBound xs nd a b X Y Z hX hY hZ hm (fun x hx => (H x hx).1)
    (fun x hx => (H x hx).2.1) (fun x hx => (H x hx).2.2.1)
  intro x hx y hy e
  rw [(H x hx).2.2.2,(H y hy).2.2.2] at e
  rcases hr with rfl|rfl <;> omega

/-- Uniform in k. The exponent 12/23 exceeds 1/2. -/
theorem branching {k N : Nat} {A : List Nat} (hk : 4 ≤ k) (sat : Maximal k N A) :
    N^12 ≤ 2^55 * A.length^23 := by
  classical
  by_cases hN : N=0
  · simp [hN]
  have hm : 0 < A.length := by
    rcases covering hk sat 0 (by omega) with ⟨a,b,ha,_⟩|⟨a,b,ha,_⟩ <;>
      simpa [sitesOf] using List.length_pos_of_mem ha
  let p (x : Nat) := decide (EndSlot A x)
  let u := (List.range N).filter p
  let v := (List.range N).filter (fun x => !(p x))
  have count : N = u.length + v.length := by simpa only [List.length_range] using splitCount (List.range N) p
  have large : ∃ n, N ≤ 2*n ∧ n^12 ≤ 2^43 * A.length^23 := by
    by_cases hu : v.length ≤ u.length
    · refine ⟨u.length,by omega,forkHit u (List.nodup_range.sublist List.filter_sublist)
        (sitesOf A 1) (sitesOf A 1) (sitesOf A 2) (by simp [sitesOf]) (by simp [sitesOf])
        (by simp [sitesOf]) hm 2 (.inl rfl) ?_⟩
      intro x hx
      exact of_decide_eq_true (List.mem_filter.mp hx).2
    · refine ⟨v.length,by omega,forkHit v (List.nodup_range.sublist List.filter_sublist)
        (sitesOf A 1) (sitesOf A (-3)) (sitesOf A (-2)) (by simp [sitesOf]) (by simp [sitesOf])
        (by simp [sitesOf]) hm 6 (.inr rfl) ?_⟩
      intro x hx
      obtain ⟨h1,h2⟩ := List.mem_filter.mp hx
      exact (covering hk sat x (List.mem_range.mp h1)).resolve_left (by simpa [p] using h2)
  obtain ⟨n,hn,en⟩ := large
  apply Nat.le_trans (Nat.pow_le_pow_left hn 12)
  rw [Nat.mul_pow]
  apply Nat.le_trans (Nat.mul_le_mul_left (2^12) en)
  rw [← Nat.mul_assoc]
  exact Nat.le_refl _

#print axioms forkBound
#print axioms branching
end SlotBound
