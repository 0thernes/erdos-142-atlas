-- SPDX-License-Identifier: Apache-2.0 OR MIT
-- Alexander Stephen Donahue, 2026. Lean 4.35.0, Std only.
import PathBound
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000

namespace SlotBound

/-- Offsets from the common pivot. The missing site is at offset h. -/
inductive Config : Int → Int → Int → Int → Int → Prop where
  | edge : Config (-1) 1 3 2 1
  | near : Config 1 2 3 4 2
  | inner : Config 2 1 3 5 4

def Window (A : List Nat) (h t s u w : Int) (x : Nat) : Prop :=
  ∃ a b : Int, a + h*b = (x:Int) ∧ a ∈ sitesOf A 1 ∧
    a + t*b ∈ sitesOf A 1 ∧ a + s*b ∈ sitesOf A 1 ∧
    a + u*b ∈ sitesOf A 1 ∧ a + w*b ∈ sitesOf A 1

/-- The three stored coordinates determine the target on the second row.
    If the target fixes its witness, the remaining entries are forced. -/
theorem Config.decode {h t s u w : Int} (cfg : Config h t s u w)
    {a b c d e f A B C D E F : Int}
    (p : a + t*b = A + t*B) (q : a + s*c = A + s*C) (r : d + w*f = D + w*F)
    (l₁ : a + u*b = d + u*e) (l₂ : a + u*c = d + u*f)
    (r₁ : A + u*B = D + u*E) (r₂ : A + u*C = D + u*F) :
    d + h*e = D + h*E ∧ (d = D → e = E → a = A ∧ b = B ∧ c = C ∧ f = F) := by
  cases cfg <;> omega

/-- A collision at the pivot followed by a collision of two projections.
    Both counting steps retain at least half the rows by degree trimming. -/
theorem windowBound (xs : List Nat) (nd : xs.Nodup) (A : List Nat) (hm : 0 < A.length)
    {h t s u w : Int} (cfg : Config h t s u w)
    (cov : ∀ x ∈ xs, Window A h t s u w x) :
    xs.length^4 ≤ 8^2 * 2 * 4 * A.length^7 := by
  classical
  let m := A.length
  let R := sitesOf A 1
  have len : R.length = m := by simp [R, sitesOf, m]
  have sel (x : Nat) : ∃ a b : Int, x ∈ xs →
      a + h*b = (x:Int) ∧ a ∈ R ∧ a + t*b ∈ R ∧ a + s*b ∈ R ∧
      a + u*b ∈ R ∧ a + w*b ∈ R := by
    by_cases hx : x ∈ xs
    · obtain ⟨a,b,ha⟩ := cov x hx
      exact ⟨a,b,fun _ => ha⟩
    · exact ⟨0,0,fun e => False.elim (hx e)⟩
  let a x := Classical.choose (sel x)
  let b x := Classical.choose (Classical.choose_spec (sel x))
  have H (x) (hx : x ∈ xs) :
      a x + h*b x = (x:Int) ∧ a x ∈ R ∧ a x + t*b x ∈ R ∧ a x + s*b x ∈ R ∧
      a x + u*b x ∈ R ∧ a x + w*b x ∈ R :=
    Classical.choose_spec (Classical.choose_spec (sel x)) hx
  have inj (x) (hx : x ∈ xs) (y) (hy : y ∈ xs) (e : a x + h*b x = a y + h*b y) :
      x=y := by
    rw [(H x hx).1, (H y hy).1] at e
    omega
  obtain ⟨z,sz,lz,dz⟩ := heavy a a R R m hm len len xs
    (fun x hx => (H x hx).2.1) (fun x hx => (H x hx).2.1)
  let v := glue z z a a
  have nv : v.Nodup := ndGlue (nd.sublist sz) (nd.sublist sz) _ _
  have l : xs.length^2 ≤ 8 * m * v.length := by
    have h₀ : xs.length * z.length ≤ 4*m * v.length :=
      grow z z a a _ _ (fun x hx => (dz x hx).1)
    rw [Nat.pow_two]
    apply Nat.le_trans (Nat.mul_le_mul_left _ lz)
    rw [Nat.mul_left_comm xs.length 2]
    exact Nat.le_trans (Nat.mul_le_mul_left 2 h₀) (by
      rw [← Nat.mul_assoc, ← Nat.mul_assoc]; exact Nat.le_refl _)
  have sites (j : Nat × Nat) (hj : j ∈ v) : j.1 ∈ xs ∧ j.2 ∈ xs ∧ a j.1 = a j.2 :=
    ⟨sz.subset (memGlue.mp hj).1.1, sz.subset (memGlue.mp hj).1.2, (memGlue.mp hj).2⟩
  let key (j : Nat × Nat) := (a j.1 + u*b j.1, a j.1 + u*b j.2)
  have cols (j) (hj : j ∈ v) : key j ∈ box R R := by
    obtain ⟨jx,jy,eq⟩ := sites j hj
    exact memBox.mpr ⟨(H _ jx).2.2.2.2.1, by rw [eq]; exact (H _ jy).2.2.2.2.1⟩
  obtain ⟨W,sW,lW,dW⟩ := heavy key key (box R R) (box R R) (m*m) (Nat.mul_pos hm hm)
    (by rw [lenBox,len]) (by rw [lenBox,len]) v cols cols
  have good (j) (hj : j ∈ W) := sites j (sW.subset hj)
  let paths := glue W W key key
  have np : paths.Nodup := ndGlue (nv.sublist sW) (nv.sublist sW) _ _
  have lower : v.length * W.length ≤ 4*(m*m) * paths.length :=
    grow W W key key _ _ (fun j hj => (dW j hj).1)
  let code (p : (Nat × Nat) × (Nat × Nat)) :=
    ((a p.1.1 + t*b p.1.1, a p.1.1 + s*b p.1.2), a p.2.1 + w*b p.2.2)
  have upper : paths.length ≤ m*m*m := by
    have card : (box (box R R) R).length = m*m*m := by simp only [lenBox,len]
    rw [← card]
    apply coding np _ code
    · rintro ⟨i,j⟩ hp
      obtain ⟨⟨hi,hj⟩,_⟩ := memGlue.mp hp
      obtain ⟨ix,iy,ei⟩ := good i hi
      obtain ⟨_,jy,ej⟩ := good j hj
      change ((a i.1 + t*b i.1, a i.1 + s*b i.2), a j.1 + w*b j.2) ∈ _
      exact memBox.mpr ⟨memBox.mpr ⟨(H _ ix).2.2.1, by rw [ei]; exact (H _ iy).2.2.2.1⟩,
        by rw [ej]; exact (H _ jy).2.2.2.2.2⟩
    · rintro ⟨i,j⟩ hp ⟨k,n⟩ hq eq
      obtain ⟨⟨hi,hj⟩,el⟩ := memGlue.mp hp
      obtain ⟨⟨hk,hn⟩,er⟩ := memGlue.mp hq
      obtain ⟨ix,iy,ei⟩ := good i hi
      obtain ⟨jx,jy,ej⟩ := good j hj
      obtain ⟨kx,ky,ek⟩ := good k hk
      obtain ⟨nx,ny,en⟩ := good n hn
      obtain ⟨ec,ew⟩ := Prod.mk.inj eq
      obtain ⟨et,es⟩ := Prod.mk.inj ec
      obtain ⟨l₁,l₂⟩ := Prod.mk.inj el
      obtain ⟨r₁,r₂⟩ := Prod.mk.inj er
      have de := cfg.decode et es ew l₁ l₂ r₁ r₂
      have jn : j.1 = n.1 := inj _ jx _ nx de.1
      obtain ⟨ea,eb,ec',ef⟩ := de.2 (congrArg a jn) (congrArg b jn)
      refine Prod.ext (Prod.ext (inj _ ix _ kx ?_) (inj _ iy _ ky ?_))
        (Prod.ext jn (inj _ jy _ ny ?_))
      · rw [ea,eb]
      · rw [← ei,← ek,ea,ec']
      · rw [← ej,← en,jn,ef]
  have l₂ : v.length^2 ≤ 2 * (4*(m*m) * (m*m*m)) := by
    rw [Nat.pow_two]
    apply Nat.le_trans (Nat.mul_le_mul_left _ lW)
    rw [Nat.mul_left_comm v.length 2]
    exact Nat.mul_le_mul_left _ (Nat.le_trans lower (Nat.mul_le_mul_left _ upper))
  calc
    xs.length^4 = (xs.length^2)^2 := Nat.pow_mul _ 2 2
    _ ≤ (8*m*v.length)^2 := Nat.pow_le_pow_left l _
    _ = (8*m)^2 * v.length^2 := Nat.mul_pow _ _ _
    _ ≤ (8*m)^2 * (2 * (4*(m*m) * (m*m*m))) := Nat.mul_le_mul_left _ l₂
    _ = 8^2 * 2 * 4 * A.length^7 := by
      simp only [m, Nat.mul_pow]
      grind

/-- Separate overlapping classes without losing points. -/
theorem threeCases (P Q R : Nat → Prop) (N m C e f : Nat)
    (cov : ∀ x < N, P x ∨ Q x ∨ R x)
    (p : ∀ xs : List Nat, xs.Nodup → (∀ x ∈ xs, P x) → xs.length^e ≤ C * m^f)
    (q : ∀ xs : List Nat, xs.Nodup → (∀ x ∈ xs, Q x) → xs.length^e ≤ C * m^f)
    (r : ∀ xs : List Nat, xs.Nodup → (∀ x ∈ xs, R x) → xs.length^e ≤ C * m^f) :
    N^e ≤ 3^e * C * m^f := by
  classical
  let F (x : Nat) := decide (P x)
  let G (x : Nat) := decide (Q x)
  let u := (List.range N).filter F
  let t := (List.range N).filter (fun x => !(F x))
  let v := t.filter G
  let w := t.filter (fun x => !(G x))
  have count : N = u.length + t.length := by
    simpa only [List.length_range] using splitCount (List.range N) F
  have count' : t.length = v.length + w.length := splitCount t G
  have nd : t.Nodup := List.nodup_range.sublist List.filter_sublist
  have bu := p u (List.nodup_range.sublist List.filter_sublist)
    (fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2)
  have bv := q v (nd.sublist List.filter_sublist)
    (fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2)
  have bw := r w (nd.sublist List.filter_sublist) (by
    intro x hx
    obtain ⟨ht,hq⟩ := List.mem_filter.mp hx
    obtain ⟨hr,hp⟩ := List.mem_filter.mp ht
    exact ((cov x (List.mem_range.mp hr)).resolve_left (by simpa [F] using hp)).resolve_left
      (by simpa [G] using hq))
  have large : ∃ n, N ≤ 3*n ∧ n^e ≤ C*m^f := by
    by_cases hu : N ≤ 3*u.length
    · exact ⟨_,hu,bu⟩
    by_cases hv : N ≤ 3*v.length
    · exact ⟨_,hv,bv⟩
    exact ⟨w.length, by omega, bw⟩
  obtain ⟨n,hn,en⟩ := large
  apply Nat.le_trans (Nat.pow_le_pow_left hn e)
  rw [Nat.mul_pow, Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ en

/-- Restrict a blocking progression to six consecutive sites and reverse
    as necessary. A site in A can use the constant progression. -/
theorem sixCover {k N : Nat} {A : List Nat} (hk : 6 ≤ k) (sat : Maximal k N A)
    (x : Nat) (hx : x < N) :
    Window A (-1) 1 3 2 1 x ∨ Window A 1 2 3 4 2 x ∨ Window A 2 1 3 5 4 x := by
  classical
  by_cases mem : x ∈ A
  · have e : (x:Int) ∈ sitesOf A 1 := by simpa using inSites 1 mem
    exact Or.inl ⟨x,0,by simp,e,by simp [e],by simp [e],by simp [e],by simp [e]⟩
  obtain ⟨a,d,hd,h⟩ := sat.2.2.2 x hx mem
  have ex : ∃ j, j < k ∧ a+j*d=x := by
    apply Classical.byContradiction
    intro hn
    apply sat.2.2.1 a d hd
    intro j hj
    exact (List.mem_cons.mp (h j hj)).resolve_left (fun e => hn ⟨j,hj,e⟩)
  obtain ⟨j,hj,rfl⟩ := ex
  have entry (i : Nat) (hi : i < k) (ne : i ≠ j) (z : Int)
      (eq : z = ((a+i*d : Nat) : Int)) : z ∈ sitesOf A 1 := by
    have he := (List.mem_cons.mp (h i hi)).resolve_left
      (fun e => ne (Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel e)))
    rw [eq]
    simpa using inSites 1 he
  have casesJ : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ ∃ i, j = i+4 := by
    by_cases hh : 4 ≤ j
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨j-4,by omega⟩)))
    omega
  rcases casesJ with rfl|rfl|rfl|rfl|⟨i,rfl⟩
  · refine Or.inl ⟨(a:Int)+d,d,by omega,?_,?_,?_,?_,?_⟩
    · exact entry 1 (by omega) (by decide) _ (by omega)
    · exact entry 2 (by omega) (by decide) _ (by omega)
    · exact entry 4 (by omega) (by decide) _ (by omega)
    · exact entry 3 (by omega) (by decide) _ (by omega)
    · exact entry 2 (by omega) (by decide) _ (by omega)
  · refine Or.inr (Or.inl ⟨a,d,by omega,?_,?_,?_,?_,?_⟩)
    · exact entry 0 (by omega) (by decide) _ (by omega)
    · exact entry 2 (by omega) (by decide) _ (by omega)
    · exact entry 3 (by omega) (by decide) _ (by omega)
    · exact entry 4 (by omega) (by decide) _ (by omega)
    · exact entry 2 (by omega) (by decide) _ (by omega)
  · refine Or.inr (Or.inr ⟨a,d,by omega,?_,?_,?_,?_,?_⟩)
    · exact entry 0 (by omega) (by decide) _ (by omega)
    · exact entry 1 (by omega) (by decide) _ (by omega)
    · exact entry 3 (by omega) (by decide) _ (by omega)
    · exact entry 5 (by omega) (by decide) _ (by omega)
    · exact entry 4 (by omega) (by decide) _ (by omega)
  · refine Or.inr (Or.inr ⟨(a:Int)+5*d,-(d:Int),by omega,?_,?_,?_,?_,?_⟩)
    · exact entry 5 (by omega) (by decide) _ (by omega)
    · exact entry 4 (by omega) (by decide) _ (by omega)
    · exact entry 2 (by omega) (by decide) _ (by omega)
    · exact entry 0 (by omega) (by decide) _ (by omega)
    · exact entry 1 (by omega) (by decide) _ (by omega)
  · refine Or.inl ⟨((a+(i+3)*d:Nat):Int),-(d:Int),by simp only [Nat.add_mul]; omega,
      ?_,?_,?_,?_,?_⟩
    · exact entry (i+3) (by omega) (by omega) _ rfl
    · exact entry (i+2) (by omega) (by omega) _ (by simp only [Nat.add_mul]; omega)
    · exact entry i (by omega) (by omega) _ (by simp only [Nat.add_mul]; omega)
    · exact entry (i+1) (by omega) (by omega) _ (by simp only [Nat.add_mul]; omega)
    · exact entry (i+2) (by omega) (by omega) _ (by simp only [Nat.add_mul]; omega)

/-- The exponent 4/7 holds uniformly for all lengths at least six. -/
theorem sixSaturation {k N : Nat} {A : List Nat} (hk : 6 ≤ k) (sat : Maximal k N A) :
    N^4 ≤ 3^4 * 2^9 * A.length^7 := by
  classical
  by_cases hN : N=0
  · simp [hN]
  have hm : 0 < A.length := by
    rcases sixCover hk sat 0 (by omega) with ⟨a,b,_,ha,_⟩|⟨a,b,_,ha,_⟩|⟨a,b,_,ha,_⟩ <;>
      simpa [sitesOf] using List.length_pos_of_mem ha
  exact threeCases _ _ _ N A.length (8^2 * 2 * 4) 4 7 (sixCover hk sat)
    (fun xs nd => windowBound xs nd A hm .edge)
    (fun xs nd => windowBound xs nd A hm .near)
    (fun xs nd => windowBound xs nd A hm .inner)

#print axioms windowBound
#print axioms sixSaturation
end SlotBound
