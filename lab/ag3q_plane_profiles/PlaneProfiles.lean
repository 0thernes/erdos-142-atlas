import NoCertificate734

/-!
Plane-level incidence patterns for the affine blocker problem at size 734.
A row specifies a plane excess x, a family k, a positive multiplicity
and a list of line occupancies. Family 0 consists of parallel lines,
family 1 of lines through an external point, and family 2 of lines
through an internal point. The equations retain only aggregate counts.
-/

namespace AG3Q.Profiles
open Barrier

structure Row where
  x : Nat
  k : Nat
  mult : Nat
  hits : List Nat

def valid (r : Row) : Bool :=
  decide (r.x < 32 ∧ r.k < 3 ∧ 0 < r.mult) &&
  decide (r.hits.length = if r.k = 0 then 19 else 20) &&
  decide (sumNat r.hits = 37+r.x+(if r.k = 2 then 19 else 0)) &&
  r.hits.all (fun i => decide (1 ≤ i ∧ i ≤ 19))

def frequency (ts : List Block) (x i : Nat) : Nat :=
  sumNat (ts.map fun t => if t.i = i then t.mult * t.xs.count x else 0)

def degree (x k : Nat) : Nat :=
  if k = 0 then 20 else if k = 1 then 361 - (37+x) else 37+x

def factor (i k : Nat) : Nat :=
  if k = 0 then 1 else if k = 1 then 19-i else i

def family (rs : List Row) (x k : Nat) : List Row :=
  rs.filter (fun r => r.x == x && r.k == k)

def projected (us : List Row) (i : Nat) : Nat :=
  sumNat (us.map fun r => r.mult * r.hits.count i)

def matchesAt (ts : List Block) (rs : List Row) (x k : Nat) : Bool :=
  let us := family rs x k
  decide (sumNat (us.map Row.mult) = degree x k * frequency ts x 0) &&
    (List.range 19).all (fun j =>
      decide (projected us (j+1) = factor (j+1) k * frequency ts x (j+1)))

def extendsAt (ts : List Block) (rs : List Row) (x : Nat) : Bool :=
  (List.range 3).all (fun k => matchesAt ts rs x k)

def extendsAll (ts : List Block) (rs : List Row) : Bool :=
  rs.all valid && (List.range 32).all (extendsAt ts rs)

/-- The enlarged system includes the unchanged upper-level equations. -/
def solution (d : Nat) (ts : List Block) (rs : List Row) : Prop :=
  Barrier.check d ts = true ∧ extendsAll ts rs = true

theorem incidence (ts : List Block) (rs : List Row) (h : extendsAll ts rs = true)
    (x k : Nat) (hx : x < 32) (hk : k < 3) :
    (∀ r ∈ family rs x k, r.x = x ∧ r.k = k ∧ valid r = true) ∧
    sumNat ((family rs x k).map Row.mult) = degree x k * frequency ts x 0 ∧
    ∀ i, 1 ≤ i → i ≤ 19 →
      projected (family rs x k) i = factor i k * frequency ts x i := by
  simp only [extendsAll,extendsAt,Bool.and_eq_true,list_all_iff] at h
  have hu := h.2 x (List.mem_range.mpr hx) k (List.mem_range.mpr hk)
  simp only [matchesAt,Bool.and_eq_true,decide_eq_true_eq,list_all_iff] at hu
  refine ⟨?_,hu.1,?_⟩
  · intro r hr
    simp only [family,List.mem_filter,Bool.and_eq_true,beq_iff_eq] at hr
    exact ⟨hr.2.1,hr.2.2,h.1 r hr.1⟩
  · intro i hlo hhi
    have hi := hu.2 (i-1) (List.mem_range.mpr (by omega))
    rw [Nat.sub_add_cancel hlo] at hi
    exact hi

private theorem positive_term {α : Type} {z : α} (us : List α) (f : α → Nat)
    (h : z ∈ us) (hz : 0 < f z) : 0 < sumNat (us.map f) := by
  induction us with
  | nil => simp at h
  | cons a us ih =>
    simp only [List.map_cons,sumNat_cons]
    rcases List.mem_cons.mp h with ha | hu
    · subst a
      omega
    · have := ih hu
      omega

private theorem residue_two (xs : List Nat) (h : ∀ i ∈ xs, i%3 = 2) :
    sumNat xs % 3 = (2*xs.length)%3 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have ha := h a (List.mem_cons_self)
    have hx := ih (fun i hi => h i (List.mem_cons_of_mem a hi))
    rw [sumNat_cons,List.length_cons]
    omega

/-- An exterior point of a 66-point plane sees 20 lines with total 66.
Their occupancies cannot all be 2 modulo 3. -/
theorem exterior_cut (ts : List Block) (rs : List Row) (h : extendsAll ts rs = true)
    (hm : 0 < frequency ts 29 0)
    (hf : ∀ i, 1 ≤ i → i ≤ 19 → 0 < frequency ts 29 i → i%3 = 2) : False := by
  obtain ⟨hrows,hsize,ht⟩ := incidence ts rs h 29 1 (by decide) (by decide)
  obtain ⟨r,hr⟩ : ∃ r, r ∈ family rs 29 1 := by
    cases hu : family rs 29 1 with
    | nil =>
      rw [hu] at hsize
      have hp := Nat.mul_pos (show 0 < degree 29 1 by decide) hm
      rw [← hsize] at hp
      exact False.elim (Nat.lt_irrefl 0 hp)
    | cons r _ => exact ⟨r,List.mem_cons_self⟩
  obtain ⟨hx,hk,hv⟩ := hrows r hr
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,list_all_iff,hx,hk,
    show ¬(1 : Nat) = 0 by decide,show ¬(1 : Nat) = 2 by decide,↓reduceIte] at hv
  obtain ⟨⟨⟨hpos,hlen⟩,hsum⟩,hb⟩ := hv
  have hall : ∀ i ∈ r.hits, i%3 = 2 := by
    intro i hi
    obtain ⟨hl,hu⟩ := hb i hi
    have hp : 0 < projected (family rs 29 1) i :=
      positive_term (family rs 29 1) (fun (u : Row) => u.mult * u.hits.count i) hr
        (Nat.mul_pos hpos.2.2 (List.count_pos_iff.mpr hi))
    rw [ht i hl hu] at hp
    apply hf i hl hu
    exact Nat.pos_of_ne_zero (by intro h0; rw [h0,Nat.mul_zero] at hp; omega)
  have hh := residue_two r.hits hall
  omega

theorem first_profile :
    0 < frequency patterns 29 0 ∧
    (List.range 19).all (fun j => decide (0 < frequency patterns 29 (j+1) →
      (j+1)%3 = 2)) = true := by
  decide +kernel

def dilate (m : Nat) (ts : List Block) : List Block :=
  ts.map (fun t => { t with mult := m * t.mult })

theorem frequency_dilate (m x i : Nat) (ts : List Block) :
    frequency (dilate m ts) x i = m * frequency ts x i := by
  induction ts with
  | nil => simp [frequency,dilate]
  | cons t ts ih =>
    change frequency ({ t with mult := m * t.mult } :: dilate m ts) x i = _
    unfold frequency at *
    simp only [List.map_cons,sumNat_cons,ih,Nat.mul_add]
    by_cases h : t.i = i <;> simp [h,Nat.mul_assoc]

/-- Clearing further denominators cannot allow a rational extension. -/
theorem scaled_not_extendible (m : Nat) (hm : 0 < m) (rs : List Row) :
    extendsAll (dilate m patterns) rs = false := by
  cases h : extendsAll (dilate m patterns) rs with
  | false => rfl
  | true =>
    have hf := first_profile.2
    rw [list_all_iff] at hf
    have hp : 0 < frequency (dilate m patterns) 29 0 := by
      rw [frequency_dilate]
      exact Nat.mul_pos hm first_profile.1
    refine False.elim (exterior_cut _ rs h hp ?_)
    intro i hi hj hc
    have he := hf (i-1) (List.mem_range.mpr (by omega))
    rw [Nat.sub_add_cancel hi,decide_eq_true_eq] at he
    rw [frequency_dilate] at hc
    exact he (Nat.pos_of_ne_zero (by intro h0; rw [h0,Nat.mul_zero] at hc; omega))

theorem original_not_extendible (rs : List Row) : extendsAll patterns rs = false := by
  have h := scaled_not_extendible 1 (by decide) rs
  have hd : ∀ ts, dilate 1 ts = ts := by
    intro ts
    induction ts with
    | nil => rfl
    | cons t ts ih =>
      change { t with mult := 1 * t.mult } :: dilate 1 ts = _
      rw [ih,Nat.one_mul]
  rwa [hd] at h

end AG3Q.Profiles
