/- SPDX-License-Identifier: Apache-2.0
   Integrate the sites shared with unmatched triples at density 3/7.
   The residual fair coordinates enter a read-twice estimate. -/
import Perfect
import Masks

open Finset E1.Finner E1.Perfect E1.Matching
namespace E1.Biased
variable {V : Type*} [DecidableEq V]
noncomputable section

def tilted (T : Finset V) (e : Finset V × Finset V) := (e.1 ∪ e.2) ∩ T
def internal (T : Finset V) (e : Finset V × Finset V) := common e ∪ tilted T e
def publicSites (T : Finset V) (e : Finset V × Finset V) := wings e \ T
def factor (T : Finset V) (e : Finset V × Finset V) (s : Finset V) : ℝ :=
  bias (tilted T e) (fun _ => 3/7) s * passes e s

theorem bias_allOn (A R : Finset V) (q : V → ℝ) (sub : R ⊆ A) :
    avg A (fun t => bias A q t * allOn R t) = ∏ x ∈ R, q x := by
  induction A using Finset.induction_on generalizing R with
  | empty =>
    have h : R = ∅ := eq_empty_of_forall_notMem (fun _ hx => notMem_empty _ (sub hx))
    simp [h, avg, bias, allOn]
  | @insert x A hx ih =>
    have aux (B : Finset V) (hB : B ⊆ A) (t : Finset V) :
        B ⊆ insert x t ↔ B ⊆ t := by
      refine ⟨fun inc y hy => (mem_insert.mp (inc hy)).resolve_left ?_,
        fun inc y hy => mem_insert_of_mem (inc hy)⟩
      exact fun eq => hx (eq ▸ hB hy)
    have eq (t : Finset V) : bias A q (insert x t) = bias A q t := by
      refine prod_congr rfl fun y hy => ?_
      have ne : y ≠ x := fun h => hx (h ▸ hy)
      simp only [mem_insert, ne, false_or]
    have h0 (t : Finset V) (ht : t ⊆ A) : bias (insert x A) q t =
        2 * (1 - q x) * bias A q t := by
      have no : x ∉ t := fun h => hx (ht h)
      unfold bias
      rw [prod_insert hx, ite_eq_right no]
    have h1 (t : Finset V) : bias (insert x A) q (insert x t) =
        2 * q x * bias A q t := by
      rw [← eq]
      unfold bias
      rw [prod_insert hx, ite_eq_left (mem_insert_self _ _)]
    rw [avg_insert hx]
    by_cases h : x ∈ R
    · have sb : R.erase x ⊆ A := by
        intro y hy
        obtain ⟨ne,hy'⟩ := mem_erase.mp hy
        exact (mem_insert.mp (sub hy')).resolve_left ne
      rw [← prod_erase_mul _ _ h, ← ih _ sb, ← avg_mul]
      refine avg_congr _ fun t ht => ?_
      have no : ¬ R ⊆ t := fun he => hx (ht (he h))
      have yes : R ⊆ insert x t ↔ R.erase x ⊆ t := by
        conv_lhs => rw [← insert_erase h]
        rw [insert_subset_iff,aux _ sb]
        simp
      simp only [allOn,no,yes,ite_false,h0 t ht,h1]
      ring
    · have sb : R ⊆ A := fun y hy =>
        (mem_insert.mp (sub hy)).resolve_left (fun ne => h (ne ▸ hy))
      rw [← ih _ sb]
      refine avg_congr _ fun t ht => ?_
      simp only [allOn,aux _ sb,h0 t ht,h1]
      ring

private theorem biased_mean {C T : Finset V} (_dis : Disjoint C T) (q : V → ℝ) :
    avg (C ∪ T) (fun t => bias T q t) = 1 := by
  have h := forced_bias T ∅ q
  simp only [forced, disjoint_empty_right, ite_true, inter_empty, prod_empty] at h
  rw [avg_restrict (A := T) subset_union_right]
  · exact h
  intro s t eq
  refine prod_congr rfl fun x hx => ?_
  have iff : x ∈ s ↔ x ∈ t := by
    simpa only [mem_inter,hx,and_true] using (show x ∈ s ∩ T ↔ x ∈ t ∩ T by rw [eq])
  simp only [iff]

private theorem occ {E C T s : Finset V} (ce : C ⊆ E) (dis : Disjoint C T)
    (hs : Disjoint s (C ∪ T)) :
    avg (C ∪ T) (fun t => bias T (fun _ => 3/7) t * allOn E (s ∪ t)) =
    allOn (E \ (C ∪ T)) s * (3/7:ℝ)^(E ∩ T).card * (1/2:ℝ)^C.card := by
  have eq (a b : Finset V) (ha : a ⊆ C) (hb : b ⊆ T) :
      allOn E (s ∪ (a ∪ b)) =
        allOn (E \ (C ∪ T)) s * allOn (E ∩ T) b * allOn C a := by
    have iff : E ⊆ s ∪ (a ∪ b) ↔ E \ (C ∪ T) ⊆ s ∧ E ∩ T ⊆ b ∧ C ⊆ a := by
      constructor
      · intro sub
        refine ⟨?_,?_,?_⟩
        · intro x hx
          obtain ⟨xe,no⟩ := mem_sdiff.mp hx
          exact (mem_union.mp (sub xe)).resolve_right
            (fun ab => no (union_subset_union ha hb ab))
        · intro x hx
          obtain ⟨xe,xt⟩ := mem_inter.mp hx
          have ab := (mem_union.mp (sub xe)).resolve_left
            (fun xs => disjoint_left.mp hs xs (mem_union_right _ xt))
          exact (mem_union.mp ab).resolve_left (fun xa => disjoint_left.mp dis (ha xa) xt)
        · intro x xc
          have ab := (mem_union.mp (sub (ce xc))).resolve_left
            (fun xs => disjoint_left.mp hs xs (mem_union_left _ xc))
          exact (mem_union.mp ab).resolve_right (fun xb => disjoint_left.mp dis xc (hb xb))
      · rintro ⟨outer,inner,core⟩ x xe
        by_cases h : x ∈ C ∪ T
        · apply mem_union_right
          rcases mem_union.mp h with xc | xt
          · exact mem_union_left _ (core xc)
          · exact mem_union_right _ (inner (mem_inter.mpr ⟨xe,xt⟩))
        exact mem_union_left _ (outer (mem_sdiff.mpr ⟨xe,h⟩))
    unfold allOn
    simp only [iff]
    split_ifs <;> first | tauto | norm_num
  have inner (a : Finset V) (ha : a ⊆ C) :
      avg T (fun b => bias T (fun _ => 3/7) (a ∪ b) * allOn E (s ∪ (a ∪ b))) =
      allOn C a * (allOn (E \ (C ∪ T)) s * (3/7:ℝ)^(E ∩ T).card) := by
    have hh := bias_allOn T (E ∩ T) (fun _ => 3/7) inter_subset_right
    rw [prod_const] at hh
    rw [← hh]
    rw [show ∀ w : ℝ, allOn C a * (allOn (E \ (C ∪ T)) s * w) =
          w * (allOn C a * allOn (E \ (C ∪ T)) s) from fun w => by ring, ← avg_mul]
    refine avg_congr _ fun b hb => ?_
    have h : bias T (fun _ => 3/7) (a ∪ b) = bias T (fun _ => 3/7) b := by
      refine prod_congr rfl fun x xt => ?_
      have xa : x ∉ a := fun z => disjoint_left.mp dis (ha z) xt
      simp only [mem_union,xa,false_or]
    rw [h,eq a b ha hb]
    ring
  rw [avg_union dis, avg_congr C inner, avg_mul, allOn_mean (a := C) Subset.rfl]
  rw [one_div_pow]
  ring

omit [DecidableEq V] in
private theorem plus (U : Finset V) (f g : Finset V → ℝ) :
    avg U (fun t => f t + g t) = avg U f + avg U g := by
  simp only [avg,sum_add_distrib,add_div]

omit [DecidableEq V] in
private theorem minus (U : Finset V) (f g : Finset V → ℝ) :
    avg U (fun t => f t - g t) = avg U f - avg U g := by
  simp only [avg,sum_sub_distrib,sub_div]

def test (k u v i j : ℝ) := 1 - k * (i*u + j*v - i*j*u*v)
def interpolate (f : ℝ → ℝ → ℝ) (p q : ℝ) :=
  f 0 0 + p * (f 1 0 - f 0 0) + q * (f 0 1 - f 0 0) +
    (p*q) * (f 1 1 + f 0 0 - f 0 1 - f 1 0)

private theorem twoEvents {A B : Finset V} (dis : Disjoint A B) (f : ℝ → ℝ → ℝ) :
    avg (A ∪ B) (fun s => f (allOn A s) (allOn B s)) =
      interpolate f (1 / (2:ℝ)^A.card) (1 / (2:ℝ)^B.card) := by
  have decomp (s : Finset V) (_hs : s ⊆ A ∪ B) :
      f (allOn A s) (allOn B s) =
        f 0 0 + allOn A s * (f 1 0 - f 0 0) + allOn B s * (f 0 1 - f 0 0) +
        allOn (A ∪ B) s * (f 1 1 + f 0 0 - f 0 1 - f 1 0) := by
    simp only [allOn,union_subset_iff]
    by_cases a : A ⊆ s <;> by_cases b : B ⊆ s <;> simp [a,b]
    ring
  rw [avg_congr (A ∪ B) decomp, plus, plus, plus, avg_const, avg_mul, avg_mul, avg_mul,
    allOn_mean (a := A) subset_union_left, allOn_mean (a := B) subset_union_right,
    allOn_mean (a := A ∪ B) Subset.rfl, card_union_of_disjoint dis, pow_add]
  unfold interpolate
  rw [one_div_mul_one_div]

private theorem mean_pair (T : Finset V) (e : Finset V × Finset V)
    (dis : Disjoint (common e) T) (s : Finset V) (hs : s ⊆ publicSites T e) :
    avg (internal T e) (fun t => factor T e (s ∪ t)) =
      test ((1/2:ℝ)^(common e).card) ((3/7:ℝ)^(e.1 ∩ T).card)
        ((3/7:ℝ)^(e.2 ∩ T).card)
        (allOn (e.1 \ internal T e) s) (allOn (e.2 \ internal T e) s) := by
  have dc : Disjoint (common e) (tilted T e) := dis.mono_right inter_subset_right
  have ds : Disjoint s (common e ∪ tilted T e) := by
    refine disjoint_left.mpr fun x xs xc => ?_
    obtain ⟨xw,notT⟩ := mem_sdiff.mp (hs xs)
    exact (mem_union.mp xc).elim (mem_sdiff.mp xw).2 (fun h => notT (mem_inter.mp h).2)
  let w := bias (tilted T e) (fun _ => (3/7:ℝ))
  have eq (t : Finset V) (_ht : t ⊆ internal T e) :
      factor T e (s ∪ t) = w t -
        (w t * allOn e.1 (s ∪ t) + w t * allOn e.2 (s ∪ t) -
         w t * allOn (e.1 ∪ e.2) (s ∪ t)) := by
    have same : w (s ∪ t) = w t := by
      refine prod_congr rfl fun x hx => ?_
      have no : x ∉ s := fun xs => disjoint_left.mp ds xs (mem_union_right _ hx)
      simp only [mem_union,no,false_or]
    change w (s ∪ t) * passes e (s ∪ t) = _
    rw [same]
    by_cases a : e.1 ⊆ s ∪ t <;> by_cases b : e.2 ⊆ s ∪ t <;>
      simp [passes, allOn, union_subset_iff, a,b]
  have ce : common e ⊆ e.1 ∪ e.2 := Subset.trans inter_subset_left subset_union_left
  have t1 : e.1 ∩ tilted T e = e.1 ∩ T := by ext; simp [tilted]; tauto
  have t2 : e.2 ∩ tilted T e = e.2 ∩ T := by ext; simp [tilted]; tauto
  have t3 : (e.1 ∪ e.2) ∩ tilted T e = (e.1 ∩ T) ∪ (e.2 ∩ T) := by
    ext; simp [tilted]; tauto
  have t4 : Disjoint (e.1 ∩ T) (e.2 ∩ T) := by
    refine disjoint_left.mpr fun x a b => ?_
    exact disjoint_left.mp dis (mem_inter.mpr ⟨(mem_inter.mp a).1,(mem_inter.mp b).1⟩)
      (mem_inter.mp a).2
  have both : allOn ((e.1 ∪ e.2) \ internal T e) s =
      allOn (e.1 \ internal T e) s * allOn (e.2 \ internal T e) s := by
    have u : (e.1 ∪ e.2) \ internal T e = (e.1 \ internal T e) ∪ (e.2 \ internal T e) := by
      ext; simp; tauto
    rw [u]
    unfold allOn
    simp only [union_subset_iff]
    split_ifs <;> first | tauto | norm_num
  rw [avg_congr _ eq,minus,minus,plus]
  unfold w internal
  rw [biased_mean dc,occ (C := common e) (E := e.1) inter_subset_left dc ds,
    occ (C := common e) (E := e.2) inter_subset_right dc ds,occ ce dc ds,t1,t2,t3,
    card_union_of_disjoint t4,pow_add]
  unfold internal at both
  rw [both]
  unfold test
  ring

/-- Exact second moment for every possible assignment of tilted sites
    outside the common part. All remaining fair sites stay public. -/
def cost (m l r : ℕ) : ℝ :=
  interpolate (fun i j => (test ((1/2:ℝ)^m) ((3/7:ℝ)^l) ((3/7:ℝ)^r) i j)^2)
    (1 / (2:ℝ)^(3 - (m+l))) (1 / (2:ℝ)^(3 - (m+r)))

theorem pair_exact (T : Finset V) (e : Finset V × Finset V)
    (ha : e.1.card = 3) (hb : e.2.card = 3) (dis : Disjoint (common e) T) :
    avg (publicSites T e) (fun s => (avg (internal T e) (fun t => factor T e (s ∪ t)))^2) =
      cost (common e).card (e.1 ∩ T).card (e.2 ∩ T).card := by
  let A := e.1 \ internal T e
  let B := e.2 \ internal T e
  have sep : Disjoint A B := by
    refine disjoint_left.mpr fun x xa xb => (mem_sdiff.mp xa).2 ?_
    exact mem_union_left _ (mem_inter.mpr ⟨(mem_sdiff.mp xa).1,(mem_sdiff.mp xb).1⟩)
  have eq : publicSites T e = A ∪ B := by
    ext x
    simp only [A,B,publicSites,wings,internal,tilted,common,mem_sdiff,mem_union,mem_inter]
    tauto
  have wing (a : Finset V) (sz : a.card = 3) (sub : common e ⊆ a)
      (inc : a ⊆ e.1 ∪ e.2) :
      (a \ internal T e).card = 3 - ((common e).card + (a ∩ T).card) := by
    have sides : a \ internal T e = a \ (common e ∪ (a ∩ T)) := by
      ext x
      by_cases hx : x ∈ a
      · simp only [internal,tilted,mem_sdiff,mem_union,mem_inter,hx,true_and]
        have h := mem_union.mp (inc hx)
        tauto
      · simp [hx]
    rw [sides,card_sdiff_of_subset (union_subset sub inter_subset_left),sz,
      card_union_of_disjoint (dis.mono_right inter_subset_right)]
  have l : A.card = 3 - ((common e).card + (e.1 ∩ T).card) :=
    wing _ ha inter_subset_left subset_union_left
  have r : B.card = 3 - ((common e).card + (e.2 ∩ T).card) :=
    wing _ hb inter_subset_right subset_union_right
  let f := fun i j => (test ((1/2:ℝ)^(common e).card) ((3/7:ℝ)^(e.1 ∩ T).card)
    ((3/7:ℝ)^(e.2 ∩ T).card) i j)^2
  calc
    _ = avg (publicSites T e) (fun s => f (allOn A s) (allOn B s)) :=
      avg_congr _ (fun s hs => congrArg (· ^ 2) (mean_pair T e dis s hs))
    _ = _ := by rw [eq,twoEvents sep f,l,r]; rfl

theorem pair_moment_strong (T : Finset V) (e : Finset V × Finset V)
    (ha : e.1.card = 3) (hb : e.2.card = 3) (ne : e.1 ≠ e.2) (adj : Adj e.1 e.2)
    (dis : Disjoint (common e) T) (ta : (e.1 ∩ T).card ≤ 1) (tb : (e.2 ∩ T).card ≤ 1)
    (dbl : (common e).card = 2 → tilted T e = ∅) :
    avg (publicSites T e) (fun s => (avg (internal T e) (fun t => factor T e (s ∪ t)))^2)
      ≤ 43/64 := by
  have ch : (common e).card = 1 ∨ (common e).card = 2 := by
    have lo : 0 < (common e).card := card_pos.mpr adj
    have hi : (common e).card < 3 := by
      by_contra! ge
      have a : common e ⊆ e.1 := inter_subset_left
      have b : common e ⊆ e.2 := inter_subset_right
      exact ne ((eq_of_subset_of_card_le a (ha ▸ ge)).symm.trans
        (eq_of_subset_of_card_le b (hb ▸ ge)))
    omega
  rw [pair_exact T e ha hb dis]
  rcases ch with m | m
  · have left : (e.1 ∩ T).card = 0 ∨ (e.1 ∩ T).card = 1 := by omega
    have right : (e.2 ∩ T).card = 0 ∨ (e.2 ∩ T).card = 1 := by omega
    rcases left with l | l <;> rcases right with r | r <;>
      rw [m,l,r] <;> norm_num [cost,interpolate,test]
  · have left : e.1 ∩ T = ∅ :=
      eq_empty_of_forall_notMem fun _ hx => notMem_empty _ (dbl m ▸
        (show _ ∈ tilted T e from mem_inter.mpr ⟨mem_union_left _ (mem_inter.mp hx).1,(mem_inter.mp hx).2⟩))
    have right : e.2 ∩ T = ∅ :=
      eq_empty_of_forall_notMem fun _ hx => notMem_empty _ (dbl m ▸
        (show _ ∈ tilted T e from mem_inter.mpr ⟨mem_union_right _ (mem_inter.mp hx).1,(mem_inter.mp hx).2⟩))
    rw [m,left,right]
    norm_num [cost,interpolate,test]

#print axioms pair_exact
#print axioms pair_moment_strong
end
end E1.Biased
