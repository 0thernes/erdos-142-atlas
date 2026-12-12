import Degree

set_option autoImplicit false
namespace EdgeTransfer
noncomputable section

def gate (Y S : Site) : ℝ := if Y ⊆ S then 1 else 0

def slack (E S : Site) : ℝ := ((E.card : ℝ) - 1) - ∑ i ∈ E, bit i S

/-- Row degree of an SOS certificate, pointwise on the admissible family.
The ambient coordinates may include unused labels. -/
def SOS (ok : Site → Prop) (r : ℕ) (p : Fn) : Prop :=
  ∃ (m : ℕ) (g : ℕ → Fn), (∀ j ∈ Finset.range m, Deg r (g j)) ∧
    ∀ S, ok S → ∑ j ∈ Finset.range m, (g j S)^2 = p S

theorem gate_deg (Y : Site) : Deg Y.card (gate Y) := by
  induction Y using Finset.induction_on with
  | empty =>
    unfold gate
    simpa using Deg.const 0 1
  | @insert i Y hi ih =>
    rw [Finset.card_insert_of_notMem hi]
    have e : gate (insert i Y) = fun S => bit i S * gate Y S := by
      funext S
      by_cases h : i ∈ S <;> simp [gate, bit, Finset.insert_subset_iff, h]
    rw [e]
    exact ih.coord i

theorem slack_deg (E : Site) : Deg 1 (slack E) := by
  refine Deg.sub (.const _ _) (deg_sum E bit ?_)
  intro i _
  simpa only [mul_one] using (Deg.const 0 1).coord i

theorem slack_full (E : Site) : slack E E = -1 := by
  have h : ∑ i ∈ E, bit i E = ∑ _i ∈ E, (1 : ℝ) :=
    Finset.sum_congr rfl (fun i hi => by simp [bit, hi])
  rw [slack, h]
  simp

theorem slack_context {E Y S : Site} (h : Disjoint E Y) :
    slack E (S ∪ Y) = slack E S := by
  unfold slack
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  simp [bit, Finset.disjoint_left.mp h hi]

/-- Vanishing on all strict context slices lets us strip one degree per
context label. Agreement of the output is needed only on the punctured cube. -/
theorem peel {E Y : Site} {r : ℕ} {f : Fn} (h : Deg r f)
    (dis : Disjoint E Y) (hr : Y.card ≤ r)
    (van : ∀ S : Site, S ⊂ E → ∀ T : Site, T ⊂ Y → f (S ∪ T) = 0) :
    ∃ g : Fn, Deg (r-Y.card) g ∧ ∀ S : Site, S ⊂ E → g S = f (S ∪ Y) := by
  induction Y using Finset.induction_on generalizing r f with
  | empty => exact ⟨f, by simpa using h, fun _ _ => by simp⟩
  | @insert i Y hi ih =>
    rw [Finset.card_insert_of_notMem hi] at hr ⊢
    have hiE : i ∉ E := fun e => Finset.disjoint_left.mp dis e (by simp)
    have eq (S T : Site) (u : S ⊂ E) (v : T ⊆ Y) :
        diff i f (S ∪ T) = f (S ∪ insert i T) := by
      have miss : i ∉ S ∪ T := by
        exact fun a => (Finset.mem_union.mp a).elim (fun m => hiE (u.1 m)) (fun m => hi (v m))
      have sub : T ⊂ insert i Y := ⟨v.trans (Finset.subset_insert _ _),
        fun q => hi (v (q (by simp)))⟩
      rw [diff, Finset.erase_eq_of_notMem miss, van S u T sub, sub_zero]
      congr 1
      ext x
      simp only [Finset.mem_insert, Finset.mem_union]
      tauto
    have dv : ∀ S : Site, S ⊂ E → ∀ T : Site, T ⊂ Y → diff i f (S ∪ T) = 0 := by
      intro S u T v
      rw [eq S T u v.1]
      apply van S u
      refine ⟨Finset.insert_subset_insert i v.1, fun b => v.2 ?_⟩
      intro x hx
      exact (Finset.mem_insert.mp (b (Finset.mem_insert_of_mem hx))).resolve_left
        (fun e => hi (e ▸ hx))
    obtain ⟨g, d, j⟩ := ih (h.delta i).1
      (Disjoint.mono_right (Finset.subset_insert _ _) dis) (by omega) dv
    refine ⟨g, by rwa [show r - (Y.card + 1) = r - 1 - Y.card by omega],
      fun S u => (j S u).trans (eq S Y u (by rfl))⟩

/-- The lower bound holds even if the certificate may use coordinates
outside the isolated configuration. -/
theorem obstruction {E Y : Site} {r : ℕ} {ok : Site → Prop}
    (dis : Disjoint E Y) (iso : ∀ S : Site, S ⊂ E → ∀ T : Site, T ⊆ Y → ok (S ∪ T))
    (extra : Y.card < r) (low : 2*(r-Y.card) < E.card) :
    ¬ SOS ok r (fun S => slack E S * (gate Y S)^2) := by
  have hr := extra.le
  have one : 1 ≤ 2*(r-Y.card) := by omega
  rintro ⟨m, g, dg, cert⟩
  have vanish (j : ℕ) (hj : j ∈ Finset.range m) (S : Site) (u : S ⊂ E)
      (T : Site) (v : T ⊂ Y) : g j (S ∪ T) = 0 := by
    have miss : ¬ Y ⊆ S ∪ T := by
      intro inc
      apply v.2
      intro x hx
      exact (Finset.mem_union.mp (inc hx)).resolve_left
        (fun a => Finset.disjoint_left.mp dis (u.1 a) hx)
    have z := cert _ (iso S u T v.1)
    simp [gate, miss] at z
    have b := Finset.single_le_sum (f := fun a => (g a (S ∪ T))^2)
      (fun a _ => sq_nonneg _) hj
    rw [z] at b
    exact sq_eq_zero_iff.mp (le_antisymm b (sq_nonneg _))
  have get (j : ℕ) : ∃ w : Fn, Deg (r-Y.card) w ∧
      ∀ S : Site, S ⊂ E → j ∈ Finset.range m → w S = g j (S ∪ Y) := by
    by_cases hj : j ∈ Finset.range m
    · obtain ⟨w, d, e⟩ := peel (dg j hj) dis hr (vanish j hj)
      exact ⟨w, d, fun S u _ => e S u⟩
    · exact ⟨_, Deg.const _ 0, fun _ _ q => (hj q).elim⟩
  choose w dw ew using get
  have hd : Deg (2*(r-Y.card)) (fun S => (∑ j ∈ Finset.range m, (w j S)^2) - slack E S) :=
    (deg_sum _ (fun j S => (w j S)^2)
      (fun j _ => (dw j).sq)).sub ((slack_deg E).mono one)
  have eq (S : Site) (u : S ⊂ E) : (∑ j ∈ Finset.range m, (w j S)^2) - slack E S = 0 := by
    rw [sub_eq_zero]
    calc
      _ = ∑ j ∈ Finset.range m, (g j (S ∪ Y))^2 := Finset.sum_congr rfl
        (fun j hj => by rw [ew j S u hj])
      _ = _ := by
        rw [cert _ (iso S u Y (by rfl))]
        simp [slack_context dis, gate]
  have impossible := hd.top low eq
  rw [slack_full, sub_eq_zero] at impossible
  have pos : (0 : ℝ) ≤ ∑ j ∈ Finset.range m, (w j E)^2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  rw [impossible] at pos
  exact (not_le.mpr (neg_lt_zero.mpr zero_lt_one)) pos

end
end EdgeTransfer
