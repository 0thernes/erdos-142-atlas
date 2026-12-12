import Std

/-!
# Vertex deletion and finite sampling

Hyperedges and samples are lists. Repetitions are counted with multiplicity.
Vertex lists for the ambient set and the samples are duplicate-free.
-/

namespace SamplingDeletion

abbrev Sites := List Nat
abbrev Family := List Sites

def total {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | a :: rest => f a + total f rest

def hit (e t : Sites) : Nat := if e ⊆ t then 1 else 0

def bad (edges : Family) (t : Sites) := total (fun e => hit e t) edges

def Independent (edges : Family) (u : Sites) : Prop :=
  ∀ e ∈ edges, ¬ e ⊆ u

def Valid (edges : Family) : Prop := ∀ e ∈ edges, e ≠ []

private theorem restrict {edges : Family} {u v : Sites}
    (i : Independent edges u) (s : v ⊆ u) : Independent edges v :=
  fun e he h => i e he (List.Subset.trans h s)

/-- One can destroy every contained edge by deleting at most one vertex per
contained edge, including when different edges need the same deletion. -/
theorem deletion (edges : Family) (t : Sites) (ve : Valid edges) (nt : t.Nodup) :
    ∃ u : Sites, u.Nodup ∧ u ⊆ t ∧ Independent edges u ∧
      t.length ≤ u.length + bad edges t := by
  induction edges with
  | nil => exact ⟨t, nt, List.Subset.refl t, by simp [Independent], by simp [bad,total]⟩
  | cons e es ih =>
    have vs : Valid es := fun f hf => ve f (by simp [hf])
    obtain ⟨u, nu, sub, ind, len⟩ := ih vs
    change t.length ≤ u.length + total _ es at len
    by_cases he : e ⊆ t
    · have ne := ve e (by simp)
      cases e with
      | nil => exact (ne rfl).elim
      | cons x xs =>
        have su : u.erase x ⊆ u := List.erase_subset ..
        refine ⟨u.erase x, nu.erase _, List.Subset.trans su sub, ?_, ?_⟩
        · intro f hf
          rcases List.mem_cons.mp hf with rfl | hf
          · intro h
            exact nu.not_mem_erase (h (by simp))
          · exact restrict ind su f hf
        · have loss := List.length_erase (a := x) (l := u)
          simp only [bad, total, hit, he, ↓reduceIte] at *
          split at loss <;> omega
    · refine ⟨u, nu, sub, ?_, ?_⟩
      · intro f hf
        rcases List.mem_cons.mp hf with rfl | hf
        · exact fun h => he (List.Subset.trans h sub)
        · exact ind f hf
      · simpa only [bad, total, hit, he, ↓reduceIte, Nat.zero_add] using len

/-- A witness and upper bound for an actual maximum, including the empty sample. -/
def IsMaximum (edges : Family) (t : Sites) (m : Nat) : Prop :=
  (∃ u : Sites, u.Nodup ∧ u ⊆ t ∧ Independent edges u ∧ u.length = m) ∧
  (∀ u : Sites, u.Nodup → u ⊆ t → Independent edges u → u.length ≤ m)

private theorem finiteMaximum (P : Nat → Prop) (z : P 0) (n : Nat) :
    ∃ m, P m ∧ ∀ i, P i → i ≤ n → i ≤ m := by
  induction n with
  | zero => exact ⟨0, z, fun _ _ h => h⟩
  | succ n ih =>
    by_cases h : P (n+1)
    · exact ⟨n+1, h, fun _ _ h' => h'⟩
    obtain ⟨m, hm, best⟩ := ih
    refine ⟨m, hm, fun i hi hi' => best i hi ?_⟩
    have hi'' : i ≠ n+1 := fun eq => h (eq ▸ hi)
    omega

theorem existsMaximum (edges : Family) (ve : Valid edges) (t : Sites) :
    ∃ m, IsMaximum edges t m := by
  let P := fun m => ∃ u : Sites, u.Nodup ∧ u ⊆ t ∧ Independent edges u ∧ u.length = m
  have z : P 0 := by
    refine ⟨[], by simp, by simp, ?_, rfl⟩
    intro e he sub
    have ne := ve e he
    cases e with
    | nil => exact ne rfl
    | cons x xs => exact List.not_mem_nil (sub (by simp : x ∈ x :: xs))
  obtain ⟨m, hm, best⟩ := finiteMaximum P z t.length
  exact ⟨m, hm, fun u nu sub ind =>
    best u.length ⟨u, nu, sub, ind, rfl⟩ (nu.length_le_of_subset sub)⟩

noncomputable def alpha (edges : Family) (ve : Valid edges) (t : Sites) :=
  Classical.choose (existsMaximum edges ve t)

theorem alphaSpec (edges : Family) (ve : Valid edges) (t : Sites) :
    IsMaximum edges t (alpha edges ve t) :=
  Classical.choose_spec (existsMaximum edges ve t)

private theorem totalAdd {α : Type} (f g : α → Nat) (xs : List α) :
    total (fun a => f a + g a) xs = total f xs + total g xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [total, ih]; omega

private theorem totalSwap {α β : Type} (f : α → β → Nat) (xs : List α) (ys : List β) :
    total (fun a => total (f a) ys) xs =
      total (fun b => total (fun a => f a b) xs) ys := by
  induction xs with
  | nil =>
    change 0 = total (fun _ => 0) ys
    induction ys with
    | nil => rfl
    | cons y ys iy => simpa only [total, Nat.zero_add] using iy
  | cons x xs ih =>
    simp only [total, ih]
    exact (totalAdd (f x) (fun b => total (fun a => f a b) xs) ys).symm

def present (x : Nat) (t : Sites) : Nat := if x ∈ t then 1 else 0

def pointMass (samples : Family) (x : Nat) := total (present x) samples
def edgeMass (samples : Family) (e : Sites) := total (hit e) samples

private theorem countFilter (t b : Sites) :
    total (fun x => present x t) b = (b.filter (fun x => decide (x ∈ t))).length := by
  induction b with
  | nil => rfl
  | cons x b ih =>
    by_cases h : x ∈ t
    · simp only [total, ih, List.filter_cons, decide_eq_true h, ite_true, List.length_cons]
      simp [present, h, Nat.add_comm]
    · simp only [total, ih, List.filter_cons, decide_eq_false h, Bool.false_eq_true, ite_false]
      simp [present, h]

private theorem countSites {b t : Sites} (nb : b.Nodup) (nt : t.Nodup) (st : t ⊆ b) :
    total (fun x => present x t) b = t.length := by
  rw [countFilter]
  apply List.Perm.length_eq
  apply (List.perm_ext_iff_of_nodup (List.filter_sublist.nodup nb) nt).mpr
  intro x
  simp only [List.mem_filter, decide_eq_true_eq]
  exact ⟨fun h => h.2, fun h => ⟨st h, h⟩⟩

/-- Cross-multiplied first moment bound. Dividing by a positive number
of samples gives the expectation inequality for the empirical distribution. -/
theorem empirical (edges samples : Family) (b : Sites)
    (ve : Valid edges) (nb : b.Nodup)
    (ok : ∀ t ∈ samples, t.Nodup ∧ t ⊆ b) :
    total (pointMass samples) b ≤
      total (alpha edges ve) samples + total (edgeMass samples) edges := by
  unfold pointMass edgeMass
  rw [totalSwap present b samples, totalSwap hit edges samples]
  induction samples with
  | nil => simp [total]
  | cons t ts ih =>
    obtain ⟨nt, st⟩ := ok t (by simp)
    have rest := ih (fun s hs => ok s (by simp [hs]))
    obtain ⟨u, nu, su, ind, len⟩ := deletion edges t ve nt
    have maxBound := (alphaSpec edges ve t).2 u nu su ind
    unfold bad at len
    simp only [total, countSites nb nt st]
    omega

theorem empiricalSub (edges samples : Family) (b : Sites)
    (ve : Valid edges) (nb : b.Nodup)
    (ok : ∀ t ∈ samples, t.Nodup ∧ t ⊆ b) :
    total (pointMass samples) b - total (edgeMass samples) edges ≤
      total (alpha edges ve) samples := by
  have h := empirical edges samples b ve nb ok
  omega

#print axioms deletion
#print axioms alphaSpec
#print axioms empirical
#print axioms empiricalSub
end SamplingDeletion
