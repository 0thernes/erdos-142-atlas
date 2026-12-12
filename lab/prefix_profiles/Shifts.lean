import Std

set_option autoImplicit false

namespace Peak

def Free (S : List Nat) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x < y → y < z → x + z ≠ 2*y

def Good (S : List Nat) (n : Nat) : Prop :=
  S.Nodup ∧ (∀ x ∈ S, x < n) ∧ Free S

private def bucket (B : List (Nat × Nat)) (d : Nat) :=
  B.filter (fun p => p.1 == d)

private theorem partition_size {α : Type} (l : List α) (p : α → Bool) :
    (l.filter p).length + (l.filter (fun x => !p x)).length = l.length := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    cases h : p x <;> simp [h] <;> omega

private theorem split (B : List (Nat × Nat)) (d : Nat) :
    (bucket B d).length + (B.filter (fun p => !(p.1 == d))).length = B.length := by
  exact partition_size B (fun p => p.1 == d)

private theorem other (B : List (Nat × Nat)) {d e : Nat} (hne : d ≠ e) :
    bucket (B.filter (fun p => !(p.1 == d))) e = bucket B e := by
  unfold bucket
  rw [List.filter_filter]
  apply congrArg (fun f => B.filter f)
  funext p
  by_cases h : p.1 = d
  · simp [h, hne]
  · simp [h]

private theorem over (m b d t : Nat) (B : List (Nat × Nat)) (ht : 0 < t)
    (h : ∀ e, d ≤ e → e < d+t → b < m * (bucket B e).length) :
    t*b < m*B.length := by
  induction t generalizing d B with
  | zero => omega
  | succ t ih =>
    have h₀ := h d (by omega) (by omega)
    let C := B.filter (fun p => !(p.1 == d))
    have htotal : m * B.length = m * (bucket B d).length + m * C.length := by
      rw [← Nat.mul_add, split]
    rw [Nat.succ_mul]
    by_cases hz : t = 0
    · rw [hz, Nat.zero_mul]
      omega
    have htail : t*b < m*C.length := by
      apply ih (d+1) C (by omega)
      intro e h₁ h₂
      dsimp only [C]
      rw [other B (by omega : d ≠ e)]
      exact h e (by omega) (by omega)
    omega

private theorem average (B : List (Nat × Nat)) (d t : Nat) (ht : 0 < t) :
    ∃ e, d ≤ e ∧ e < d+t ∧ t * (bucket B e).length ≤ B.length := by
  apply Classical.byContradiction
  intro hn
  apply Nat.lt_irrefl (t*B.length)
  apply over t B.length d t B ht
  intro e h₁ h₂
  exact Nat.lt_of_not_le (fun h => hn ⟨e, h₁, h₂, h⟩)

/-- Each old point and two donor entries nominate at most one translation
and one middle entry to discard. Truncation at zero may overcount. -/
private def candidates (S T : List Nat) : List (Nat × Nat) :=
  S.flatMap fun x => T.flatMap fun y => T.map fun z => (x+z-2*y, y)

private theorem length_flat {α β : Type} (l : List α) (f : α → List β)
    (k : Nat) (hf : ∀ a, (f a).length = k) :
    (l.flatMap f).length = l.length * k := by
  induction l with
  | nil => simp
  | cons x l ih => simp [hf, ih, Nat.succ_mul, Nat.add_comm]

private theorem length_candidates (S T : List Nat) :
    (candidates S T).length = S.length*T.length*T.length := by
  unfold candidates
  rw [Nat.mul_assoc]
  apply length_flat
  intro x
  apply length_flat
  intro y
  simp

private def bad (S T : List Nat) (d : Nat) : List Nat :=
  (bucket (candidates S T) d).map Prod.snd

private theorem marked {S T : List Nat} {x y z d : Nat}
    (hx : x ∈ S) (hy : y ∈ T) (hz : z ∈ T) (he : x + (z+d) = 2 * (y+d)) :
    y ∈ bad S T d := by
  apply List.mem_map.mpr
  refine ⟨(x+z-2*y,y), List.mem_filter.mpr ⟨?_, ?_⟩, rfl⟩
  · exact List.mem_flatMap.mpr ⟨x, hx, List.mem_flatMap.mpr ⟨y, hy,
      List.mem_map.mpr ⟨z, hz, rfl⟩⟩⟩
  · change (x+z-2*y == d) = true
    exact beq_iff_eq.mpr (by omega)

theorem shift (S T : List Nat) (M L t : Nat) (hS : Good S M) (hT : Good T L) (ht : 0 < t) :
    ∃ U : List Nat, Good U (L + (2*M + t)) ∧ (∀ x, x < M → (x ∈ U ↔ x ∈ S)) ∧
      t*T.length ≤ t*U.length + S.length*T.length*T.length := by
  obtain ⟨d, lo, hi, hd⟩ := average (candidates S T) (2*M) t ht
  let p := fun y : Nat => decide (y ∈ bad S T d)
  let R := T.filter p
  let Q := T.filter (fun y => !p y)
  let V := Q.map (fun y => y+d)
  have mem : ∀ u ∈ V, ∃ y ∈ T, y ∉ bad S T d ∧ y+d=u := by
    intro u hu
    obtain ⟨y, hy, he⟩ := List.mem_map.mp hu
    refine ⟨y, (List.mem_filter.mp hy).1, ?_, he⟩
    simpa [p] using (List.mem_filter.mp hy).2
  have box : ∀ u ∈ V, d ≤ u ∧ u < L + (2*M+t) := by
    intro u hu
    obtain ⟨y, hy, _, rfl⟩ := mem u hu
    have := hT.2.1 y hy
    omega
  refine ⟨S ++ V, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · refine List.nodup_append.mpr ⟨hS.1, ?_, ?_⟩
    · have hQ : Q.Nodup := List.filter_sublist.nodup hT.1
      apply List.pairwise_map.mpr
      exact List.Pairwise.imp (by intro a b hab; dsimp; omega) hQ
    · intro x hx y hy
      have := hS.2.1 x hx
      have := (box y hy).1
      omega
  · intro x hx
    rcases List.mem_append.mp hx with h|h
    · have := hS.2.1 x h
      omega
    · exact (box x h).2
  · intro x hx y hy z hz xy yz he
    rcases List.mem_append.mp hz with zs|zv
    · have := hS.2.1 z zs
      have xs := (List.mem_append.mp hx).resolve_right (fun h => by have := (box x h).1; omega)
      have ys := (List.mem_append.mp hy).resolve_right (fun h => by have := (box y h).1; omega)
      exact hS.2.2 x xs y ys z zs xy yz he
    · have := (box z zv).1
      have yv := (List.mem_append.mp hy).resolve_left (fun h => by have := hS.2.1 y h; omega)
      obtain ⟨b, hb, nb, rfl⟩ := mem y yv
      obtain ⟨c, hc, _, rfl⟩ := mem z zv
      rcases List.mem_append.mp hx with xs|xv
      · exact nb (marked xs hb hc he)
      · obtain ⟨a, ha, _, rfl⟩ := mem x xv
        exact hT.2.2 a ha b hb c hc (by omega) (by omega) (by omega)
  · intro x hx
    rw [List.mem_append]
    exact or_iff_left (fun h => by have := (box x h).1; omega)
  · have hR : R.Nodup := List.filter_sublist.nodup hT.1
    have bound : R.length ≤ (bad S T d).length := by
      apply hR.length_le_of_subset
      intro y hy
      simpa [p] using (List.mem_filter.mp hy).2
    rw [bad, List.length_map] at bound
    have cost := Nat.le_trans (Nat.mul_le_mul_left t bound) hd
    rw [length_candidates] at cost
    have parts : R.length + Q.length = T.length := partition_size T p
    have total := congrArg (fun n => t*n) parts
    change t*(R.length+Q.length) = t*T.length at total
    rw [Nat.mul_add] at total
    rw [List.length_append, show V.length = Q.length from List.length_map _, Nat.mul_add]
    omega

#print axioms shift

end Peak
