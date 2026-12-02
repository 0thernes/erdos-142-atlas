import IntervalMaximum

/-! Endpoint completions for P6, the minimum size of an inclusion-maximal
progression-free set. Sites range over [0,N) and all differences are positive. -/
namespace Erdos142Patched.Saturation

/-- A set is admissible and adjoining any missing interval site creates an AP. -/
def MaximalFree (k N : Nat) (S : List Nat) : Prop :=
  IntervalAdmissible k N S ∧ ∀ x < N, x ∉ S → ¬ APFreeList k (x :: S)

/-- In a newly completed AP the new site occurs among its terms. -/
theorem completion_witness {k : Nat} {S : List Nat} {x : Nat}
    (free : APFreeList k S) (blocked : ¬ APFreeList k (x :: S)) :
    ∃ a d i : Nat, 0 < d ∧ i < k ∧ x = a+i*d ∧ ∀ j < k, a+j*d ∈ x :: S := by
  classical
  simp only [APFreeList, Classical.not_forall] at blocked
  obtain ⟨a, d, hd, terms, _⟩ := blocked
  have member : ∃ i < k, a+i*d = x := by
    apply Classical.byContradiction
    intro h
    apply free a d hd
    intro i hi
    exact (List.mem_cons.mp (terms i hi)).resolve_left (fun eq => h ⟨i, hi, eq⟩)
  obtain ⟨i, hi, heq⟩ := member
  exact ⟨a, d, i, hd, hi, heq.symm, terms⟩

/-- A missing point of a maximal set for k ≥ 4 is an endpoint of a three-term
AP whose other two sites are already selected. The integer equality avoids
subtraction at the left boundary. -/
theorem missing_endpoint {k N : Nat} (hk : 4 ≤ k) {S : List Nat}
    (h : MaximalFree k N S) {x : Nat} (hx : x < N) (absent : x ∉ S) :
    ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ x+v = 2*u := by
  obtain ⟨a, d, i, hd, hi, heq, terms⟩ := completion_witness h.1.2.2 (h.2 x hx absent)
  have selected (j : Nat) (hj : j < k) (hne : j ≠ i) : a+j*d ∈ S := by
    apply (List.mem_cons.mp (terms j hj)).resolve_left
    intro eq
    rw [heq] at eq
    exact hne (Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel eq))
  by_cases room : i + 2 < k
  · refine ⟨a+(i+1)*d, selected _ (by omega) (by omega),
            a+(i+2)*d, selected _ room (by omega), ?_, ?_⟩
    · simp only [Nat.add_mul, Nat.one_mul, Nat.two_mul]
      omega
    · simp only [heq, Nat.add_mul, Nat.one_mul, Nat.two_mul]
      omega
  · let j := i-2
    have index : i = j + 2 := by dsimp [j]; omega
    refine ⟨a+(j+1)*d, selected _ (by omega) (by omega),
            a+j*d, selected _ (by omega) (by omega), ?_, ?_⟩
    · simp only [Nat.add_mul, Nat.one_mul]
      omega
    · simp only [heq, index, Nat.add_mul, Nat.one_mul, Nat.two_mul]
      omega

/-- Every interval point is represented by an ordered pair of selected sites.
For a selected point the diagonal pair is allowed. -/
theorem interval_covered {k N : Nat} (hk : 4 ≤ k) {S : List Nat}
    (h : MaximalFree k N S) {x : Nat} (hx : x < N) :
    ∃ u ∈ S, ∃ v ∈ S, x+v = 2*u := by
  by_cases mem : x ∈ S
  · exact ⟨x, mem, x, mem, by omega⟩
  · obtain ⟨u, hu, v, hv, _, eq⟩ := missing_endpoint hk h hx mem
    exact ⟨u, hu, v, hv, eq⟩

private def candidates (centres ends : List Nat) : List Nat :=
  centres.flatMap (fun u => ends.map (fun v => 2*u-v))

private theorem candidate_length (centres ends : List Nat) :
    (candidates centres ends).length = centres.length * ends.length := by
  induction centres with
  | nil => simp [candidates]
  | cons u tail ih =>
    change (ends.map (fun v => 2*u-v) ++ candidates tail ends).length = _
    simp [ih, Nat.succ_mul, Nat.add_comm]

private theorem mem_candidates {centres ends : List Nat} {u v x : Nat}
    (hu : u ∈ centres) (hv : v ∈ ends) (eq : x+v = 2*u) :
    x ∈ candidates centres ends :=
  List.mem_flatMap.mpr ⟨u, hu, List.mem_map.mpr ⟨v, hv, by omega⟩⟩

/-- Every maximal k-free set on N sites with k ≥ 4 has size at least √N. -/
theorem square_bound {k N : Nat} (hk : 4 ≤ k) {S : List Nat} (h : MaximalFree k N S) :
    N ≤ S.length * S.length := by
  have sub : List.range N ⊆ candidates S S := by
    intro x hx
    obtain ⟨u, hu, v, hv, eq⟩ := interval_covered hk h (List.mem_range.mp hx)
    exact mem_candidates hu hv eq
  simpa [candidate_length] using (List.nodup_range.length_le_of_subset sub)

/-- The endpoint v in x+v=2u has the same parity as x. Each parity class
therefore has a separate counting constraint. -/
theorem parity_bound {k N : Nat} (hk : 4 ≤ k) {S : List Nat} (h : MaximalFree k N S)
    (b : Nat) :
    ((List.range N).filter (fun x => x%2 == b)).length ≤
      S.length * (S.filter (fun v => v%2 == b)).length := by
  let selected := S.filter (fun v => v%2 == b)
  have sub : (List.range N).filter (fun x => x%2 == b) ⊆ candidates S selected := by
    intro x hx
    obtain ⟨hbound, hpar⟩ := List.mem_filter.mp hx
    obtain ⟨u, hu, v, hv, eq⟩ := interval_covered hk h (List.mem_range.mp hbound)
    have parity : v%2 = b := by
      have := beq_iff_eq.mp hpar
      omega
    exact mem_candidates hu (List.mem_filter.mpr ⟨hv, by simp [parity]⟩) eq
  simpa [selected, candidate_length] using
    (List.Nodup.length_le_of_subset (List.nodup_range.filter (fun x => x%2 == b)) sub)

private theorem parity_partition (S : List Nat) :
    (S.filter (fun x => x%2 == 0)).length + (S.filter (fun x => x%2 == 1)).length =
    S.length := by
  induction S with
  | nil => rfl
  | cons x xs ih =>
    have hx : x%2 = 0 ∨ x%2 = 1 := by omega
    rcases hx with even | odd <;> simp [*] <;> omega

private theorem range_parity_lower (N b : Nat) (hb : b < 2) :
    N/2 ≤ ((List.range N).filter (fun x => x%2 == b)).length := by
  have pairs (n : Nat) : ((List.range (2*n)).filter (fun x => x%2 == b)).length = n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have ev : (2*n)%2 = 0 := by omega
      have od : (2*n+1)%2 = 1 := by omega
      have cases : b = 0 ∨ b = 1 := by omega
      rw [Nat.mul_succ, List.range_succ, List.range_succ, List.filter_append,
          List.filter_append]
      rcases cases with rfl | rfl <;> simp [ev, od, ih]
  by_cases even : N = 2*(N/2)
  · conv => rhs; rw [even, pairs]
    exact Nat.le_refl _
  · have odd : N = 2*(N/2)+1 := by omega
    conv => rhs; rw [odd, List.range_succ, List.filter_append, List.length_append, pairs]
    omega

/-- An odd size s gives the stronger bound N ≤ s(s−1)+1. -/
theorem odd_size_bound {k N : Nat} (hk : 4 ≤ k) {S : List Nat} (h : MaximalFree k N S)
    (odd : S.length%2 = 1) : N ≤ S.length * (S.length-1) + 1 := by
  let t := S.length/2
  have small : ∃ b < 2, (S.filter (fun x => x%2 == b)).length ≤ t := by
    have split := parity_partition S
    by_cases he : (S.filter (fun x => x%2 == 0)).length ≤ t
    · exact ⟨0, by decide, he⟩
    · exact ⟨1, by decide, by dsimp [t] at *; omega⟩
  obtain ⟨b, hb, smaller⟩ := small
  have half := Nat.le_trans (range_parity_lower N b hb)
    (Nat.le_trans (parity_bound hk h b) (Nat.mul_le_mul_left S.length smaller))
  have pred : S.length-1 = t+t := by dsimp [t]; omega
  rw [pred, Nat.mul_add]
  omega

/-- For example, five sites cannot saturate any interval of length at least 22. -/
theorem minimum_six {k N : Nat} (hk : 4 ≤ k) (hN : 22 ≤ N) {S : List Nat}
    (h : MaximalFree k N S) : 6 ≤ S.length := by
  by_cases small : S.length ≤ 4
  · have bound := Nat.le_trans (square_bound hk h) (Nat.mul_le_mul small small)
    omega
  by_cases five : S.length = 5
  · have bound := odd_size_bound hk h (by simp [five])
    rw [five] at bound
    omega
  omega

/-- On three sites the middle gap in {0,2} is blocked only as a midpoint. -/
theorem three_term_boundary :
    MaximalFree 3 3 [0,2] ∧ ¬ (∃ u ∈ [0,2], ∃ v ∈ [0,2], 1 + v = 2*u) := by
  constructor
  · refine ⟨⟨by decide, ?_, ?_⟩, ?_⟩
    · intro x hx
      simp at hx
      omega
    · intro a d hd ht
      have h0 := ht 0 (by decide)
      have h1 := ht 1 (by decide)
      have h2 := ht 2 (by decide)
      simp at h0 h1 h2
      omega
    · intro x hx absent free
      simp at absent
      have eq : x = 1 := by omega
      apply free 0 1 (by decide)
      intro i hi
      simp [eq]
      omega
  · decide

/-- A maximal set on [0,N) extends to one on [0,N+1) by keeping its list
or adjoining just N. Previously blocked sites stay blocked. -/
theorem maximal_one_site_extension {k N : Nat} {S : List Nat} (h : MaximalFree k N S) :
    ∃ T, MaximalFree k (N+1) T ∧ (T = S ∨ T = N :: S) := by
  classical
  have fresh : N ∉ S := fun hm => (Nat.lt_irrefl N) (h.1.2.1 N hm)
  by_cases added : APFreeList k (N :: S)
  · refine ⟨N :: S, ⟨⟨List.nodup_cons.mpr ⟨fresh, h.1.1⟩, ?_, added⟩, ?_⟩, Or.inr rfl⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hs
      · omega
      · exact Nat.lt_succ_of_lt (h.1.2.1 x hs)
    · intro x hx absent free
      have ne : x ≠ N := fun eq => absent (eq ▸ List.mem_cons_self)
      have old : x ∉ S := fun hs => absent (List.mem_cons_of_mem _ hs)
      apply h.2 x (by omega) old
      intro a d hd terms
      apply free a d hd
      intro i hi
      rcases List.mem_cons.mp (terms i hi) with eq | hs
      · exact List.mem_cons.mpr (Or.inl eq)
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hs)
  · refine ⟨S, ⟨⟨h.1.1, fun x hx => Nat.lt_succ_of_lt (h.1.2.1 x hx), h.1.2.2⟩, ?_⟩,
      Or.inl rfl⟩
    intro x hx absent
    by_cases eq : x = N
    · simpa [eq] using added
    · exact h.2 x (by omega) absent

/-- Any maximal set can be extended over m extra sites at a cost of at most m. -/
theorem maximal_finite_extension {k N : Nat} {S : List Nat} (h : MaximalFree k N S) (m : Nat) :
    ∃ T, MaximalFree k (N+m) T ∧ (∀ x ∈ S, x ∈ T) ∧ T.length ≤ S.length + m := by
  induction m with
  | zero => exact ⟨S, h, fun _ hx => hx, Nat.le_refl _⟩
  | succ m ih =>
    obtain ⟨U, hu, incl, bound⟩ := ih
    obtain ⟨T, ht, rfl | rfl⟩ := maximal_one_site_extension hu
    · exact ⟨_, ht, incl, by omega⟩
    · exact ⟨_, ht, fun x hx => List.mem_cons_of_mem _ (incl x hx), by simp; omega⟩

#print axioms maximal_one_site_extension
#print axioms maximal_finite_extension


#print axioms missing_endpoint
#print axioms interval_covered
#print axioms square_bound
#print axioms parity_bound
#print axioms odd_size_bound
#print axioms minimum_six
#print axioms three_term_boundary
end Erdos142Patched.Saturation

