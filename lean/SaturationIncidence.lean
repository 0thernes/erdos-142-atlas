import SaturationEndpoints

/-! Double counting of two occupied positions in a witnessing progression
for each missing interval site. Sites range over [0,N); adding one to each
site gives the paper's interval [1,N] and preserves positive common differences.
Positions in a witnessing progression range from 0 to k−1. -/
namespace Erdos142Patched.Saturation

/-- The start and positive step of an arithmetic progression are determined
by its values at two specified, distinct positions. -/
theorem two_positions_determine {a b d e i j : Nat} (hij : i < j)
    (first : a+i*d=b+i*e) (second : a+j*d=b+j*e) : a=b ∧ d=e := by
  let gap := j-i
  have split : j=i+gap := by dsimp [gap]; omega
  rw [split, Nat.add_mul, Nat.add_mul] at second
  have equal : gap*d=gap*e := by omega
  have de := Nat.eq_of_mul_eq_mul_left (show 0 < gap by dsimp [gap]; omega) equal
  subst e
  exact ⟨by omega, rfl⟩

/-- Number of two-element subsets of an n-element set. -/
private def chooseTwo : Nat → Nat
  | 0 => 0
  | n+1 => chooseTwo n+n

private theorem twice_chooseTwo (n : Nat) : 2*chooseTwo n=n*(n-1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ n =>
      simp only [chooseTwo, Nat.mul_add, Nat.succ_sub_one, Nat.succ_mul, Nat.mul_succ] at ih ⊢
      omega

private def pairs (xs : List Nat) : List (Nat × Nat) :=
  match xs with
  | [] => []
  | a :: rest => rest.map (fun b => (a,b)) ++ pairs rest

private theorem length_pairs (xs : List Nat) : (pairs xs).length = chooseTwo xs.length := by
  induction xs with
  | nil => rfl
  | cons a rest ih => simp [pairs, ih, chooseTwo, Nat.add_comm]

private theorem mem_pairs {xs : List Nat} (sorted : xs.Pairwise (· < ·)) (a b : Nat) :
    (a,b) ∈ pairs xs ↔ a ∈ xs ∧ b ∈ xs ∧ a < b := by
  induction xs with
  | nil => simp [pairs]
  | cons x tail ih =>
    obtain ⟨lt, ordered⟩ := List.pairwise_cons.mp sorted
    simp only [pairs, List.mem_append, List.mem_map, Prod.mk.injEq, List.mem_cons, ih ordered]
    constructor
    · rintro (⟨z,hz,rfl,rfl⟩ | ⟨ha,hb,hab⟩)
      · exact ⟨Or.inl rfl,Or.inr hz,lt _ hz⟩
      · exact ⟨Or.inr ha,Or.inr hb,hab⟩
    · rintro ⟨ha,hb,hab⟩
      rcases ha with rfl | ha
      · exact Or.inl ⟨b,hb.resolve_left (by omega),rfl,rfl⟩
      · exact Or.inr ⟨ha,hb.resolve_left (by have := lt _ ha; omega),hab⟩

private theorem map_nodup_on {α β : Type} {xs : List α} (f : α → β) (nd : xs.Nodup)
    (inj : ∀ a ∈ xs, ∀ b ∈ xs, f a = f b → a=b) : (xs.map f).Nodup :=
  List.pairwise_map.mpr (nd.imp_of_mem fun ha hb ne eq => ne (inj _ ha _ hb eq))

private theorem pairs_nodup {xs : List Nat} (sorted : xs.Pairwise (· < ·)) : (pairs xs).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x tail ih =>
    obtain ⟨lt, ordered⟩ := List.pairwise_cons.mp sorted
    apply List.nodup_append.mpr
    refine ⟨map_nodup_on _ (ordered.imp Nat.ne_of_lt) (by simp), ih ordered, ?_⟩
    intro a ha b hb eq
    rcases List.mem_map.mp ha with ⟨y,_,rfl⟩
    subst b
    have h := ((mem_pairs ordered x y).mp hb).1
    exact (Nat.lt_irrefl x) (lt x h)

private theorem uniform_length {α β : Type} (xs : List α) (f : α → List β) (n : Nat)
    (len : ∀ x ∈ xs, (f x).length = n) : (xs.flatMap f).length = xs.length*n := by
  induction xs with
  | nil => simp
  | cons a tail ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    rw [len a (by simp), ih (fun x hx => len x (by simp [hx])), Nat.add_comm]

private structure Witness where
  start : Nat
  step : Nat
  missing : Nat
deriving Inhabited

private def Witness.valid (w : Witness) (S : List Nat) (k x : Nat) : Prop :=
  0 < w.step ∧ w.missing < k ∧ x=w.start+w.missing*w.step ∧
    ∀ j < k, j ≠ w.missing → w.start+j*w.step ∈ S

private theorem exists_witness {k N : Nat} {S : List Nat} (h : MaximalFree k N S)
    {x : Nat} (hx : x < N) (absent : x ∉ S) : ∃ w : Witness, w.valid S k x := by
  obtain ⟨a,d,m,hd,hm,eq,terms⟩ := completion_witness h.1.2.2 (h.2 x hx absent)
  refine ⟨⟨a,d,m⟩,hd,hm,eq,?_⟩
  intro j hj hne
  apply (List.mem_cons.mp (terms j hj)).resolve_left
  intro same
  rw [eq] at same
  exact hne (Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel same))

private def Witness.positions (w : Witness) (k : Nat) := (List.range k).erase w.missing

private def Witness.key (w : Witness) (ij : Nat × Nat) :=
  (ij, (w.start+ij.1*w.step, w.start+ij.2*w.step))

private def Witness.images (w : Witness) (k : Nat) :=
  (pairs (w.positions k)).map w.key

private theorem distinct_witness_keys {S : List Nat} {k x y : Nat} {w v : Witness}
    (wx : w.valid S k x) (vy : v.valid S k y) (absent : x ∉ S)
    {i j : Nat} (ij : i < j) (eq : w.key (i,j) = v.key (i,j)) : x=y := by
  obtain ⟨a,d⟩ := two_positions_determine ij
    (congrArg (fun z : (Nat × Nat) × (Nat × Nat) => z.2.1) eq)
    (congrArg (fun z : (Nat × Nat) × (Nat × Nat) => z.2.2) eq)
  obtain ⟨_,hm,xe,_⟩ := wx
  obtain ⟨_,_,ye,other⟩ := vy
  by_cases m : w.missing=v.missing
  · simp [xe,ye,a,d,m]
  · exact False.elim (absent (by simpa [xe,a,d] using other w.missing hm m))

/-- Double-count occupied position pairs in one completion per missing site.
This uses all pairs in each completion and allows the same occupied pair to
participate in several completions. -/
theorem saturation_pair_incidence {k N : Nat} (hk : 3 ≤ k) {S : List Nat}
    (h : MaximalFree k N S) :
    (k-2)*(N-S.length) ≤ k*(S.length*(S.length-1)/2) := by
  classical
  let inside := (List.range N).filter (fun x => decide (x ∈ S))
  let holes := (List.range N).filter (fun x => !decide (x ∈ S))
  have inside_iff (x : Nat) : x ∈ inside ↔ x ∈ S := by
    simp only [inside,List.mem_filter,List.mem_range,decide_eq_true_eq]
    exact ⟨And.right,fun hx => ⟨h.1.2.1 x hx,hx⟩⟩
  have holes_iff (x : Nat) : x ∈ holes ↔ x < N ∧ x ∉ S := by simp [holes]
  have sorted : inside.Pairwise (· < ·) := List.Pairwise.filter _ List.pairwise_lt_range
  have len_in : inside.length=S.length := Nat.le_antisymm
    (List.Nodup.length_le_of_subset (sorted.imp Nat.ne_of_lt) (fun x hx => (inside_iff x).mp hx))
    (h.1.1.length_le_of_subset (fun x hx => (inside_iff x).mpr hx))
  have size := (List.filter_append_perm (fun x => decide (x ∈ S)) (List.range N)).length_eq
  change (inside ++ holes).length = (List.range N).length at size
  simp only [List.length_append,List.length_range,len_in] at size
  have len_holes : holes.length = N-S.length := by omega
  let w (x : Nat) : Witness := if hw : ∃ v : Witness, v.valid S k x then hw.choose else default
  have valid {x : Nat} (hx : x ∈ holes) : (w x).valid S k x := by
    obtain ⟨bounded,absent⟩ := (holes_iff x).mp hx
    have ex := exists_witness h bounded absent
    simpa only [w,dite_eq_left ex] using ex.choose_spec
  have pos_sorted (v : Witness) : (v.positions k).Pairwise (· < ·) :=
    List.Pairwise.sublist List.erase_sublist List.pairwise_lt_range
  have pos_iff (v : Witness) (i : Nat) : i ∈ v.positions k ↔ i ≠ v.missing ∧ i < k := by
    simp only [Witness.positions, List.nodup_range.mem_erase_iff,List.mem_range]
  let incidences := holes.flatMap (fun x => (w x).images k)
  let target := (pairs (List.range k)).flatMap (fun q => (pairs inside).map (fun p => (q,p)))
  -- Equality of keys recovers the two positions, the progression, and its unique missing site.
  have nd : incidences.Nodup := by
    apply List.pairwise_flatMap.mpr
    constructor
    · intro x _
      exact map_nodup_on _ (pairs_nodup (pos_sorted (w x)))
        (fun a _ b _ eq => congrArg Prod.fst eq)
    · apply (List.nodup_range.filter _).imp_of_mem
      intro x y hx hy different u hu v hv eq
      obtain ⟨ij,hm,rfl⟩ := List.mem_map.mp hu
      obtain ⟨ij',hn,rfl⟩ := List.mem_map.mp hv
      obtain rfl : ij=ij' := congrArg Prod.fst eq
      obtain ⟨i,j⟩ := ij
      have lt := ((mem_pairs (pos_sorted (w x)) i j).mp hm).2.2
      exact different (distinct_witness_keys (valid hx) (valid hy) ((holes_iff x).mp hx).2 lt eq)
  have subset : ∀ z ∈ incidences, z ∈ target := by
    intro z hz
    obtain ⟨x,hx,hrow⟩ := List.mem_flatMap.mp hz
    obtain ⟨⟨i,j⟩,hp,rfl⟩ := List.mem_map.mp hrow
    obtain ⟨hi,hj,lt⟩ := (mem_pairs (pos_sorted (w x)) i j).mp hp
    obtain ⟨ine,ib⟩ := (pos_iff (w x) i).mp hi
    obtain ⟨jne,jb⟩ := (pos_iff (w x) j).mp hj
    have row := valid hx
    have piMem := (mem_pairs (xs := List.range k) List.pairwise_lt_range i j).mpr
      ⟨List.mem_range.mpr ib,List.mem_range.mpr jb,lt⟩
    refine List.mem_flatMap.mpr ⟨(i,j),piMem,List.mem_map.mpr ⟨_,?_,rfl⟩⟩
    apply (mem_pairs sorted _ _).mpr
    exact ⟨(inside_iff _).mpr (row.2.2.2 i ib ine),
      (inside_iff _).mpr (row.2.2.2 j jb jne),
      Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right lt row.1) _⟩
  -- Each hole contributes all pairs among the k−1 positions other than its own.
  have len_inc : incidences.length = holes.length * chooseTwo (k-1) := by
    apply uniform_length
    intro x hx
    have hm := (valid hx).2.1
    simp only [Witness.images,List.length_map,length_pairs,Witness.positions,
      List.length_erase_of_mem (List.mem_range.mpr hm),List.length_range]
  have len_tar : target.length = chooseTwo k * chooseTwo S.length := by
    change ((pairs (List.range k)).flatMap _).length = _
    rw [uniform_length _ _ (chooseTwo S.length) (by
      intro q hq
      simp [length_pairs,len_in]),length_pairs,List.length_range]
  have raw := nd.length_le_of_subset subset
  rw [len_inc,len_tar,len_holes] at raw
  have double := Nat.mul_le_mul_left 2 raw
  have cleaned : ((k-2)*(N-S.length))*(k-1) ≤ (k*chooseTwo S.length)*(k-1) := by
    calc
      _ = (N-S.length)*((k-1)*((k-1)-1)) := by
        have eq : (k-1)-1=k-2 := by omega
        rw [eq]; ac_rfl
      _ = 2*((N-S.length)*chooseTwo (k-1)) := by rw [← twice_chooseTwo]; ac_rfl
      _ ≤ 2*(chooseTwo k*chooseTwo S.length) := double
      _ = (2*chooseTwo k)*chooseTwo S.length := by ac_rfl
      _ = _ := by rw [twice_chooseTwo]; ac_rfl
  have cancel := Nat.le_of_mul_le_mul_right cleaned (by omega)
  simpa only [← twice_chooseTwo, Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using cancel

/-- One pair in [0,7) admits three different three-term completions. -/
theorem three_distinct_completions :
    ¬ APFreeList 3 [0,2,4] ∧ ¬ APFreeList 3 [3,2,4] ∧ ¬ APFreeList 3 [6,2,4] := by
  have contains (a d : Nat) (S : List Nat) (hd : 0 < d) (ha : a ∈ S)
      (hb : a+d ∈ S) (hc : a+2*d ∈ S) : ¬ APFreeList 3 S := by
    intro free
    apply free a d hd
    intro i hi
    have : i=0 ∨ i=1 ∨ i=2 := by omega
    rcases this with rfl | rfl | rfl <;> simp_all
  exact ⟨contains 0 2 _ (by decide) (by decide) (by decide) (by decide),
    contains 2 1 _ (by decide) (by decide) (by decide) (by decide),
    contains 2 2 _ (by decide) (by decide) (by decide) (by decide)⟩

#print axioms two_positions_determine
#print axioms saturation_pair_incidence
#print axioms three_distinct_completions

end Erdos142Patched.Saturation
