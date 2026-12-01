import BlockInduction

/-! Semantics of a four-term certificate's 2D recent occupancy bits and
D pending forbidden endpoints for any cutoff D. Ages are measured at the most recent one.
The finite file and its binary implementation are checked separately. -/
namespace Cutoff22Compression

open Cutoff22Induction

/-- Existing occupied sites would complete a progression at distance e ahead. -/
def Pending (h : History) (e : Nat) (D : Nat := 22) : Prop :=
  0 < e ∧ ∃ d i j k, d ≤ D ∧ e+i=d ∧ e+j=2*d ∧ e+k=3*d ∧ h i ∧ h j ∧ h k

@[ext] structure State where
  recent : Nat → Prop
  blocked : Nat → Prop

def compress (h : History) (D : Nat := 22) : State :=
  ⟨fun a => a < 2*D ∧ h a, fun e => Pending h e D⟩

theorem pending_range {D : Nat} {h : History} {e : Nat} (hit : Pending h e D) : e ≤ D := by
  obtain ⟨_,d,i,_,_,bound,hi,_⟩ := hit
  omega

theorem legal_iff {D : Nat} {h : History} {g : Nat} (pos : 0 < g) :
    Legal h g D ↔ ¬ (compress h D).blocked g := by
  constructor
  · rintro legal ⟨_,d,i,j,k,b,hi,hj,hk,ai,aj,ak⟩
    apply legal d (by omega) b
    simpa only [show d-g=i by omega, show 2*d-g=j by omega, show 3*d-g=k by omega] using
      And.intro ai (And.intro aj ak)
  · intro clean d lo hi ⟨a,b,c⟩
    exact clean ⟨pos,d,d-g,2*d-g,3*d-g,hi,by omega,by omega,by omega,a,b,c⟩

/-- As the gap advances, inherited forbidden endpoints shift left. The new
one can create a forbidden endpoint only by being the nearest of its three
predecessors. Its two remaining predecessors are read from the recent bits. -/
def step (s : State) (g : Nat) (D : Nat := 22) : State :=
  ⟨fun a => a < 2*D ∧ (a=0 ∨ ∃ i, s.recent i ∧ a=g+i),
   fun e => s.blocked (g+e) ∧ 0 < e ∨
     0 < e ∧ e ≤ D ∧ ∃ i j, g+i=e ∧ g+j=2*e ∧ s.recent i ∧ s.recent j⟩

private theorem old_site {D : Nat} {h : History} {g a : Nat} (hit : advanceAt D h g a) (pos : 0 < a) :
    ∃ i, h i ∧ a=g+i := by
  rcases hit with h0 | ⟨_,x,hx,eq⟩
  · omega
  · exact ⟨x,hx,eq⟩

private theorem shifted_pending {D : Nat} (h : History) {g : Nat} (pos : 0 < g) (e : Nat) :
    Pending (advanceAt D h g) e D ↔ (step (compress h D) g D).blocked e := by
  constructor
  · rintro ⟨ep,d,i,j,k,b,hi,hj,hk,ai,aj,ak⟩
    by_cases iz : i=0
    · have de : d=e := by omega
      obtain ⟨v,vh,ve⟩ := old_site aj (by omega)
      obtain ⟨w,wh,we⟩ := old_site ak (by omega)
      exact Or.inr ⟨ep,by omega,v,w,by omega,by omega,⟨by omega,vh⟩,by omega,wh⟩
    · obtain ⟨u,uh,ue⟩ := old_site ai (by omega)
      obtain ⟨v,vh,ve⟩ := old_site aj (by omega)
      obtain ⟨w,wh,we⟩ := old_site ak (by omega)
      exact Or.inl ⟨⟨by omega,d,u,v,w,b,by omega,by omega,by omega,uh,vh,wh⟩,ep⟩
  · rintro (⟨⟨_,d,i,j,k,b,hi,hj,hk,ai,aj,ak⟩,ep⟩ |
        ⟨ep,b,i,j,hi,hj,⟨_,ai⟩,⟨_,aj⟩⟩)
    · exact ⟨ep,d,g+i,g+j,g+k,b,by omega,by omega,by omega,
          Or.inr ⟨by omega,i,ai,rfl⟩, Or.inr ⟨by omega,j,aj,rfl⟩,
          Or.inr ⟨by omega,k,ak,rfl⟩⟩
    · exact ⟨ep,e,0,e,2*e,b,by omega,by omega,by omega,Or.inl rfl,
          Or.inr ⟨by omega,i,ai,hi.symm⟩, Or.inr ⟨by omega,j,aj,hj.symm⟩⟩

/-- Commutation with the actual age-list history update for arbitrary
histories, even before assuming that the proposed positive gap is legal. -/
theorem step_compress {D : Nat} (h : History) {g : Nat} (pos : 0 < g) :
    compress (advanceAt D h g) D = step (compress h D) g D := by
  have recEq : (compress (advanceAt D h g) D).recent = (step (compress h D) g D).recent := by
    funext a
    apply propext
    constructor
    · rintro ⟨b,h0 | ⟨_,i,ai,eq⟩⟩
      · exact ⟨b,Or.inl h0⟩
      · exact ⟨b,Or.inr ⟨i,⟨by omega,ai⟩,eq⟩⟩
    · rintro ⟨b,h0 | ⟨i,⟨_,ai⟩,eq⟩⟩
      · exact ⟨b,Or.inl h0⟩
      · exact ⟨b,Or.inr ⟨by omega,i,ai,eq⟩⟩
  have blockEq : (compress (advanceAt D h g) D).blocked = (step (compress h D) g D).blocked := by
    funext e
    exact propext (shifted_pending h pos e)
  exact State.ext recEq blockEq

/-- At a block start the independent reader has only the recent occupations.
It carries the row's remaining forbidden endpoints separately. At a leaf it
unites inherited prohibitions with those reconstructed from the full view. -/
def readerState (view : History) (inherited : Nat → Prop) (D : Nat := 22) : State :=
  ⟨(compress view D).recent, fun e => Pending view e D ∨ inherited e⟩

private theorem pending_mono {D : Nat} {small large : History} (incl : ∀ a, small a → large a)
    {e : Nat} : Pending small e D → Pending large e D := by
  rintro ⟨ep,d,i,j,k,b,eq1,eq2,eq3,ai,aj,ak⟩
  exact ⟨ep,d,i,j,k,b,eq1,eq2,eq3,incl _ ai,incl _ aj,incl _ ak⟩

theorem reader_at_checkpoint {D : Nat} (h : History) :
    readerState (compress h D).recent (compress h D).blocked D = compress h D := by
  apply State.ext
  · funext a
    apply propext
    exact ⟨fun v => v.2, fun v => ⟨v.1,v⟩⟩
  · funext e
    apply propext
    exact ⟨fun v => v.elim (pending_mono (fun _ hit => hit.2)) id, Or.inr⟩

theorem reader_step {D : Nat} (view : History) (inherited : Nat → Prop) {g : Nat} (pos : 0 < g) :
    readerState (advanceAt D view g) (fun e => 0 < e ∧ inherited (g+e)) D =
      step (readerState view inherited D) g D := by
  apply State.ext
  · have eq := congrArg State.recent (step_compress (D := D) view pos)
    exact eq
  · funext e
    apply propext
    change (Pending (advanceAt D view g) e D ∨ (0 < e ∧ inherited (g+e))) ↔ _
    rw [shifted_pending (D := D) view pos e]
    constructor
    · rintro (old | ⟨ep,carry⟩)
      · rcases old with ⟨hit,ep⟩ | fresh
        · exact Or.inl ⟨Or.inl hit,ep⟩
        · exact Or.inr fresh
      · exact Or.inl ⟨Or.inr carry,ep⟩
    · rintro (⟨hit | carry,ep⟩ | fresh)
      · exact Or.inl (Or.inl ⟨hit,ep⟩)
      · exact Or.inr ⟨ep,carry⟩
      · exact Or.inl (Or.inr fresh)

/-- Corpus row keys have 2D recent occupancy entries and D blocked gaps.
Agreement on precisely these entries is sufficient for state equality. -/
theorem compress_eq_of_bits {D : Nat} {h h' : History}
    (recent : ∀ a : Fin (2*D), h a.val ↔ h' a.val)
    (pending : ∀ t : Fin D, Pending h (t.val+1) D ↔ Pending h' (t.val+1) D) :
    compress h D = compress h' D := by
  apply State.ext
  · funext a
    apply propext
    exact and_congr_right fun b => recent ⟨a,b⟩
  · funext e
    apply propext
    change Pending h e D ↔ Pending h' e D
    by_cases inRange : 0 < e ∧ e ≤ D
    · obtain ⟨pos,le⟩ := inRange
      have same := pending ⟨e-1,by omega⟩
      simpa only [show e-1+1=e by omega] using same
    · exact ⟨fun hit => False.elim (inRange ⟨hit.1,pending_range hit⟩),
              fun hit => False.elim (inRange ⟨hit.1,pending_range hit⟩)⟩

/-- At every positive cutoff the last pending bit is necessary for this encoding.
The histories with ages {0,D,2D} and {0,D} have identical recent bits. Neither
blocks a shorter jump, but only the first would complete a progression at D. -/
theorem last_pending_bit_necessary (D : Nat) (positive : 0 < D) :
    ∃ h h' : History, (compress h D).recent = (compress h' D).recent ∧
      (∀ e < D, Pending h e D ↔ Pending h' e D) ∧ ¬ Legal h D D ∧ Legal h' D D := by
  let h : History := fun a => a = 0 ∨ a = D ∨ a = 2*D
  let h' : History := fun a => a = 0 ∨ a = D
  refine ⟨h, h', ?_, ?_, ?_, ?_⟩
  · funext a
    apply propext
    change (a < 2*D ∧ (a = 0 ∨ a = D ∨ a = 2*D)) ↔ (a < 2*D ∧ (a = 0 ∨ a = D))
    omega
  · intro e short
    constructor
    · rintro ⟨ep,d,i,j,k,b,hi,hj,hk,ai,aj,ak⟩
      simp only [h] at ai aj ak
      omega
    · exact pending_mono (D := D) (by intro a atAge; exact atAge.elim Or.inl (fun eq => Or.inr (Or.inl eq)))
  · intro legal
    apply legal D (by omega) (by omega)
    change (D-D = 0 ∨ D-D = D ∨ D-D = 2*D) ∧
      (2*D-D = 0 ∨ 2*D-D = D ∨ 2*D-D = 2*D) ∧
      (3*D-D = 0 ∨ 3*D-D = D ∨ 3*D-D = 2*D)
    omega
  · intro d lo hi hit
    have last := hit.2.2
    change 3*d-D = 0 ∨ 3*d-D = D at last
    omega

/-- A gap is recorded by the number of zeros preceding its one. Each legal
positive-prefix path records its exact terminal surplus. -/
def PathAt (D p q : Nat) : List Nat → History → Nat → Nat → Prop
  | [], _, score, out => score=out
  | t::ts, h, score, out => p*t < score ∧ Legal h (t+1) D ∧
      PathAt D p q ts (advanceAt D h (t+1)) (score+q-p*(t+1)) out

abbrev Path := PathAt 22 16 39

theorem identical_continuations {D p q : Nat} (gaps : List Nat) {h h' : History}
    (same : compress h D = compress h' D) (score out : Nat) :
    PathAt D p q gaps h score out ↔ PathAt D p q gaps h' score out := by
  induction gaps generalizing h h' score with
  | nil => rfl
  | cons t ts ih =>
    have leq : Legal h (t+1) D ↔ Legal h' (t+1) D := by
      rw [legal_iff (by omega),legal_iff (by omega),same]
    have seq : compress (advanceAt D h (t+1)) D = compress (advanceAt D h' (t+1)) D := by
      rw [step_compress h (by omega),step_compress h' (by omega),same]
    exact and_congr_right fun _ => and_congr leq (ih seq _)

/-- The checkpoint induction can consume blocks expressed entirely on these
compressed states. The predicate row represents labels in the external file. -/
def BlocksAt (D p q M : Nat) (row : State → Nat → Prop) : Nat → State → Nat → Prop
  | 0, s, value => value ≤ M ∧ ∃ u, row s u ∧ value ≤ u
  | n+1, s, value => value ≤ M ∧ ∀ t, p*t < value → ¬ s.blocked (t+1) →
      BlocksAt D p q M row n (step s (t+1) D) (value+q-p*(t+1))

abbrev Block := BlocksAt 22 16 39 236

theorem block_iff {D p q M : Nat} (row : State → Nat → Prop) (n : Nat) (h : History) (value : Nat) :
    Cutoff22Block.BlocksAt D (fun v => row (compress v D)) p q M n h value ↔
    BlocksAt D p q M row n (compress h D) value := by
  induction n generalizing h value with
  | zero => rfl
  | succ n ih =>
    simp only [Cutoff22Block.BlocksAt, BlocksAt, legal_iff (Nat.zero_lt_succ _),
      ih, step_compress _ (Nat.zero_lt_succ _)]

/-- Root coverage and closure under recurring blocks imply the finite upper bound
at every cutoff. The finite row checks supply the two block hypotheses. -/
theorem affine_of_blocks {D p q M : Nat} {row : State → Nat → Prop} {first stride : Nat}
    (root : BlocksAt D p q M row first (compress initial D) (q-p))
    (repeatBlock : ∀ s v, row s v → BlocksAt D p q M row (stride+1) s v)
    (word : List Bool) (ok : CutoffDensity.Admissible 4 D word) :
    q*word.count true ≤ p*word.length+M := by
  apply Cutoff22Block.all_words_of_blocks (row := fun v => row (compress v D))
      (first := first) (stride := stride) ((block_iff _ _ _ _).mpr root) _ word ok
  intro h v label
  exact (block_iff _ _ _ _).mpr (repeatBlock _ _ label)

theorem affine_of_compressed_blocks {row : State → Nat → Prop} {first stride : Nat}
    (root : Block row first (compress initial) 23)
    (repeatBlock : ∀ s v, row s v → Block row (stride+1) s v)
    (word : List Bool) (ok : CutoffDensity.Admissible 4 22 word) :
    39*word.count true ≤ 16*word.length+236 :=
  affine_of_blocks root repeatBlock word ok

#print axioms affine_of_blocks
#print axioms pending_range
#print axioms legal_iff
#print axioms step_compress
#print axioms reader_at_checkpoint
#print axioms reader_step
#print axioms last_pending_bit_necessary
#print axioms compress_eq_of_bits
#print axioms identical_continuations
#print axioms block_iff
#print axioms affine_of_compressed_blocks

end Cutoff22Compression
