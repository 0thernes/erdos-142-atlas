import BlockInduction

/-! Semantics of the cutoff-22 certificate's 44 recent occupancy bits and
22 pending forbidden endpoints. Ages are measured at the most recent one.
The finite file and its binary implementation are checked separately. -/
namespace Cutoff22Compression

open Cutoff22Induction

/-- Existing occupied sites would complete a progression at distance e ahead. -/
def Pending (h : History) (e : Nat) : Prop :=
  0 < e ∧ ∃ d i j k, d ≤ 22 ∧ e+i=d ∧ e+j=2*d ∧ e+k=3*d ∧ h i ∧ h j ∧ h k

@[ext] structure State where
  recent : Nat → Prop
  blocked : Nat → Prop

def compress (h : History) : State :=
  ⟨fun a => a < 44 ∧ h a, Pending h⟩

theorem pending_range {h : History} {e : Nat} (hit : Pending h e) : e ≤ 22 := by
  obtain ⟨_,d,i,_,_,bound,hi,_⟩ := hit
  omega

theorem legal_iff {h : History} {g : Nat} (pos : 0 < g) :
    Legal h g ↔ ¬ (compress h).blocked g := by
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
def step (s : State) (g : Nat) : State :=
  ⟨fun a => a < 44 ∧ (a=0 ∨ ∃ i, s.recent i ∧ a=g+i),
   fun e => s.blocked (g+e) ∧ 0 < e ∨
     0 < e ∧ e ≤ 22 ∧ ∃ i j, g+i=e ∧ g+j=2*e ∧ s.recent i ∧ s.recent j⟩

private theorem old_site {h : History} {g a : Nat} (hit : advance h g a) (pos : 0 < a) :
    ∃ i, h i ∧ a=g+i := by
  rcases hit with h0 | ⟨_,x,hx,eq⟩
  · omega
  · exact ⟨x,hx,eq⟩

private theorem shifted_pending (h : History) {g : Nat} (pos : 0 < g) (e : Nat) :
    Pending (advance h g) e ↔ (step (compress h) g).blocked e := by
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
theorem step_compress (h : History) {g : Nat} (pos : 0 < g) :
    compress (advance h g) = step (compress h) g := by
  have recEq : (compress (advance h g)).recent = (step (compress h) g).recent := by
    funext a
    apply propext
    constructor
    · rintro ⟨b,h0 | ⟨_,i,ai,eq⟩⟩
      · exact ⟨b,Or.inl h0⟩
      · exact ⟨b,Or.inr ⟨i,⟨by omega,ai⟩,eq⟩⟩
    · rintro ⟨b,h0 | ⟨i,⟨_,ai⟩,eq⟩⟩
      · exact ⟨b,Or.inl h0⟩
      · exact ⟨b,Or.inr ⟨by omega,i,ai,eq⟩⟩
  have blockEq : (compress (advance h g)).blocked = (step (compress h) g).blocked := by
    funext e
    exact propext (shifted_pending h pos e)
  exact State.ext recEq blockEq

/-- At a block start the independent reader has only the recent occupations.
It carries the row's remaining forbidden endpoints separately. At a leaf it
unites inherited prohibitions with those reconstructed from the full view. -/
def readerState (view : History) (inherited : Nat → Prop) : State :=
  ⟨(compress view).recent, fun e => Pending view e ∨ inherited e⟩

private theorem pending_mono {small large : History} (incl : ∀ a, small a → large a)
    {e : Nat} : Pending small e → Pending large e := by
  rintro ⟨ep,d,i,j,k,b,eq1,eq2,eq3,ai,aj,ak⟩
  exact ⟨ep,d,i,j,k,b,eq1,eq2,eq3,incl _ ai,incl _ aj,incl _ ak⟩

theorem reader_at_checkpoint (h : History) :
    readerState (compress h).recent (compress h).blocked = compress h := by
  apply State.ext
  · funext a
    apply propext
    exact ⟨fun v => v.2, fun v => ⟨v.1,v⟩⟩
  · funext e
    apply propext
    exact ⟨fun v => v.elim (pending_mono (fun _ hit => hit.2)) id, Or.inr⟩

theorem reader_step (view : History) (inherited : Nat → Prop) {g : Nat} (pos : 0 < g) :
    readerState (advance view g) (fun e => 0 < e ∧ inherited (g+e)) =
      step (readerState view inherited) g := by
  apply State.ext
  · have eq := congrArg State.recent (step_compress view pos)
    exact eq
  · funext e
    apply propext
    change (Pending (advance view g) e ∨ (0 < e ∧ inherited (g+e))) ↔ _
    rw [shifted_pending view pos e]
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

/-- Corpus row keys have 44 recent occupancy entries and 22 blocked gaps.
Agreement on precisely these entries is sufficient for state equality. -/
theorem compress_eq_of_bits {h h' : History}
    (recent : ∀ a : Fin 44, h a.val ↔ h' a.val)
    (pending : ∀ t : Fin 22, Pending h (t.val+1) ↔ Pending h' (t.val+1)) :
    compress h = compress h' := by
  apply State.ext
  · funext a
    apply propext
    exact and_congr_right fun b => recent ⟨a,b⟩
  · funext e
    apply propext
    change Pending h e ↔ Pending h' e
    by_cases inRange : 0 < e ∧ e ≤ 22
    · obtain ⟨pos,le⟩ := inRange
      have same := pending ⟨e-1,by omega⟩
      simpa only [show e-1+1=e by omega] using same
    · exact ⟨fun hit => False.elim (inRange ⟨hit.1,pending_range hit⟩),
              fun hit => False.elim (inRange ⟨hit.1,pending_range hit⟩)⟩

/-- A gap is recorded by the number of zeros preceding its one. Each legal
positive-prefix path records its exact terminal surplus. -/
def Path : List Nat → History → Nat → Nat → Prop
  | [], _, score, out => score=out
  | t::ts, h, score, out => 16*t < score ∧ Legal h (t+1) ∧
      Path ts (advance h (t+1)) (score+39-16*(t+1)) out

theorem identical_continuations (gaps : List Nat) {h h' : History}
    (same : compress h = compress h') (score out : Nat) :
    Path gaps h score out ↔ Path gaps h' score out := by
  induction gaps generalizing h h' score with
  | nil => rfl
  | cons t ts ih =>
    have leq : Legal h (t+1) ↔ Legal h' (t+1) := by
      rw [legal_iff (by omega),legal_iff (by omega),same]
    have seq : compress (advance h (t+1)) = compress (advance h' (t+1)) := by
      rw [step_compress h (by omega),step_compress h' (by omega),same]
    exact and_congr_right fun _ => and_congr leq (ih seq _)

/-- The checkpoint induction can consume blocks expressed entirely on these
compressed states. The predicate row represents labels in the external file. -/
def Block (row : State → Nat → Prop) : Nat → State → Nat → Prop
  | 0, s, value => value ≤ 236 ∧ ∃ u, row s u ∧ value ≤ u
  | n+1, s, value => value ≤ 236 ∧ ∀ t, 16*t < value → ¬ s.blocked (t+1) →
      Block row n (step s (t+1)) (value+39-16*(t+1))

theorem block_iff (row : State → Nat → Prop) (n : Nat) (h : History) (value : Nat) :
    Cutoff22Block.Block (fun v => row (compress v)) 16 39 236 n h value ↔
    Block row n (compress h) value := by
  induction n generalizing h value with
  | zero => rfl
  | succ n ih =>
    simp only [Cutoff22Block.Block, Block, legal_iff (Nat.zero_lt_succ _),
      ih, step_compress _ (Nat.zero_lt_succ _)]

theorem affine_of_compressed_blocks {row : State → Nat → Prop} {first stride : Nat}
    (root : Block row first (compress initial) 23)
    (repeatBlock : ∀ s v, row s v → Block row (stride+1) s v)
    (word : List Bool) (ok : CutoffDensity.Admissible 4 22 word) :
    39*word.count true ≤ 16*word.length+236 := by
  apply Cutoff22Block.cutoff22_affine_of_blocks (row := fun v => row (compress v))
      (first := first) (stride := stride) ((block_iff _ _ _ _).mpr root) _ word ok
  intro h v label
  exact (block_iff _ _ _ _).mpr (repeatBlock _ _ label)

#print axioms pending_range
#print axioms legal_iff
#print axioms step_compress
#print axioms reader_at_checkpoint
#print axioms reader_step
#print axioms compress_eq_of_bits
#print axioms identical_continuations
#print axioms block_iff
#print axioms affine_of_compressed_blocks

end Cutoff22Compression
