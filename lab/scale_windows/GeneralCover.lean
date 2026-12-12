-- SPDX-License-Identifier: Apache-2.0 OR MIT
-- Alexander Stephen Donahue, 2026.
import Interface
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000

namespace SlotBound.Lift

private theorem reflectRow {A : List Nat} {x : Nat} {h : Int} (r : Row A 6 h x) :
    Row A 6 (7-h) x := by
  obtain ⟨a,b,e,obs⟩ := r
  refine ⟨a+7*b,-b,?_,?_⟩
  · rw [Int.mul_neg,Int.sub_mul]; omega
  intro i lo hi ne
  have u := obs (7-i) (by omega) (by omega) (by omega)
  rw [Int.sub_mul] at u
  rw [Int.mul_neg,Int.add_assoc]
  exact u

private theorem firstThree (xs : List Nat) (nd : xs.Nodup) (A : List Nat)
    (hm : 0 < A.length) (h : Int) (lo : 1 ≤ h) (hi : h ≤ 3)
    (cov : ∀ x ∈ xs, Row A 6 h x) : xs.length^4 ≤ 2^9 * A.length^7 := by
  rcases show h = 1 ∨ h = 2 ∨ h = 3 by omega with rfl|rfl|rfl
  · apply windowBound xs nd A hm .edge
    intro x hx
    obtain ⟨a,b,e,obs⟩ := cov x hx
    refine ⟨a+2*b,b,by omega,obs 2 (by decide) (by decide) (by decide),?_,?_,?_,?_⟩
    · rw [show a+2*b+1*b = a+3*b by omega]; exact obs 3 (by decide) (by decide) (by decide)
    · rw [show a+2*b+3*b = a+5*b by omega]; exact obs 5 (by decide) (by decide) (by decide)
    · rw [show a+2*b+2*b = a+4*b by omega]; exact obs 4 (by decide) (by decide) (by decide)
    · rw [show a+2*b+1*b = a+3*b by omega]; exact obs 3 (by decide) (by decide) (by decide)
  · apply windowBound xs nd A hm .near
    intro x hx
    obtain ⟨a,b,e,obs⟩ := cov x hx
    refine ⟨a+1*b,b,by omega,obs 1 (by decide) (by decide) (by decide),?_,?_,?_,?_⟩
    · rw [show a+1*b+2*b = a+3*b by omega]; exact obs 3 (by decide) (by decide) (by decide)
    · rw [show a+1*b+3*b = a+4*b by omega]; exact obs 4 (by decide) (by decide) (by decide)
    · rw [show a+1*b+4*b = a+5*b by omega]; exact obs 5 (by decide) (by decide) (by decide)
    · rw [show a+1*b+2*b = a+3*b by omega]; exact obs 3 (by decide) (by decide) (by decide)
  · apply windowBound xs nd A hm .inner
    intro x hx
    obtain ⟨a,b,e,obs⟩ := cov x hx
    refine ⟨a+1*b,b,by omega,obs 1 (by decide) (by decide) (by decide),?_,?_,?_,?_⟩
    · rw [show a+1*b+1*b = a+2*b by omega]; exact obs 2 (by decide) (by decide) (by decide)
    · rw [show a+1*b+3*b = a+4*b by omega]; exact obs 4 (by decide) (by decide) (by decide)
    · rw [show a+1*b+5*b = a+6*b by omega]; exact obs 6 (by decide) (by decide) (by decide)
    · rw [show a+1*b+4*b = a+5*b by omega]; exact obs 5 (by decide) (by decide) (by decide)

/-- The base estimate for a common missing position on six sites. -/
theorem baseSix : Bound 6 4 7 (2^9) := by
  intro xs nd A hm h lo hi cov
  by_cases b : h ≤ 3
  · exact firstThree xs nd A hm h lo b cov
  exact firstThree xs nd A hm (7-h) (by omega) (by omega)
    (fun x hx => reflectRow (cov x hx))

/-- A common missing position in long rows gives a common strip position.
    The pivot and orientation depend only on the position, not on the row. -/
theorem rowToStrip {K L : Nat} (pos : 0 < L) (long : 2*L+2 ≤ K)
    (j : Int) (jl : 1 ≤ j) (jh : j ≤ K) :
    ∃ h : Int, 1 ≤ h ∧ h ≤ L ∧ ∀ (A : List Nat) (x : Nat), Row A K j x → Strip A L h x := by
  have center : ∃ p : Int, L < p ∧ p+L ≤ K ∧ p ≠ j ∧ p-L ≤ j ∧ j ≤ p+L := by
    by_cases atMid : j = (L:Int)+1
    · exact ⟨(L:Int)+2, by omega⟩
    by_cases left : j ≤ 2*(L:Int)+1
    · exact ⟨(L:Int)+1, by omega⟩
    exact ⟨j-L, by omega⟩
  obtain ⟨p,pl,ph,ne,left,right⟩ := center
  by_cases lt : p < j
  · refine ⟨j-p, by omega, by omega, ?_⟩
    rintro A x ⟨a,b,e,entry⟩
    refine ⟨a+p*b,b,?_,entry p (by omega) (by omega) ne,?_⟩
    · rw [Int.sub_mul]; omega
    intro i lo hi
    constructor
    · have u := entry (p-i) (by omega) (by omega) (by omega)
      rw [Int.sub_mul] at u
      rwa [show a+p*b-i*b = a+(p*b-i*b) by omega]
    · intro other
      have u := entry (p+i) (by omega) (by omega) (by omega)
      rw [Int.add_mul,← Int.add_assoc] at u
      exact u
  · refine ⟨p-j, by omega, by omega, ?_⟩
    rintro A x ⟨a,b,e,entry⟩
    refine ⟨a+p*b,-b,?_,entry p (by omega) (by omega) ne,?_⟩
    · rw [Int.mul_neg,Int.sub_mul]; omega
    intro i lo hi
    rw [Int.mul_neg]
    constructor
    · have u := entry (p+i) (by omega) (by omega) (by omega)
      rw [Int.add_mul] at u
      rwa [show a+p*b - -(i*b) = a+(p*b+i*b) by omega]
    · intro other
      have u := entry (p-i) (by omega) (by omega) (by omega)
      rw [Int.sub_mul] at u
      rwa [show a+p*b + -(i*b) = a+(p*b-i*b) by omega]

theorem stripToBound {K L e f C : Nat} (pos : 0 < L) (long : 2*L+2 ≤ K)
    (u : StripBound L e f C) : Bound K e f C := by
  intro xs nd A hm j lo hi cov
  obtain ⟨h,hl,hh,lift⟩ := rowToStrip pos long j lo hi
  exact u xs nd A hm h hl hh (fun x hx => lift A x (cov x hx))

theorem majorClass (P : Int → Nat → Prop) (n : Nat) (xs : List Nat)
    (nd : xs.Nodup) (cov : ∀ x ∈ xs, ∃ h : Int, 1 ≤ h ∧ h ≤ (n:Int)+1 ∧ P h x) :
    ∃ h : Int, 1 ≤ h ∧ h ≤ (n:Int)+1 ∧ ∃ ys : List Nat, ys.Nodup ∧
      xs.length ≤ (n+1)*ys.length ∧ ∀ x ∈ ys, P h x := by
  classical
  induction n generalizing xs with
  | zero =>
    refine ⟨1, by decide, by decide, xs, nd, by simp, ?_⟩
    intro x hx
    obtain ⟨h,hlo,hhi,ok⟩ := cov x hx
    rwa [show (1:Int) = h by omega]
  | succ n ih =>
    let top := (n:Int)+2
    let F (x : Nat) := decide (P top x)
    let ys := xs.filter F
    let zs := xs.filter (fun x => !(F x))
    have eq : xs.length = ys.length + zs.length := splitCount xs F
    have rest (x : Nat) (hx : x ∈ zs) : ∃ h : Int, 1 ≤ h ∧ h ≤ (n:Int)+1 ∧ P h x := by
      obtain ⟨xin,hno⟩ := List.mem_filter.mp hx
      obtain ⟨h,lo,hi,ok⟩ := cov x xin
      have hne : h ≠ top := fun e => (show ¬ P top x by simpa [F] using hno) (e ▸ ok)
      exact ⟨h,lo,by unfold top at hne; omega,ok⟩
    obtain ⟨h,lo,hi,us,nodup,len,holds⟩ := ih zs (nd.sublist List.filter_sublist) rest
    by_cases big : us.length ≤ ys.length
    · have cmp := Nat.mul_le_mul_left (n+1) big
      refine ⟨top, by unfold top; omega, by unfold top; omega, ys,
        nd.sublist List.filter_sublist, ?_, fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2⟩
      rw [Nat.succ_mul]
      omega
    · refine ⟨h, lo, by omega, us, nodup, ?_, holds⟩
      rw [Nat.succ_mul]
      omega


/-- Every point is covered by a row. For an existing point the row may
    be constant. For any other point use a blocking progression. -/
theorem maximalRow {k N : Nat} {A : List Nat} (hk : 0 < k) (sat : Maximal k N A)
    (x : Nat) (hx : x < N) : ∃ j : Int, 1 ≤ j ∧ j ≤ k ∧ Row A k j x := by
  by_cases hit : x ∈ A
  · have mem : (x:Int) ∈ sitesOf A 1 := by simpa using inSites 1 hit
    exact ⟨1, by decide, by omega, x, 0, by simp, by simp [mem]⟩
  obtain ⟨a,d,hd,H⟩ := sat.2.2.2 x hx hit
  have ex : ∃ j, j < k ∧ a+j*d=x := by
    apply Classical.byContradiction
    intro hn
    apply sat.2.2.1 a d hd
    intro j hj
    exact (List.mem_cons.mp (H j hj)).resolve_left (fun e => hn ⟨j,hj,e⟩)
  obtain ⟨j,hj,rfl⟩ := ex
  refine ⟨(j:Int)+1,by omega,by omega,(a:Int)-d,d,?_,?_⟩
  · rw [Int.add_mul,Int.one_mul]
    omega
  intro i lo hi ne
  have he := (List.mem_cons.mp (H (i-1).toNat (by omega))).resolve_left
    (fun e => ne (by have := Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel e); omega))
  have eq : (a:Int)-d+i*d = ((a+(i-1).toNat*d : Nat) : Int) := by
    rw [Int.natCast_add,Int.natCast_mul,Int.toNat_of_nonneg (by omega),Int.sub_mul,Int.one_mul]
    omega
  rw [eq]
  simpa using inSites 1 he

/-- At most L strip classes suffice, independent of k. -/
theorem stripToMaximal {k N L e f C : Nat} {A : List Nat}
    (pos : 0 < L) (ep : 0 < e) (long : 2*L+2 ≤ k)
    (u : StripBound L e f C) (sat : Maximal k N A) :
    N^e ≤ L^e * C * A.length^f := by
  by_cases hN : N = 0
  · rw [hN,Nat.zero_pow ep]
    exact Nat.zero_le _
  have cov (x : Nat) (hx : x ∈ List.range N) :
      ∃ h : Int, 1 ≤ h ∧ h ≤ ((L-1:Nat):Int)+1 ∧ Strip A L h x := by
    obtain ⟨j,lo,hi,r⟩ := maximalRow (by omega) sat x (List.mem_range.mp hx)
    obtain ⟨h,hl,hh,lift⟩ := rowToStrip pos long j lo hi
    exact ⟨h,hl,by omega,lift A x r⟩
  have hm : 0 < A.length := by
    obtain ⟨h,_,_,a,b,_,ha,_⟩ := cov 0 (List.mem_range.mpr (by omega))
    simpa [sitesOf] using List.length_pos_of_mem ha
  obtain ⟨h,lo,hi,xs,nd,len,ok⟩ := majorClass (Strip A L) (L-1) (List.range N)
    List.nodup_range cov
  rw [List.length_range,Nat.sub_add_cancel pos] at len
  apply Nat.le_trans (Nat.pow_le_pow_left len e)
  rw [Nat.mul_pow,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (u xs nd A hm h lo (by omega) ok)

#print axioms baseSix
#print axioms stripToBound
#print axioms stripToMaximal
end SlotBound.Lift
