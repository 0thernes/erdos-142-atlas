-- SPDX-License-Identifier: Apache-2.0 OR MIT
-- Alexander Stephen Donahue, 2026.
import Interface
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
namespace SlotBound.Lift.Fixed

/- The following are the fixed-offset variants of the strip and tensor
   proofs. These are isolated from the uniform version so that the
   five-position row at its centre is never assumed as an input. -/
def OneRow (L e f C : Nat) (h : Int) : Prop :=
  ∀ (xs : List Nat), xs.Nodup → ∀ (A : List Nat), 0 < A.length →
    (∀ x ∈ xs, Row A L h x) → xs.length^e ≤ C*A.length^f

def OneStrip (L e f C : Nat) (h : Int) : Prop :=
  ∀ (xs : List Nat), xs.Nodup → ∀ (A : List Nat), 0 < A.length →
    (∀ x ∈ xs, Strip A L h x) → xs.length^e ≤ C*A.length^f


private theorem uniqueSites (xs : List Nat) :
    ∃ ks : List Nat, ks.Nodup ∧ ks.length ≤ xs.length ∧ ∀ x ∈ xs, x ∈ ks := by
  induction xs with
  | nil => exact ⟨[], by simp⟩
  | cons x xs ih =>
    obtain ⟨ks,nd,le,cover⟩ := ih
    by_cases e : x ∈ ks
    · refine ⟨ks,nd,by simp; omega,?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl|h
      · exact e
      exact cover _ h
    · refine ⟨x :: ks, List.nodup_cons.mpr ⟨e,nd⟩,by simpa,?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl|h
      · simp
      exact List.mem_cons_of_mem _ (cover _ h)

private theorem liftArithmetic {n m v w t e f L C : Nat}
    (ef : e ≤ f) (h : n^2 ≤ 8*m*v) (s : v*t ≤ L*(m*m)*w)
    (wp : 0 < w) (wm : w ≤ m) (prev : w^e ≤ C*t^f) :
    n^(2*f) ≤ 8^f*L^f*C*m^(4*f-e) := by
  have vbound : v^f ≤ C * L^f * m^(3*f-e) := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos wp : 0 < w^e)
    calc
      v^f * w^e ≤ v^f * (C*t^f) := Nat.mul_le_mul_left _ prev
      _ = C * (v*t)^f := by rw [Nat.mul_pow]; ac_rfl
      _ ≤ C * (L*(m*m)*w)^f := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left s _)
      _ = C*L^f * (m^f*m^f) * (w^(f-e)*w^e) := by
        rw [← Nat.pow_add w, Nat.sub_add_cancel ef]
        simp only [Nat.mul_pow]
        ac_rfl
      _ ≤ C*L^f * (m^f*m^f) * (m^(f-e)*w^e) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left wm _))
      _ = C*L^f*m^(3*f-e)*w^e := by
        rw [show 3*f-e=f+f+(f-e) by omega, Nat.pow_add m (f+f), Nat.pow_add m f]
        ac_rfl
  calc
    n^(2*f) = (n^2)^f := Nat.pow_mul _ _ _
    _ ≤ (8*m*v)^f := Nat.pow_le_pow_left h _
    _ = (8*m)^f*v^f := Nat.mul_pow _ _ _
    _ ≤ (8*m)^f * (C * L^f * m^(3*f-e)) := Nat.mul_le_mul_left _ vbound
    _ = 8^f*L^f*C*m^(4*f-e) := by
      rw [Nat.mul_pow, show 4*f-e=f+(3*f-e) by omega, Nat.pow_add m f]
      ac_rfl

private def key (tok : Nat × Nat × Nat) :=
  ((tok.2.1 : Int) - tok.2.2) / tok.1

private theorem token {a b c i : Int} {A U : List Nat} {L : Nat}
    (us : ∀ x ∈ A, x ∈ U) (lo : 1 ≤ i) (hi : i ≤ (L:Int))
    (pos : a+i*b ∈ sitesOf A 1) (neg : a-i*c ∈ sitesOf A 1) :
    a+i*b ∈ sitesOf ((part (box (List.range' 1 L) (box U U)) key (b+c)).map
      (fun t => t.2.1)) 1 := by
  obtain ⟨u,hu,eu⟩ := List.mem_map.mp pos
  obtain ⟨v,hv,ev⟩ := List.mem_map.mp neg
  simp only [Int.one_mul] at eu ev
  have m : (i.toNat,u,v) ∈ part (box (List.range' 1 L) (box U U)) key (b+c) := by
    refine memPart.mpr ⟨memBox.mpr ⟨List.mem_range'_1.mpr (by omega),
      memBox.mpr ⟨us u hu, us v hv⟩⟩,?_⟩
    change ((u:Int)-v) / (i.toNat:Int) = b+c
    rw [Int.toNat_of_nonneg (by omega),
      show (u:Int)-v=i*(b+c) by rw [Int.mul_add]; omega]
    exact Int.mul_ediv_cancel_left _ (by omega)
  exact List.mem_map.mpr ⟨u,List.mem_map.mpr ⟨_,m,rfl⟩,by simpa using eu⟩

/-- Quantitative projection step with a fixed missing offset.
    The projection data retain their multiplicities in the recursive call. -/
theorem stripLift {L e f C : Nat} (lp : 2 ≤ L) (ef : e ≤ f) (fp : 0 < f) {h : Int}
    (hlo : 1 ≤ h) (hhi : h ≤ (L:Int)) (prev : OneRow L e f C h) :
    OneStrip L (2*f) (4*f-e) (8^f*L^f*C) h := by
  classical
  intro xs nd A hm cov
  by_cases hn : xs.length = 0
  · rw [hn, Nat.zero_pow (by omega : 0 < 2*f)]
    exact Nat.zero_le _
  let m := A.length
  let R := sitesOf A 1
  have len : R.length = m := by simp [R, sitesOf, m]
  have sel (x : Nat) : ∃ a b : Int, x ∈ xs →
      a + h*b = (x:Int) ∧ a ∈ R ∧
      ∀ i : Int, 1 ≤ i → i ≤ (L:Int) → a - i*b ∈ R ∧ (i ≠ h → a+i*b ∈ R) := by
    by_cases hx : x ∈ xs
    · obtain ⟨a,b,ha⟩ := cov x hx
      exact ⟨a,b,fun _ => ha⟩
    · exact ⟨0,0,fun e => False.elim (hx e)⟩
  let a x := Classical.choose (sel x)
  let b x := Classical.choose (Classical.choose_spec (sel x))
  have H (x) (hx : x ∈ xs) :
      a x + h*b x = (x:Int) ∧ a x ∈ R ∧
      ∀ i : Int, 1 ≤ i → i ≤ (L:Int) → a x - i*b x ∈ R ∧ (i ≠ h → a x+i*b x ∈ R) :=
    Classical.choose_spec (Classical.choose_spec (sel x)) hx
  obtain ⟨z,sz,lz,dz⟩ := heavy a a R R m hm len len xs
    (fun x hx => (H x hx).2.1) (fun x hx => (H x hx).2.1)
  let v := glue z z a a
  have nv : v.Nodup := ndGlue (nd.sublist sz) (nd.sublist sz) _ _
  have l : xs.length^2 ≤ 8 * m * v.length := by
    have h₀ : xs.length * z.length ≤ 4*m * v.length :=
      grow z z a a _ _ (fun x hx => (dz x hx).1)
    rw [Nat.pow_two]
    apply Nat.le_trans (Nat.mul_le_mul_left _ lz)
    rw [Nat.mul_left_comm xs.length 2]
    exact Nat.le_trans (Nat.mul_le_mul_left 2 h₀) (by
      rw [← Nat.mul_assoc, ← Nat.mul_assoc]; exact Nat.le_refl _)
  have vp : 0 < v.length := by
    apply Classical.byContradiction
    intro bad
    rw [show v.length=0 by omega, Nat.mul_zero] at l
    have := Nat.pow_pos (by omega : 0 < xs.length) (n := 2)
    omega
  obtain ⟨U,nu,lu,us⟩ := uniqueSites A
  let T := box (List.range' 1 L) (box U U)
  have nt : T.Nodup := ndBox (List.nodup_range' 1) (ndBox nu nu)
  have lt : T.length ≤ L*(m*m) := by
    unfold T
    rw [lenBox, lenBox, List.length_range']
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul lu lu)
  let F (j : Nat × Nat) := b j.1 + b j.2
  obtain ⟨d,wp,cost⟩ := goodSlice nv nt F key vp
  let w := part v F d
  let B := (part T key d).map (fun t => t.2.1)
  have nw : w.Nodup := nv.sublist List.filter_sublist
  have data (j) (hj : j ∈ w) :
      j.1 ∈ xs ∧ j.2 ∈ xs ∧ a j.1 = a j.2 ∧ b j.1 + b j.2 = d := by
    obtain ⟨hv,eq⟩ := memPart.mp hj
    obtain ⟨⟨i,k⟩,same⟩ := memGlue.mp hv
    exact ⟨sz.subset i,sz.subset k,same,eq⟩
  have one (j) (hj : j ∈ w) (k) (hk : k ∈ w) (eq : j.1 = k.1) : j = k := by
    obtain ⟨_,jy,aj,bj⟩ := data j hj
    obtain ⟨_,ky,ak,bk⟩ := data k hk
    rw [eq] at bj aj
    have t := (H _ jy).1
    rw [← aj, ak, show b j.2 = b k.2 by omega] at t
    have s := (H _ ky).1
    exact Prod.ext eq (by omega)
  have wm : w.length ≤ m := by
    rw [← len]
    apply coding nw _ (fun j => (j.1:Int)-h*d)
    · intro j hj
      obtain ⟨jx,jy,aj,bj⟩ := data j hj
      rw [← (H _ jx).1, ← bj, Int.mul_add, aj,
        show a j.2 + h*b j.1 - (h*b j.1+h*b j.2) = a j.2 - h*b j.2 by omega]
      exact ((H _ jy).2.2 h hlo hhi).1
    · intro j hj k hk eq
      apply one _ hj _ hk
      change (j.1:Int)-h*d=(k.1:Int)-h*d at eq
      omega
  have bp : 0 < B.length := by
    obtain ⟨j,hj⟩ := List.exists_mem_of_length_pos wp
    obtain ⟨jx,jy,aj,bj⟩ := data j hj
    have other : ∃ i : Int, 1 ≤ i ∧ i ≤ (L:Int) ∧ i ≠ h := by
      by_cases e : h = 1
      · exact ⟨2, by omega⟩
      exact ⟨1, by omega⟩
    obtain ⟨i,lo,hi,ne⟩ := other
    have neg := ((H _ jy).2.2 i lo hi).1
    rw [← aj] at neg
    have mem := token us lo hi (((H _ jx).2.2 i lo hi).2 ne) neg
    rw [bj] at mem
    have pos := List.length_pos_of_mem mem
    rw [sitesOf, List.length_map] at pos
    unfold B
    exact pos
  have lower : w.length^e ≤ C*B.length^f := by
    have g := prev (w.map Prod.fst) (nodupImage nw _ one) B bp
    rw [List.length_map] at g
    apply g
    intro x hx
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
    obtain ⟨jx,jy,aj,bj⟩ := data j hj
    refine ⟨a j.1,b j.1,(H _ jx).1,?_⟩
    intro i lo hi ne
    have neg := ((H _ jy).2.2 i lo hi).1
    rw [← aj] at neg
    unfold B
    rw [← bj]
    exact token us lo hi (((H _ jx).2.2 i lo hi).2 ne) neg
  apply liftArithmetic ef l _ wp wm lower
  unfold B
  rw [List.length_map]
  exact Nat.le_trans cost (Nat.mul_le_mul_right _ lt)



private theorem firstTerms (v n : Nat) :
    v^(n+1) + (n+1)*v^n ≤ (v+1)^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ = (v^(n+1) + (n+1)*v^n)*v + v^(n+1) := by
        rw [Nat.pow_succ v (n+1), Nat.succ_mul (n+1), Nat.add_mul (v^(n+1)),
          Nat.mul_assoc (n+1), ← Nat.pow_succ v n, Nat.add_assoc]
      _ ≤ (v+1)^(n+1)*v + (v+1)^(n+1) :=
        Nat.add_le_add (Nat.mul_le_mul_right v ih) (Nat.pow_le_pow_left (by omega) _)
      _ = _ := by rw [Nat.pow_succ (v+1) (n+1),Nat.mul_succ]

private theorem rootBound {u v C : Nat} (vp : 0 < v)
    (all : ∀ d : Nat, u^(d+1) ≤ C*v^(d+1)) : u ≤ v := by
  apply Classical.byContradiction
  intro bad
  let d := C*v
  have h := Nat.le_trans (firstTerms v d)
    (Nat.le_trans (Nat.pow_le_pow_left (show v+1 ≤ u by omega) _) (all d))
  have m : (d+1)*v^d ≤ C*v^(d+1) := by omega
  rw [Nat.pow_succ, Nat.mul_comm (v^d), ← Nat.mul_assoc] at m
  have := Nat.le_of_mul_le_mul_right m (Nat.pow_pos vp)
  change d+1 ≤ d at this
  omega

private def pack (M : Nat) (A B : List Nat) :=
  (box A B).map (fun p => p.1 + M*p.2)

private theorem lenPack (M : Nat) (A B : List Nat) :
    (pack M A B).length = A.length * B.length := by simp [pack]

private theorem ndPack {M : Nat} {xs ys : List Nat} (nx : xs.Nodup)
    (ny : ys.Nodup) (small : ∀ x ∈ xs, x < M) : (pack M xs ys).Nodup := by
  apply nodupImage (ndBox nx ny)
  rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd he
  have al : a < M := small a (memBox.mp hab).1
  have cl : c < M := small c (memBox.mp hcd).1
  change a+M*b=c+M*d at he
  have same : b=d := by
    by_cases h : b < d
    · have cmp := Nat.mul_le_mul_left M h
      rw [Nat.mul_succ] at cmp
      omega
    by_cases g : d < b
    · have cmp := Nat.mul_le_mul_left M g
      rw [Nat.mul_succ] at cmp
      omega
    omega
  subst d
  exact Prod.ext (by simp; omega) rfl

private theorem sitePack {A B : List Nat} {a c : Int} (M : Nat)
    (ha : a ∈ sitesOf A 1) (hc : c ∈ sitesOf B 1) :
    a+(M:Int)*c ∈ sitesOf (pack M A B) 1 := by
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hc
  have mem : x+M*y ∈ pack M A B := List.mem_map.mpr ⟨(x,y),memBox.mpr ⟨hx,hy⟩,rfl⟩
  simpa using inSites 1 mem

private theorem stripPack {L x y : Nat} {h : Int} {A B : List Nat} (M : Nat)
    (cx : Strip A L h x) (cy : Strip B L h y) :
    Strip (pack M A B) L h (x+M*y) := by
  obtain ⟨a,b,ex,pa,rest⟩ := cx
  obtain ⟨c,d,ey,pc,other⟩ := cy
  have aff (i : Int) : a+M*c+i*(b+M*d) = a+i*b+M*(c+i*d) := by
    rw [Int.mul_add, Int.mul_add, Int.mul_left_comm i (M:Int)]
    omega
  refine ⟨a+M*c,b+M*d,?_,sitePack M pa pc,?_⟩
  · rw [aff,ex,ey,Int.natCast_add,Int.natCast_mul]
  intro i lo hi
  obtain ⟨o,p⟩ := rest i lo hi
  obtain ⟨r,s⟩ := other i lo hi
  constructor
  · have eq := aff (-i)
    simp only [Int.neg_mul] at eq
    rw [Int.sub_eq_add_neg,eq]
    exact sitePack M o r
  · intro ne
    rw [aff]
    exact sitePack M (p ne) (s ne)

private theorem radix (xs : List Nat) : ∃ M : Nat, ∀ x ∈ xs, x < M := by
  induction xs with
  | nil => exact ⟨1, by simp⟩
  | cons a xs ih =>
    obtain ⟨m,lo⟩ := ih
    refine ⟨a+m+1,?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl|h
    · omega
    · have := lo x h
      omega

/-- Tensor powers of fixed-slot strips remove every uniform multiplicative
    constant. The support lists may contain repetitions, whereas target
    lists are encoded injectively using a radix larger than every digit. -/
theorem tensor {L e f C : Nat} {h : Int} (u : OneStrip L e f C h) :
    OneStrip L e f 1 h := by
  intro xs nd A hm cov
  obtain ⟨M,small⟩ := radix xs
  have powers (d : Nat) : ∃ ys B : List Nat, ys.Nodup ∧
      ys.length = xs.length^(d+1) ∧ B.length = A.length^(d+1) ∧
      ∀ y ∈ ys, Strip B L h y := by
    induction d with
    | zero => exact ⟨xs,A,nd,by simp,by simp,cov⟩
    | succ d ih =>
      obtain ⟨ys,B,ny,ly,lb,rows⟩ := ih
      refine ⟨pack M xs ys, pack M A B, ndPack nd ny small, ?_, ?_, ?_⟩
      · rw [lenPack,ly,Nat.pow_succ xs.length (d+1), Nat.mul_comm]
      · rw [lenPack,lb,Nat.pow_succ A.length (d+1), Nat.mul_comm]
      intro z hz
      obtain ⟨⟨x,y⟩,hxy,rfl⟩ := List.mem_map.mp hz
      exact stripPack M (cov x (memBox.mp hxy).1) (rows y (memBox.mp hxy).2)
  rw [Nat.one_mul]
  apply rootBound (C := C) (Nat.pow_pos hm)
  intro d
  obtain ⟨ys,B,ny,ly,lb,rows⟩ := powers d
  have bound := u ys ny B (by rw [lb]; exact Nat.pow_pos hm) rows
  rw [ly,lb,← Nat.pow_mul,← Nat.pow_mul, Nat.mul_comm (d+1) e, Nat.mul_comm (d+1) f,
    Nat.pow_mul, Nat.pow_mul] at bound
  exact bound


end SlotBound.Lift.Fixed

#print axioms SlotBound.Lift.Fixed.stripLift
#print axioms SlotBound.Lift.Fixed.tensor
