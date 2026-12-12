-- SPDX-License-Identifier: Apache-2.0 OR MIT
-- Alexander Stephen Donahue, 2026. Lean 4.35.0, Std only.
import Std
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000

namespace SlotBound
variable {α β γ : Type}

def box (xs : List α) (ys : List β) := xs.flatMap fun x => ys.map (fun y => (x,y))

@[simp] theorem memBox {xs : List α} {ys : List β} {x : α} {y : β} :
    (x,y) ∈ box xs ys ↔ x ∈ xs ∧ y ∈ ys := by
  simp [box]

@[simp] theorem lenBox (xs : List α) (ys : List β) :
    (box xs ys).length = xs.length * ys.length := by
  induction xs with
  | nil => simp [box]
  | cons x l ih =>
    change ((ys.map (fun y => (x,y))) ++ box l ys).length = _
    rw [List.length_append, List.length_map, ih, List.length_cons, Nat.succ_mul, Nat.add_comm]

theorem coding {xs : List α} (nd : xs.Nodup) (ys : List β) (f : α → β)
    (mem : ∀ x ∈ xs, f x ∈ ys)
    (one : ∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y) : xs.length ≤ ys.length := by
  have h : (xs.map f).Nodup := by
    clear mem
    induction xs with
    | nil => simp
    | cons x l ih =>
      rw [List.nodup_cons] at nd
      rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih nd.2 (fun u hu v hv => one u (by simp [hu]) v (by simp [hv]))⟩
      intro e
      obtain ⟨y,hy,he⟩ := List.mem_map.mp e
      have eq := one y (by simp [hy]) x (by simp) he
      exact nd.1 (eq ▸ hy)
  rw [← List.length_map (f := f)]
  apply h.length_le_of_subset
  intro y hy
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
  exact mem x hx

theorem ndBox {xs : List α} {ys : List β} (hx : xs.Nodup) (hy : ys.Nodup) :
    (box xs ys).Nodup := by
  induction xs with
  | nil => simp [box]
  | cons x l ih =>
    rw [List.nodup_cons] at hx
    change ((ys.map (fun y => (x,y))) ++ box l ys).Pairwise (· ≠ ·)
    rw [List.pairwise_append]
    refine ⟨?_, ih hx.2, ?_⟩
    · rw [List.pairwise_map]
      exact hy.imp (by intro a b h e; exact h (congrArg Prod.snd e))
    · intro u hu v hv e
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp hu
      subst v
      exact hx.1 (memBox.mp hv).1

def part [DecidableEq β] (xs : List α) (f : α → β) (b : β) :=
  xs.filter (fun x => decide (f x = b))

@[simp] theorem memPart [DecidableEq β] {xs : List α} {f : α → β} {b : β} {x : α} :
    x ∈ part xs f b ↔ x ∈ xs ∧ f x = b := by simp [part]

def glue [DecidableEq γ] (xs : List α) (ys : List β) (f : α → γ) (g : β → γ) :=
  (box xs ys).filter (fun p => decide (f p.1 = g p.2))

@[simp] theorem memGlue [DecidableEq γ] {xs : List α} {ys : List β}
    {f : α → γ} {g : β → γ} {x : α} {y : β} :
    (x,y) ∈ glue xs ys f g ↔ (x ∈ xs ∧ y ∈ ys) ∧ f x = g y := by simp [glue]

theorem ndGlue [DecidableEq γ] {xs : List α} {ys : List β} (hx : xs.Nodup)
    (hy : ys.Nodup) (f : α → γ) (g : β → γ) : (glue xs ys f g).Nodup :=
  (ndBox hx hy).sublist (List.filter_sublist)

theorem grow [DecidableEq γ] (xs : List α) (ys : List β) (f : α → γ) (g : β → γ)
    (p d : Nat) (h : ∀ x ∈ xs, p ≤ d * (part ys g (f x)).length) :
    p * xs.length ≤ d * (glue xs ys f g).length := by
  induction xs with
  | nil => simp
  | cons x l ih =>
    have eq : glue (x::l) ys f g =
        ((part ys g (f x)).map fun y => (x,y)) ++ glue l ys f g := by
      simp [glue, box, part, List.filter_map, Function.comp_def, eq_comm]
    rw [eq, List.length_append, List.length_map, Nat.mul_add, List.length_cons, Nat.mul_succ, Nat.add_comm (p * l.length)]
    exact Nat.add_le_add (h x (by simp)) (ih (fun z hz => h z (by simp [hz])))

theorem splitCount (xs : List α) (p : α → Bool) :
    xs.length = (xs.filter p).length + (xs.filter (fun x => !(p x))).length := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    cases h : p a <;> simp [h] <;> omega

/-- Delete light vertices from a bipartite graph. Each label is charged at most once. -/
theorem core [DecidableEq β] (f g : α → β) (p d : Nat)
    (u : List β) (v : List β) (xs : List α)
    (hu : ∀ x ∈ xs, f x ∈ u) (hv : ∀ x ∈ xs, g x ∈ v) :
    ∃ w : List α, w.Sublist xs ∧
     d * xs.length ≤ d * w.length + (u.length + v.length) * p ∧
     ∀ x ∈ w, p ≤ d * (part w f (f x)).length ∧ p ≤ d * (part w g (g x)).length := by
  classical
  by_cases h : ∃ x ∈ xs, d * (part xs f (f x)).length < p
  · obtain ⟨x,hx,hl⟩ := h
    let ys := xs.filter fun y => !(decide (f y = f x))
    have sy : ys.Sublist xs := List.filter_sublist
    have hy (y) (h : y ∈ ys) : y ∈ xs ∧ f y ≠ f x := by simpa [ys] using h
    have len : (u.erase (f x)).length + 1 = u.length := by
      have := List.length_erase_of_mem (hu x hx)
      have := List.length_pos_of_mem (hu x hx)
      omega
    obtain ⟨w,sw,bw,hw⟩ := core f g p d (u.erase (f x)) v ys
      (fun y h => List.mem_erase_of_ne (hy y h).2 |>.mpr (hu y (hy y h).1))
      (fun y h => hv y (hy y h).1)
    refine ⟨w,sw.trans sy,?_,hw⟩
    have count : xs.length = (part xs f (f x)).length + ys.length :=
      splitCount xs (fun y => decide (f y = f x))
    rw [count, Nat.mul_add, ← len, Nat.add_right_comm, Nat.succ_mul]
    omega
  by_cases j : ∃ x ∈ xs, d * (part xs g (g x)).length < p
  · obtain ⟨x,hx,hl⟩ := j
    let ys := xs.filter fun y => !(decide (g y = g x))
    have sy : ys.Sublist xs := List.filter_sublist
    have hy (y) (h : y ∈ ys) : y ∈ xs ∧ g y ≠ g x := by simpa [ys] using h
    have len : (v.erase (g x)).length + 1 = v.length := by
      have := List.length_erase_of_mem (hv x hx)
      have := List.length_pos_of_mem (hv x hx)
      omega
    obtain ⟨w,sw,bw,hw⟩ := core f g p d u (v.erase (g x)) ys
      (fun y h => hu y (hy y h).1)
      (fun y h => List.mem_erase_of_ne (hy y h).2 |>.mpr (hv y (hy y h).1))
    refine ⟨w,sw.trans sy,?_,hw⟩
    have count : xs.length = (part xs g (g x)).length + ys.length :=
      splitCount xs (fun y => decide (g y = g x))
    rw [count, Nat.mul_add, ← len, ← Nat.add_assoc u.length, Nat.succ_mul]
    omega
  exact ⟨xs, List.Sublist.refl _, by omega, fun x hx =>
    ⟨Nat.le_of_not_lt (fun l => h ⟨x,hx,l⟩), Nat.le_of_not_lt (fun l => j ⟨x,hx,l⟩)⟩⟩
termination_by u.length + v.length
decreasing_by all_goals omega

theorem heavy [DecidableEq β] (f g : α → β) (u v : List β) (m : Nat)
    (hm : 0 < m) (lu : u.length = m) (lv : v.length = m) (xs : List α)
    (hu : ∀ x ∈ xs, f x ∈ u) (hv : ∀ x ∈ xs, g x ∈ v) :
    ∃ w : List α, w.Sublist xs ∧ xs.length ≤ 2 * w.length ∧
      ∀ x ∈ w, xs.length ≤ (4*m) * (part w f (f x)).length ∧
        xs.length ≤ (4*m) * (part w g (g x)).length := by
  obtain ⟨w,hw,h,b⟩ := core f g xs.length (4*m) u v xs hu hv
  rw [lu,lv,Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc] at h
  refine ⟨w,hw,Nat.le_of_mul_le_mul_left (c:=m) ?_ hm,b⟩
  rw [Nat.mul_left_comm m 2]
  omega

/-- A family of paths with a partial code. The code fixes one scalar
    of the current key. Knowing the key as well recovers the whole path. -/
structure Trail (w : List α) (key : α → β) (val : α → Int) (p d m i : Nat) where
  X : Type
  Y : Type
  paths : List X
  labels : List Y
  last : X → α
  code : X → Y
  distinct : paths.Nodup
  lower : w.length * p^i ≤ d^i * paths.length
  size : labels.length = m^i * (m*m)
  inside : ∀ x ∈ paths, last x ∈ w
  words : ∀ x ∈ paths, code x ∈ labels
  fixed : ∀ x ∈ paths, ∀ y ∈ paths, code x = code y → val (last x) = val (last y)
  recover : ∀ x ∈ paths, ∀ y ∈ paths, code x = code y → key (last x) = key (last y) → x = y

variable {w : List α} {p d m i : Nat} {key : α → β} {val : α → Int}

def Trail.step [DecidableEq β] (q : Trail w key val p d m i)
    (nd : w.Nodup) (deg : ∀ z ∈ w, p ≤ d * (part w key (key z)).length)
    (copy : ∀ z ∈ w, ∀ t ∈ w, key z = key t → val z = val t)
    (obs : α → Int) (lab : List Int) (len : lab.length = m) (mem : ∀ z ∈ w, obs z ∈ lab)
    (key' : α → β) (val' : α → Int)
    (update : ∀ z ∈ w, ∀ t ∈ w, val z = val t → obs z = obs t → val' z = val' t)
    (back : ∀ z ∈ w, ∀ t ∈ w, key' z = key' t → obs z = obs t → z = t) :
    Trail w key' val' p d m (i+1) where
  X := q.X × α
  Y := q.Y × Int
  paths := glue q.paths w (fun x => key (q.last x)) key
  labels := box q.labels lab
  last := Prod.snd
  code z := (q.code z.1, obs z.2)
  distinct := ndGlue q.distinct nd _ _
  lower := by
    have h := grow q.paths w (fun x => key (q.last x)) key p d
      (fun x hx => deg _ (q.inside x hx))
    rw [Nat.pow_succ, Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_assoc (d^i)]
    apply Nat.le_trans (Nat.mul_le_mul_right p q.lower)
    rw [Nat.mul_assoc, Nat.mul_comm q.paths.length]
    exact Nat.mul_le_mul_left _ h
  size := by
    rw [lenBox, q.size, len, Nat.pow_succ]
    ac_rfl
  inside := fun _ h => (memGlue.mp h).1.2
  words := by
    rintro ⟨x,z⟩ h
    obtain ⟨⟨hx,hz⟩,_⟩ := memGlue.mp h
    exact memBox.mpr ⟨q.words x hx,mem z hz⟩
  fixed := by
    rintro ⟨x,z⟩ h ⟨y,t⟩ k e
    obtain ⟨⟨hx,hz⟩,ex⟩ := memGlue.mp h
    obtain ⟨⟨hy,ht⟩,ey⟩ := memGlue.mp k
    obtain ⟨c,o⟩ := Prod.mk.inj e
    exact update z hz t ht ((copy _ (q.inside x hx) z hz ex).symm.trans
      ((q.fixed x hx y hy c).trans (copy _ (q.inside y hy) t ht ey))) o
  recover := by
    rintro ⟨x,z⟩ h ⟨y,t⟩ k e eq
    obtain ⟨⟨hx,hz⟩,ex⟩ := memGlue.mp h
    obtain ⟨⟨hy,ht⟩,ey⟩ := memGlue.mp k
    obtain ⟨c,o⟩ := Prod.mk.inj e
    have ez := back z hz t ht eq o
    subst t
    exact Prod.ext (q.recover x hx y hy c (ex.trans ey.symm)) rfl

theorem Trail.finish (q : Trail w key val p d m i)
    (h : ∀ z ∈ w, ∀ t ∈ w, val z = val t → key z = key t) :
    w.length * p^i ≤ d^i * (m^i * (m*m)) := by
  rw [← q.size]
  apply Nat.le_trans q.lower
  apply Nat.mul_le_mul_left
  exact coding q.distinct q.labels q.code q.words fun x hx y hy e =>
    q.recover x hx y hy e (h _ (q.inside x hx) _ (q.inside y hy) (q.fixed x hx y hy e))

/-- A three-projection estimate with fourth projection 3a-b injective. -/
theorem projection (xs : List α) (nd : xs.Nodup) (a b : α → Int)
    (A B C : List Int) (ha : A.length = m) (hb : B.length = m) (hc : C.length = m)
    (hm : 0 < m) (ma : ∀ x ∈ xs, a x ∈ A) (mb : ∀ x ∈ xs, b x ∈ B)
    (mc : ∀ x ∈ xs, a x + b x ∈ C)
    (inj : ∀ x ∈ xs, ∀ y ∈ xs, 3*a x - b x = 3*a y - b y → x=y) :
    xs.length^14 ≤ 8^7 * 2 * 4^6 * m^27 := by
  obtain ⟨u,su,lu,du⟩ := heavy a a A A m hm ha ha xs ma ma
  let v := glue u u a a
  have nv : v.Nodup := ndGlue (nd.sublist su) (nd.sublist su) _ _
  have l : xs.length^2 ≤ 8 * m * v.length := by
    have h : xs.length * u.length ≤ 4*m * v.length :=
      grow u u a a _ _ (fun x hx => (du x hx).1)
    rw [Nat.pow_two]
    apply Nat.le_trans (Nat.mul_le_mul_left _ lu)
    rw [Nat.mul_left_comm xs.length 2]
    exact Nat.le_trans (Nat.mul_le_mul_left 2 h) (by
      rw [← Nat.mul_assoc, ← Nat.mul_assoc]; exact Nat.le_refl _)
  let c (x : α) := a x + b x
  let S (z : α × α) := (c z.1, c z.2)
  let T (z : α × α) := (b z.1, c z.2)
  have sites (z : α × α) (h : z ∈ v) : z.1 ∈ xs ∧ z.2 ∈ xs ∧ a z.1 = a z.2 :=
    ⟨su.subset (memGlue.mp h).1.1, su.subset (memGlue.mp h).1.2, (memGlue.mp h).2⟩
  obtain ⟨w,sw,lw,dw⟩ := heavy S T (box C C) (box B C) (m*m) (Nat.mul_pos hm hm)
    (by rw [lenBox,hc]) (by rw [lenBox,hb,hc]) v
    (fun z h => memBox.mpr ⟨mc _ (sites z h).1, mc _ (sites z h).2.1⟩)
    (fun z h => memBox.mpr ⟨mb _ (sites z h).1, mc _ (sites z h).2.1⟩)
  have nw := nv.sublist sw
  have good (z) (h : z ∈ w) := sites z (sw.subset h)
  have same (z) (hz : z ∈ w) (t) (ht : t ∈ w)
      (e : a z.1 = a t.1) (f : b z.1 = b t.1) (g : b z.2 = b t.2) : z=t := by
    obtain ⟨z1,z2,za⟩ := good z hz
    obtain ⟨t1,t2,ta⟩ := good t ht
    exact Prod.ext (inj _ z1 _ t1 (by omega)) (inj _ z2 _ t2 (by omega))
  let F (j : Int) (z : α × α) := j * c z.2 - c z.1
  let G (j : Int) (z : α × α) := j * c z.2 - b z.1
  let d := 4*(m*m)
  let q : Trail w S (F 1) v.length d m 0 := {
    X := α × α
    Y := Int × Int
    paths := w
    labels := box B B
    last := id
    code := fun z => (b z.1,b z.2)
    distinct := nw
    lower := by simp
    size := by simp [hb]
    inside := fun _ h => h
    words := fun z h => memBox.mpr ⟨mb _ (good z h).1, mb _ (good z h).2.1⟩
    fixed := by
      intro z hz t ht e
      have ez := (good z hz).2.2
      have et := (good t ht).2.2
      obtain ⟨h1,h2⟩ := Prod.mk.inj e
      simp only [id, F, c, Int.one_mul]
      omega
    recover := by
      intro z hz t ht e h
      obtain ⟨h1,h2⟩ := Prod.mk.inj e
      obtain ⟨h3,_⟩ := Prod.mk.inj h
      simp only [id,c] at h3
      exact same z hz t ht (by omega) h1 h2 }
  let left {r : Nat} (j : Int) (Q : Trail w S (F j) v.length d m r) :
      Trail w T (G j) v.length d m (r+1) :=
    Q.step nw (fun z hz => (dw z hz).1)
      (by intro z _ t _ e; exact congrArg (fun p : Int × Int => j*p.2-p.1) e)
      (fun z => a z.1) A ha (fun z h => ma _ (good z h).1) T (G j)
      (by intro z _ t _ h e; unfold F at h; unfold G; simp only [c] at h ⊢; omega)
      (by
        intro z hz t ht h e
        have ez := (good z hz).2.2
        have et := (good t ht).2.2
        obtain ⟨e1,e2⟩ := Prod.mk.inj h
        simp only [c] at e2
        exact same z hz t ht e e1 (by omega))
  let right {r : Nat} (j : Int) (Q : Trail w T (G j) v.length d m r) :
      Trail w S (F (j+1)) v.length d m (r+1) :=
    Q.step nw (fun z hz => (dw z hz).2)
      (by intro z _ t _ e; exact congrArg (fun p : Int × Int => j*p.2-p.1) e)
      (fun z => b z.2) B hb (fun z h => mb _ (good z h).2.1) S (F (j+1))
      (by
        intro z hz t ht h e
        have ez := (good z hz).2.2
        have et := (good t ht).2.2
        simp only [F,G,Int.add_mul,Int.one_mul,c] at h ⊢
        omega)
      (by
        intro z hz t ht h e
        have ez := (good z hz).2.2
        have et := (good t ht).2.2
        obtain ⟨e1,e2⟩ := Prod.mk.inj h
        simp only [c] at e1 e2
        exact same z hz t ht (by omega) (by omega) e)
  let q5 := left 3 (right 2 (left 2 (right 1 (left 1 q))))
  let q6 := q5.step nw (fun z hz => (dw z hz).2)
    (by intro z _ t _ e; exact congrArg (fun p : Int × Int => 3*p.2-p.1) e)
    (fun z => b z.2) B hb (fun z h => mb _ (good z h).2.1)
    (fun z => (3*a z.1-b z.1,(0:Int))) (fun z => 3*a z.1-b z.1)
    (by
      intro z hz t ht h e
      have ez := (good z hz).2.2
      have et := (good t ht).2.2
      simp only [G,c] at h
      omega)
    (by
      intro z hz t ht h e
      have he := inj _ (good z hz).1 _ (good t ht).1 (Prod.mk.inj h).1
      exact same z hz t ht (congrArg a he) (congrArg b he) e)
  have count : w.length * v.length^6 ≤ (4*(m*m))^6 * (m^6*(m*m)) :=
    q6.finish (fun _ _ _ _ e => Prod.ext e rfl)
  have l7 : v.length^7 ≤ 2 * ((4*(m*m))^6 * (m^6*(m*m))) := by
    rw [Nat.pow_succ, Nat.mul_comm]
    apply Nat.le_trans (Nat.mul_le_mul_right _ lw)
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left 2 count
  calc
    xs.length^14 = (xs.length^2)^7 := Nat.pow_mul _ 2 7
    _ ≤ (8*m*v.length)^7 := Nat.pow_le_pow_left l _
    _ = (8*m)^7 * v.length^7 := Nat.mul_pow _ _ _
    _ ≤ (8*m)^7 * (2 * ((4*(m*m))^6 * (m^6*(m*m)))) := Nat.mul_le_mul_left _ l7
    _ = 8^7 * 2 * 4^6 * m^27 := by
      simp only [Nat.mul_pow]
      grind

/-- Progression-freeness in a zero-based interval with positive step. -/
def Free (k : Nat) (A : List Nat) : Prop :=
  ∀ a d : Nat, 0 < d → (∀ i : Nat, i < k → a + i*d ∈ A) → False

def Maximal (k N : Nat) (A : List Nat) : Prop :=
  A.Nodup ∧ (∀ x ∈ A, x < N) ∧ Free k A ∧
    ∀ x < N, x ∉ A → ∃ a d : Nat, 0 < d ∧ ∀ i : Nat, i < k → a + i*d ∈ x :: A

def Hit (X Y Z : List Int) (r : Int) (x : Nat) : Prop :=
  ∃ a b : Int, a ∈ X ∧ b ∈ Y ∧ a+b ∈ Z ∧ 3*a-b = r*(x:Int)

def sitesOf (A : List Nat) (r : Int) := A.map fun (y : Nat) => r * (y:Int)

theorem inSites {A : List Nat} {y : Nat} (r : Int) (h : y ∈ A) :
    r*(y:Int) ∈ sitesOf A r := List.mem_map.mpr ⟨y,h,rfl⟩

def EndSlot (A : List Nat) := Hit (sitesOf A 1) (sitesOf A 1) (sitesOf A 2) 2
def MidSlot (A : List Nat) := Hit (sitesOf A 1) (sitesOf A (-3)) (sitesOf A (-2)) 6

theorem endpoint {A : List Nat} {x y z t : Nat} (hy : y ∈ A) (hz : z ∈ A) (ht : t ∈ A)
    (e : x+z=y+y) (f : y+t=z+z) : EndSlot A x := by
  refine ⟨_,_,inSites 1 hy,inSites 1 ht,?_,by omega⟩
  have eq : 1*(y:Int) + 1*(t:Int) = 2*(z:Int) := by omega
  rw [eq]
  exact inSites 2 hz

theorem interior {A : List Nat} {x y z t : Nat} (hy : y ∈ A) (hz : z ∈ A) (ht : t ∈ A)
    (e : y+z=x+x) (f : x+t=z+z) : MidSlot A x := by
  refine ⟨_,_,inSites 1 hy,inSites (-3) hz,?_,by omega⟩
  have eq : 1*(y:Int) + (-3)*(z:Int) = (-2)*(t:Int) := by omega
  rw [eq]
  exact inSites (-2) ht

theorem covering {k N : Nat} {A : List Nat} (hk : 4 ≤ k) (sat : Maximal k N A)
    (x : Nat) (hx : x < N) : EndSlot A x ∨ MidSlot A x := by
  classical
  by_cases mem : x ∈ A
  · exact Or.inl (endpoint mem mem mem rfl rfl)
  obtain ⟨a,d,hd,h⟩ := sat.2.2.2 x hx mem
  have ex : ∃ j, j < k ∧ a+j*d=x := by
    apply Classical.byContradiction
    intro hn
    apply sat.2.2.1 a d hd
    intro j hj
    exact (List.mem_cons.mp (h j hj)).resolve_left (fun e => hn ⟨j,hj,e⟩)
  obtain ⟨j,hj,rfl⟩ := ex
  have other (i : Nat) (hi : i < k) (ne : i ≠ j) : a+i*d ∈ A := by
    apply (List.mem_cons.mp (h i hi)).resolve_left
    intro e
    exact ne (Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel e))
  have casesJ : j=0 ∨ j=1 ∨ j=2 ∨ ∃ i, j=i+3 := by
    by_cases hh : 3 ≤ j
    · exact Or.inr (Or.inr (Or.inr ⟨j-3,by omega⟩))
    omega
  rcases casesJ with rfl|rfl|rfl|⟨i,rfl⟩
  · exact Or.inl (endpoint (other 1 (by omega) (by decide)) (other 2 (by omega) (by decide))
      (other 3 (by omega) (by decide)) (by omega) (by omega))
  · exact Or.inr (interior (other 0 (by omega) (by decide)) (other 2 (by omega) (by decide))
      (other 3 (by omega) (by decide)) (by omega) (by omega))
  · exact Or.inr (interior (other 3 (by omega) (by decide)) (other 1 (by omega) (by decide))
      (other 0 (by omega) (by decide)) (by omega) (by omega))
  · exact Or.inl (endpoint (other (i+2) (by omega) (by omega)) (other (i+1) (by omega) (by omega))
      (other i (by omega) (by omega)) (by simp only [Nat.add_mul]; omega)
      (by simp only [Nat.add_mul]; omega))

theorem hitBound (xs : List Nat) (nd : xs.Nodup) (X Y Z : List Int)
    (hX : X.length = m) (hY : Y.length = m) (hZ : Z.length = m)
    (hm : 0 < m) (r : Int) (hr : r = 2 ∨ r = 6)
    (h : ∀ x ∈ xs, Hit X Y Z r x) :
    xs.length^14 ≤ 8^7 * 2 * 4^6 * m^27 := by
  classical
  have sel (x : Nat) : ∃ a b : Int, x ∈ xs →
      a ∈ X ∧ b ∈ Y ∧ a+b ∈ Z ∧ 3*a-b = r*(x:Int) := by
    by_cases hx : x ∈ xs
    · obtain ⟨a,b,ha⟩ := h x hx
      exact ⟨a,b,fun _ => ha⟩
    · exact ⟨0,0,fun e => False.elim (hx e)⟩
  let a x := Classical.choose (sel x)
  let b x := Classical.choose (Classical.choose_spec (sel x))
  have H (x : Nat) (hx : x ∈ xs) :
      a x ∈ X ∧ b x ∈ Y ∧ a x+b x ∈ Z ∧ 3*a x-b x = r*(x:Int) :=
    Classical.choose_spec (Classical.choose_spec (sel x)) hx
  apply projection xs nd a b X Y Z hX hY hZ hm (fun x hx => (H x hx).1)
    (fun x hx => (H x hx).2.1) (fun x hx => (H x hx).2.2.1)
  intro x hx y hy e
  rw [(H x hx).2.2.2,(H y hy).2.2.2] at e
  rcases hr with rfl|rfl <;> omega

/-- Uniform in k. The exponent 14/27 exceeds 1/2. -/
theorem saturation {k N : Nat} {A : List Nat} (hk : 4 ≤ k) (sat : Maximal k N A) :
    N^14 ≤ 2^48 * A.length^27 := by
  classical
  by_cases hN : N=0
  · simp [hN]
  have hm : 0 < A.length := by
    rcases covering hk sat 0 (by omega) with ⟨a,b,ha,_⟩|⟨a,b,ha,_⟩ <;>
      simpa [sitesOf] using List.length_pos_of_mem ha
  let p (x : Nat) := decide (EndSlot A x)
  let u := (List.range N).filter p
  let v := (List.range N).filter (fun x => !(p x))
  have count : N = u.length + v.length := by simpa only [List.length_range] using splitCount (List.range N) p
  have large : ∃ n, N ≤ 2*n ∧ n^14 ≤ 8^7 * 2 * 4^6 * A.length^27 := by
    by_cases hu : v.length ≤ u.length
    · refine ⟨u.length,by omega,hitBound u (List.nodup_range.sublist List.filter_sublist)
        (sitesOf A 1) (sitesOf A 1) (sitesOf A 2) (by simp [sitesOf]) (by simp [sitesOf])
        (by simp [sitesOf]) hm 2 (.inl rfl) ?_⟩
      intro x hx
      exact of_decide_eq_true (List.mem_filter.mp hx).2
    · refine ⟨v.length,by omega,hitBound v (List.nodup_range.sublist List.filter_sublist)
        (sitesOf A 1) (sitesOf A (-3)) (sitesOf A (-2)) (by simp [sitesOf]) (by simp [sitesOf])
        (by simp [sitesOf]) hm 6 (.inr rfl) ?_⟩
      intro x hx
      obtain ⟨h1,h2⟩ := List.mem_filter.mp hx
      exact (covering hk sat x (List.mem_range.mp h1)).resolve_left (by simpa [p] using h2)
  obtain ⟨n,hn,en⟩ := large
  apply Nat.le_trans (Nat.pow_le_pow_left hn 14)
  rw [Nat.mul_pow]
  apply Nat.le_trans (Nat.mul_le_mul_left (2^14) en)
  rw [← Nat.mul_assoc]
  exact Nat.le_refl _

#print axioms projection
#print axioms saturation
end SlotBound
