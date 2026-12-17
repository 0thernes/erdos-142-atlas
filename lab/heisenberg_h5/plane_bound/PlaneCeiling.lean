import Std

/- An incidence proof for the 11-point ceiling in a plane of order five.
   S lists 12 selected points, C the other 13, and L the 30 lines.
   The two intersection conditions are ordinary incidence properties.
   No search over subsets, SAT proof, or native reduction is used. -/
namespace PlaneCeiling

variable {A B : Type}

def total (xs : List A) (f : A → Nat) : Nat := (xs.map f).sum

@[simp] theorem empty (f : A → Nat) : total [] f = 0 := rfl
@[simp] theorem cons (x : A) (xs : List A) (f : A → Nat) :
    total (x::xs) f = f x + total xs f := by simp [total]

theorem add (xs : List A) (f g : A → Nat) :
    total xs (fun x => f x + g x) = total xs f + total xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [cons, ih]; omega

theorem scale (xs : List A) (a : Nat) (f : A → Nat) :
    total xs (fun x => a * f x) = a * total xs f := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.left_distrib]

theorem constant (xs : List A) (a : Nat) :
    total xs (fun _ => a) = xs.length * a := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.succ_mul, Nat.add_comm]

theorem mono (xs : List A) {f g : A → Nat} (h : ∀ x ∈ xs, f x ≤ g x) :
    total xs f ≤ total xs g := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    rw [cons, cons]
    exact Nat.add_le_add (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

theorem eqsum (xs : List A) {f g : A → Nat} (h : ∀ x ∈ xs, f x = g x) :
    total xs f = total xs g :=
  Nat.le_antisymm (mono xs (fun x hx => Nat.le_of_eq (h x hx))) (mono xs (fun x hx => Nat.le_of_eq (h x hx).symm))

theorem flipSum (xs : List A) (ys : List B) (f : A → B → Nat) :
    total xs (fun x => total ys (f x)) = total ys (fun y => total xs (fun x => f x y)) := by
  induction xs with
  | nil => simp [constant]
  | cons x xs ih => simp only [cons, ih, add]

theorem hit [DecidableEq A] (xs : List A) (p : A) (w : Nat) (hn : xs.Nodup) :
    total xs (fun q => if p = q then w else 0) = if p ∈ xs then w else 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx,hs⟩ := List.nodup_cons.mp hn
    by_cases h : p = x
    · subst p; simp [ih hs, hx]
    · simp [ih hs, h]

def count (xs : List A) (I : A → B → Nat) (l : B) := total xs (fun p => I p l)

theorem moment (xs : List A) (ys : List B) (I : A → B → Nat) :
    total ys (count xs I) = total xs (fun p => total ys (I p)) :=
  (flipSum xs ys I).symm

theorem square (xs : List A) (ys : List B) (I : A → B → Nat) :
    total ys (fun l => count xs I l * count xs I l) =
    total xs (fun p => total ys (fun l => I p l * count xs I l)) := by
  rw [flipSum xs ys (fun p l => I p l * count xs I l)]
  apply eqsum
  intro l _
  simp only [Nat.mul_comm (I _ l), scale, count]

theorem row (xs : List A) (ys : List B) (I : A → B → Nat) (p : A) :
    total ys (fun l => I p l * count xs I l) =
    total xs (fun q => total ys (fun l => I p l * I q l)) := by
  rw [flipSum xs ys (fun q l => I p l * I q l)]
  simp only [scale, count]

theorem filterCount (xs : List A) (d : A → Nat) :
    total xs (fun l => if d l = 0 then 1 else 0) =
    (xs.filter fun l => d l == 0).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : d x = 0 <;> simp [h, ih, Nat.add_comm]

theorem noTwelve [DecidableEq A] [DecidableEq B]
    (S C : List A) (L : List B) (I : A → B → Nat)
    (hs : S.length = 12) (hc : C.length = 13) (hl : L.length = 30)
    (ns : S.Nodup) (nl : L.Nodup)
    (bit : ∀ p ∈ S, ∀ l ∈ L, I p l ≤ 1)
    (degree : ∀ p ∈ S, total L (I p) = 6)
    (size : ∀ l ∈ L, count S I l + count C I l = 5)
    (join : ∀ p ∈ S, ∀ q ∈ S,
      total L (fun l => I p l * I q l) = 1 + if p = q then 5 else 0)
    (meet : ∀ l ∈ L, ∀ m ∈ L,
      total C (fun p => I p l * I p m) ≤ 1 + if l = m then 4 else 0)
    (cap : ∀ l ∈ L, count S I l ≤ 3) : False := by
  let d := count S I
  have pencil (p) (hp : p ∈ S) : total L (fun l => I p l * d l) = 17 := by
    rw [row, eqsum S (join p hp), add, constant, hs, hit S p 5 ns, ite_eq_left hp]
  have single (l) (hl' : l ∈ L) : d l ≠ 1 := by
    intro h
    have z (p) (hp : p ∈ S) : I p l = 0 := by
      by_cases hn : I p l = 0
      · exact hn
      have step (m) (hm : m ∈ L) :
          I p m * d m + (if l = m then 2 else 0) ≤ 3 * I p m := by
        have b := bit p hp m hm
        have c : d m ≤ 3 := cap m hm
        by_cases e : l = m
        · subst m; simp [h]; omega
        · rw [ite_eq_right e]; rcases (show I p m = 0 ∨ I p m = 1 by omega) with f | f <;> simp [f, c]
      have j := mono L step
      rw [add, pencil p hp, hit L l 2 nl, ite_eq_left hl', scale, degree p hp] at j
      omega
    have z' : d l = 0 := by
      change total S (fun p => I p l) = 0
      rw [eqsum S z, constant, Nat.mul_zero]
    omega
  have sum1 : total L d = 72 := by
    rw [moment, eqsum S degree, constant, hs]
  have sum2 : total L (fun l => d l * d l) = 204 := by
    rw [square, eqsum S pencil, constant, hs]
  let E := L.filter fun l => d l == 0
  have en : E.length = 4 := by
    have poly (l) (h : l ∈ L) :
        d l * d l + 6 = 5 * d l + 6 * (if d l = 0 then 1 else 0) := by
      have a : d l ≤ 3 := cap l h
      have b := single l h
      rcases (show d l = 0 ∨ d l = 2 ∨ d l = 3 by omega) with f|f|f <;> simp [f]
    have t := eqsum L poly
    rw [add, sum2, constant, hl, add, scale, sum1, scale, filterCount] at t
    unfold E; omega
  have sub (l) (h : l ∈ E) : l ∈ L := (List.mem_filter.mp h).1
  have ne : E.Nodup := nl.filter _
  let J := fun (l : B) (p : A) => I p l
  let v := count E J
  have five (l) (h : l ∈ E) : total C (J l) = 5 := by
    have t := size l (sub l h)
    have a : d l = 0 := beq_iff_eq.mp (List.mem_filter.mp h).2
    change d l + total C (J l) = 5 at t
    omega
  have sumV : total C v = 20 := by rw [moment, eqsum E five, constant, en]
  have sumVV : total C (fun p => v p * v p) ≤ 32 := by
    have atMost (l) (h : l ∈ E) : total C (fun p => J l p * v p) ≤ 8 := by
      rw [row]
      have t := mono E (fun m hm => meet l (sub l h) m (sub m hm))
      rw [add, constant, en, hit E l 4 ne, ite_eq_left h] at t
      exact t
    rw [square]
    have t := mono E atMost
    rw [constant, en] at t
    exact t
  have poly (p) (_ : p ∈ C) : 3 * v p ≤ v p * v p + 2 := by
    by_cases a : 3 ≤ v p
    · exact Nat.le_trans (Nat.mul_le_mul_right _ a) (Nat.le_add_right _ _)
    · rcases (show v p = 0 ∨ v p = 1 ∨ v p = 2 by omega) with f|f|f <;> simp [f]
  have t := mono C poly
  rw [scale, sumV, add, constant, hc] at t
  omega

#print axioms noTwelve
end PlaneCeiling
