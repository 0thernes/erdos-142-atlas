import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
Multilinear degree and an obstruction on a punctured Boolean cube.
The degree predicate generates the restrictions of ordinary real polynomials
using constants, sums and multiplication by a coordinate.
-/

set_option autoImplicit false
namespace EdgeTransfer
noncomputable section
abbrev Site := Finset ℕ
abbrev Fn := Site → ℝ

def bit (i : ℕ) (S : Site) : ℝ := if i ∈ S then 1 else 0

inductive Deg : ℕ → Fn → Prop
  | const (n : ℕ) (c : ℝ) : Deg n (fun _ => c)
  | add {n : ℕ} {f g : Fn} : Deg n f → Deg n g → Deg n (fun S => f S + g S)
  | coord {n : ℕ} {f : Fn} (i : ℕ) : Deg n f → Deg (n+1) (fun S => bit i S * f S)

variable {n m : ℕ} {f g : Fn}

theorem Deg.mono (h : Deg n f) (hn : n ≤ m) : Deg m f := by
  induction h generalizing m with
  | const => exact .const _ _
  | add _ _ ih jh => exact .add (ih hn) (jh hn)
  | coord i _ ih =>
    cases m with
    | zero => omega
    | succ m => exact .coord i (ih (by omega))

theorem Deg.mul (h : Deg n f) (j : Deg m g) :
    Deg (n+m) (fun S => f S * g S) := by
  induction h with
  | const l c =>
    have : Deg m (fun S => c * g S) := by
      induction j with
      | const => exact .const _ _
      | add _ _ ih jh => simpa only [mul_add] using ih.add jh
      | coord i _ ih => simpa only [mul_left_comm c] using ih.coord i
    exact this.mono (by omega)
  | add _ _ ih jh => simpa only [add_mul] using ih.add jh
  | coord i _ ih => simpa only [Nat.succ_add, mul_assoc] using ih.coord i

theorem Deg.sub (h : Deg n f) (j : Deg n g) :
    Deg n (fun S => f S - g S) := by
  simpa only [sub_eq_add_neg, mul_neg_one, Nat.add_zero] using
    h.add (j.mul (.const 0 (-1)))

theorem Deg.sq (h : Deg n f) : Deg (2*n) (fun S => (f S)^2) := by
  simpa only [two_mul, pow_two] using h.mul h

theorem deg_sum {ι : Type} (I : Finset ι) (F : ι → Fn) (h : ∀ a ∈ I, Deg n (F a)) :
    Deg n (fun S => ∑ a ∈ I, F a S) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using Deg.const n 0
  | @insert a I ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (by simp)).add (ih (fun b hb => h b (by simp [hb])))

def diff (i : ℕ) (f : Fn) (S : Site) : ℝ := f (insert i S) - f (S.erase i)

theorem Deg.ins (h : Deg n f) (i : ℕ) :
    Deg n (fun S => f (insert i S)) := by
  induction h with
  | const => exact .const _ _
  | add _ _ ih jh => exact ih.add jh
  | coord j _ ih =>
    by_cases e : j = i
    · subst j
      simp only [bit, Finset.mem_insert_self, ite_true, one_mul]
      exact ih.mono (by omega)
    · simpa only [bit, Finset.mem_insert, e, false_or] using ih.coord j

theorem Deg.delta (h : Deg n f) (i : ℕ) :
    Deg (n-1) (diff i f) ∧ (n = 0 → ∀ S, diff i f S = 0) := by
  induction h with
  | const => exact ⟨.const _ _, fun _ _ => sub_self _⟩
  | @add n f g _ _ ih jh =>
    have e : diff i (fun S => f S + g S) = fun S => diff i f S + diff i g S := by
      funext S
      unfold diff
      ring
    rw [e]
    exact ⟨ih.1.add jh.1, fun h S => by simp only [ih.2 h, jh.2 h, add_zero]⟩
  | @coord n f j hf ih =>
    refine ⟨?_, by omega⟩
    rw [Nat.add_sub_cancel]
    by_cases e : j = i
    · subst j
      unfold diff
      simpa only [bit, Finset.mem_insert_self, Finset.notMem_erase, ite_true,
        ite_false, zero_mul, one_mul, sub_zero] using hf.ins i
    · have eq : diff i (fun S => bit j S * f S) = fun S => bit j S * diff i f S := by
        funext S
        simp only [diff, bit, Finset.mem_insert, Finset.mem_erase, e, ne_eq, not_false_eq_true,
          true_and, false_or, mul_sub]
      rw [eq]
      cases n with
      | zero =>
        simp only [ih.2 rfl, mul_zero]
        exact .const _ _
      | succ n => exact ih.1.coord j

/-- A function of degree below the number of labels cannot be supported
only at the top of their cube. -/
theorem Deg.top {E : Site} (h : Deg n f) (lt : n < E.card)
    (zero : ∀ S : Site, S ⊂ E → f S = 0) : f E = 0 := by
  induction E using Finset.induction_on generalizing n f with
  | empty => simp at lt
  | @insert i E hi ih =>
    rw [Finset.card_insert_of_notMem hi] at lt
    have base := zero E (Finset.ssubset_insert hi)
    have dz : diff i f E = 0 := by
      cases n with
      | zero => exact (h.delta i).2 rfl E
      | succ n =>
        apply ih (h.delta i).1 (by omega)
        intro S hs
        have h1 : S ⊂ insert i E := lt_trans hs (Finset.ssubset_insert hi)
        have h2 : insert i S ⊂ insert i E := by
          refine ⟨Finset.insert_subset_insert i hs.1, ?_⟩
          intro hbad
          apply hs.2
          intro x hx
          have hx' := Finset.mem_insert.mp (hbad (Finset.mem_insert_of_mem hx))
          exact hx'.resolve_left (fun e => hi (e ▸ hx))
        rw [diff, Finset.erase_eq_of_notMem (fun hmem => hi (hs.1 hmem)),
          zero _ h2, zero _ h1, sub_self]
    simpa only [diff, Finset.erase_eq_of_notMem hi, base, sub_zero] using dz

end
end EdgeTransfer
