import Std
set_option autoImplicit false
set_option warningAsError true
namespace CarryATG

def digitsSafe : List Int := [0,2,7]
def digitsBad : List Int := [0,2,5]
def carryStates : List Int := [-1,0,1]
def triples (D : List Int) : List (Int × Int × Int) :=
  D.flatMap fun x => D.flatMap fun y => D.map fun z => (x,y,z)

def edgeCount (D : List Int) (c c' : Int) : Int :=
  ((triples D).filter fun t =>
    t.1 + t.2.2 - 2*t.2.1 + c == 10*c').length

def transfer (D : List Int) : List (List Int) :=
  carryStates.map fun c => carryStates.map fun c' => edgeCount D c c'

theorem safe_transfer :
    transfer digitsSafe = [[0,0,0],[1,3,1],[0,0,2]] := by decide
theorem bad_transfer :
    transfer digitsBad = [[0,2,0],[1,3,1],[0,0,0]] := by decide

def get (a : List (List Int)) (i j : Nat) : Int :=
  ((a[i]?).getD [])[j]?.getD 0

def mul (a b : List (List Int)) : List (List Int) :=
  (List.range 3).map fun i => (List.range 3).map fun j =>
    ((List.range 3).map fun k => get a i k * get b k j).sum

def det (a : List (List Int)) : Int :=
  get a 0 0 * (get a 1 1 * get a 2 2 - get a 1 2 * get a 2 1)
  - get a 0 1 * (get a 1 0 * get a 2 2 - get a 1 2 * get a 2 0)
  + get a 0 2 * (get a 1 0 * get a 2 1 - get a 1 1 * get a 2 0)

def Ps : List (List Int) := [[0,1,0],[0,0,1],[1,0,0]]
def Qs : List (List Int) := [[1,-1,-3],[0,0,1],[0,1,0]]
def Pb : List (List Int) := [[0,1,0],[1,0,0],[0,0,1]]
def Qb : List (List Int) := [[1,-3,-1],[0,1,0],[0,0,1]]
def commonSmith : List (List Int) := [[1,0,0],[0,2,0],[0,0,0]]

theorem safe_smith_witness :
    det Ps = 1 ∧ det Qs = -1 ∧
    mul (mul Ps (transfer digitsSafe)) Qs = commonSmith := by decide
theorem bad_smith_witness :
    det Pb = -1 ∧ det Qb = 1 ∧
    mul (mul Pb (transfer digitsBad)) Qb = commonSmith := by decide

def frobeniusSq (a : List (List Int)) : Int :=
  (a.flatMap fun row => row.map fun x => x*x).sum

theorem same_height :
    frobeniusSq (transfer digitsSafe) = 15 ∧
    frobeniusSq (transfer digitsBad) = 15 := by decide

-- Row-vector recurrences for the exact 3-state transfer matrices.
def safeRow : Nat → Nat × Nat × Nat
  | 0 => (0,1,0)
  | n+1 => let r := safeRow n; (r.2.1, 3*r.2.1, r.2.1+2*r.2.2)

theorem safe_center_all (n : Nat) : (safeRow n).2.1 = 3^n := by
  induction n with
  | zero => decide
  | succ n ih =>
      simp only [safeRow, Nat.pow_succ, ih]
      exact Nat.mul_comm _ _

def badRow : Nat → Nat × Nat × Nat
  | 0 => (0,1,0)
  | n+1 => let r := badRow n; (r.2.1, 2*r.1+3*r.2.1,r.2.1)

theorem bad_center_recurrence (n : Nat) :
    (badRow (n+2)).2.1 =
      3*(badRow (n+1)).2.1 + 2*(badRow n).2.1 := by
  simp only [badRow]
  omega

theorem center_depth_two :
    (safeRow 2).2.1 = 9 ∧ (badRow 2).2.1 = 11 := by decide

-- Actual base-10 words witnessing the bad carry cycle, low digit first.
def value2 (a b : Int) : Int := a+10*b

theorem bad_word_witness :
    0 ∈ digitsBad ∧ 5 ∈ digitsBad ∧ 2 ∈ digitsBad ∧
    value2 0 0 = 0 ∧ value2 5 2 = 25 ∧ value2 0 5 = 50 ∧
    value2 0 0 + value2 0 5 = 2*value2 5 2 := by decide

#print axioms safe_transfer
#print axioms bad_transfer
#print axioms safe_smith_witness
#print axioms bad_smith_witness
#print axioms same_height
#print axioms safe_center_all
#print axioms bad_center_recurrence
#print axioms center_depth_two
#print axioms bad_word_witness
theorem unique_labelled_row (x x' y z c cp cp' : Int)
    (hx : 0 ≤ x) (hx9 : x < 10) (hx' : 0 ≤ x') (hx9' : x' < 10)
    (h : x+z-2*y+c=10*cp) (h' : x'+z-2*y+c=10*cp') :
    x=x' ∧ cp=cp' := by omega

theorem bounded_carry (x y z c cp : Int)
    (hx : 0 ≤ x) (hx9 : x < 10) (hy : 0 ≤ y) (hy9 : y < 10)
    (hz : 0 ≤ z) (hz9 : z < 10) (hc : -1 ≤ c) (hc1 : c ≤ 1)
    (h : x+z-2*y+c=10*cp) : -1 ≤ cp ∧ cp ≤ 1 := by omega

def labelledSupport (D : List Int) : List (Int × Int) :=
  (D.flatMap fun x => carryStates.map fun cp => (x,cp)).filter fun r =>
    (triples D).any fun t =>
      t.1 == r.1 && carryStates.any (fun c => t.1+t.2.2-2*t.2.1+c == 10*r.2)

theorem safe_labelled_support :
    labelledSupport digitsSafe = [(0,0),(2,-1),(2,0),(2,1),(7,0),(7,1)] := by decide
theorem bad_labelled_support :
    labelledSupport digitsBad = [(0,-1),(0,0),(2,0),(5,0),(5,1)] := by decide

abbrev DigitTriple := Int × Int × Int
def delta (t : DigitTriple) : Int := t.1+t.2.2-2*t.2.1
def residual (B : Int) : List DigitTriple → Int
  | [] => 0
  | t::ts => delta t + B*residual B ts

def CarryPath (B : Int) : Int → Int → List DigitTriple → Prop
  | c,d,[] => c=d
  | c,d,t::ts => ∃ e : Int, delta t + c = B*e ∧ CarryPath B e d ts

-- The integer carry-path condition is exactly the digit residual equation.
theorem path_telescopes (B : Int) (ts : List DigitTriple) (c d : Int) :
    CarryPath B c d ts → residual B ts = B^ts.length*d-c := by
  induction ts generalizing c d with
  | nil =>
    simp [CarryPath, residual]
    omega
  | cons t ts ih =>
    intro h
    obtain ⟨e,h1,h2⟩ := h
    have h3 := ih e d h2
    simp only [residual, List.length_cons, Int.pow_succ]
    rw [h3]
    grind

theorem residual_path (B : Int) (ts : List DigitTriple) (c d : Int) :
    residual B ts = B^ts.length*d-c → CarryPath B c d ts := by
  induction ts generalizing c d with
  | nil =>
    simp [CarryPath, residual]
    omega
  | cons t ts ih =>
    intro h
    let e := B^ts.length*d-residual B ts
    refine ⟨e, ?_, ih e d ?_⟩
    · simp only [residual, List.length_cons, Int.pow_succ] at h
      dsimp [e]
      grind
    · dsimp [e]
      omega

theorem closed_path_iff_AP (B : Int) (ts : List DigitTriple) :
    CarryPath B 0 0 ts ↔ residual B ts=0 := by
  constructor
  · intro hp
    simpa using path_telescopes B ts 0 0 hp
  · intro hr
    apply residual_path
    simpa using hr

#print axioms unique_labelled_row
#print axioms bounded_carry
#print axioms safe_labelled_support
#print axioms bad_labelled_support
#print axioms path_telescopes
#print axioms residual_path
#print axioms closed_path_iff_AP

theorem simultaneous_syndrome (r : Int) (hlo : -29 ≤ r) (hhi : r ≤ 29)
    (h5 : r % 5 = 0) (h7 : r % 7 = 0) : r = 0 := by omega

theorem digit_range_safe (x : Int) (h : x ∈ digitsSafe) :
    0 ≤ x ∧ x < 10 := by
  simp [digitsSafe] at h
  omega

theorem safe_step_rule (x y z c cp : Int)
    (hx : x ∈ digitsSafe) (hy : y ∈ digitsSafe) (hz : z ∈ digitsSafe)
    (hc : -1 ≤ c) (hc1 : c ≤ 1) (_hp : -1 ≤ cp) (_hp1 : cp ≤ 1)
    (he : x+z-2*y+c=10*cp) :
    c ≠ -1 ∧ (c=1 → cp=1) ∧ (c=0 → cp=0 → x=y ∧ y=z) := by
  simp [digitsSafe] at hx hy hz
  rcases hx with h|h|h <;> rcases hy with h'|h'|h' <;>
    rcases hz with h''|h''|h'' <;> omega

def safeTriples (ts : List DigitTriple) : Prop :=
  ∀ t ∈ ts, t.1 ∈ digitsSafe ∧ t.2.1 ∈ digitsSafe ∧ t.2.2 ∈ digitsSafe

theorem safe_no_return_from_nonzero (ts : List DigitTriple) (c : Int)
    (hlo : -1 ≤ c) (hhi : c ≤ 1) (hc : c ≠ 0) (hd : safeTriples ts) :
    ¬ CarryPath 10 c 0 ts := by
  induction ts generalizing c with
  | nil => simpa [CarryPath] using hc
  | cons t ts ih =>
    intro h
    obtain ⟨e,he,ht⟩ := h
    obtain ⟨hx,hy,hz⟩ := hd t (by simp)
    have hxR := digit_range_safe _ hx
    have hyR := digit_range_safe _ hy
    have hzR := digit_range_safe _ hz
    have hE := bounded_carry _ _ _ c e hxR.1 hxR.2 hyR.1 hyR.2 hzR.1 hzR.2 hlo hhi (by simpa [delta] using he)
    have hr := safe_step_rule _ _ _ c e hx hy hz hlo hhi hE.1 hE.2 (by simpa [delta] using he)
    have h1 : c=1 := by omega
    have hne : e≠0 := by have := hr.2.1 h1; omega
    exact ih e hE.1 hE.2 hne (fun v hv => hd v (by simp [hv])) ht

theorem safe_closed_diagonal (ts : List DigitTriple)
    (hd : safeTriples ts) (hp : CarryPath 10 0 0 ts) :
    ∀ t ∈ ts, t.1 = t.2.1 ∧ t.2.1 = t.2.2 := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    obtain ⟨e,he,ht⟩ := hp
    obtain ⟨hx,hy,hz⟩ := hd t (by simp)
    have hxR := digit_range_safe _ hx
    have hyR := digit_range_safe _ hy
    have hzR := digit_range_safe _ hz
    have hE := bounded_carry _ _ _ 0 e hxR.1 hxR.2 hyR.1 hyR.2 hzR.1 hzR.2 (by decide) (by decide) (by simpa [delta] using he)
    have hd' : safeTriples ts := fun v hv => hd v (by simp [hv])
    have hzero : e=0 := by
      by_cases hc : e=0
      · exact hc
      · exact False.elim (safe_no_return_from_nonzero ts e hE.1 hE.2 hc hd' ht)
    have hdiag := (safe_step_rule _ _ _ 0 e hx hy hz (by decide) (by decide) hE.1 hE.2 (by simpa [delta] using he)).2.2 rfl hzero
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact hdiag
    · exact ih hd' (hzero ▸ ht) v hv

theorem safe_all_depth_AP_free (ts : List DigitTriple)
    (hd : safeTriples ts) (hr : residual 10 ts=0) :
    ∀ t ∈ ts, t.1=t.2.1 ∧ t.2.1=t.2.2 :=
  safe_closed_diagonal ts hd ((closed_path_iff_AP 10 ts).2 hr)

#print axioms simultaneous_syndrome
#print axioms digit_range_safe
#print axioms safe_step_rule
#print axioms safe_no_return_from_nonzero
#print axioms safe_closed_diagonal
#print axioms safe_all_depth_AP_free

end CarryATG

