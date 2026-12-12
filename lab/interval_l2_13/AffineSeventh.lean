/-!
Exact finite coefficient check for the rational affine certificate at density 1/7.
Only Lean's kernel and prelude are used. This file verifies the line census,
orbit coefficients and the integer localizing margin. The gluing argument
and the implication for all interval sizes are proved in PROOF.md.
-/
namespace AffineSeventh

set_option maxHeartbeats 4000000
set_option maxRecDepth 4096


/-- The map X ↦ (x + t X) / d, with positive t and d in the certificate. -/
structure Shift where
  x : Int
  t : Int
  d : Int

def E : Shift := ⟨0,1,1⟩
def positive (g : Shift) : Bool := g.t > 0 && g.d > 0
def same (g h : Shift) : Bool := g.x*h.d == h.x*g.d && g.t*h.d == h.t*g.d
def rev (g : Shift) : Shift := ⟨g.d-g.x-g.t,g.t,g.d⟩
def inv (g : Shift) : Shift := ⟨-g.x,g.d,g.t⟩
def divShift (g h : Shift) : Shift :=
  ⟨h.x*g.d-g.x*h.d, h.t*g.d, h.d*g.t⟩
def related (g h : Shift) : Bool :=
  same g h || same (inv g) h || same (rev g) h || same (inv (rev g)) h

def orbitSize (g : Shift) : Int :=
  if same g E then 1 else if g.t == g.d || 2*g.x+g.t == g.d then 2 else 4

def reps : List Shift :=
  [E, ⟨-1,1,1⟩, ⟨-2,2,1⟩, ⟨-1,2,1⟩, ⟨-3,2,1⟩, ⟨-2,1,1⟩,
   ⟨-4,3,1⟩, ⟨-4,2,1⟩, ⟨-1,3,1⟩, ⟨-2,4,1⟩, ⟨-2,3,2⟩,
   ⟨-3,5,1⟩, ⟨-2,5,2⟩, ⟨-1,2,2⟩, ⟨-3,4,2⟩, ⟨-2,4,3⟩]

/-- A*x + B*y = C on the pair (x,y), with the other pair fixed at (0,1). -/
abbrev Line := Int × Int × Int
def ov : List Line := [(1,0,0),(0,1,0),(1,0,1),(0,1,1)]
def ap : List Line :=
  [(2,0,1),(0,2,1),(1,1,0),(1,1,2),(1,0,-1),(1,0,2),
   (0,1,-1),(0,1,2),(2,-1,0),(-1,2,0),(2,-1,1),(-1,2,1)]
def aForms : List Line := [(1,1,1),(-1,1,1),(-1,1,-1)]
def bForms : List Line :=
  [(2,-1,-1),(-1,2,-1),(2,-1,2),(-1,2,2),(-1,1,2),(-2,2,1),
   (-1,1,-2),(-2,2,-1),(2,1,1),(1,2,1),(2,1,2),(1,2,2)]
def hits (g : Shift) (ls : List Line) : Int :=
  Int.ofNat (ls.countP fun (a,b,c) => a*g.x+b*(g.x+g.t) == c*g.d)
def residual (g : Shift) : Int :=
  let m := hits g ap
  let k := hits g ov
  let baseline := if k == 2 then 144 else if k == 1 then
                    (if m == 0 then 0 else -20)
                  else if m == 0 then 0 else 4*(m-1)
  baseline - 2*hits g aForms - hits g bForms

def intersectionOK (l r : Line) : Bool :=
  let (a,b,c) := l
  let (u,v,w) := r
  let d := a*v-b*u
  let x := c*v-b*w
  let y := a*w-c*u
  let g : Shift := if d > 0 then ⟨x,y-x,d⟩ else ⟨-x,x-y,-d⟩
  !(positive g) || reps.any (related g)

def census : Bool :=
  (ov ++ ap).all fun l => (ov ++ ap ++ aForms ++ bForms).all (intersectionOK l)

structure Sq where
  weight : Int
  a : Int
  b : Int
  c : Int
  g : Shift
  h : Shift

def cert : List Sq :=
  [⟨14,-1,2,-1,⟨-1,1,1⟩,⟨-2,2,1⟩⟩,
   ⟨5,2,-1,-1,⟨-1,1,1⟩,⟨1,1,1⟩⟩,
   ⟨36,2,-1,-1,⟨-1,1,1⟩,⟨1,1,2⟩⟩,
   ⟨12,-1,1,-1,⟨-1,1,1⟩,⟨1,1,3⟩⟩,
   ⟨8,2,-1,-1,⟨-2,2,1⟩,⟨-1,2,1⟩⟩,
   ⟨10,-1,2,-1,⟨-2,2,1⟩,⟨-2,4,1⟩⟩,
   ⟨6,-1,-1,2,⟨-2,2,1⟩,⟨-3,5,1⟩⟩,
   ⟨4,-1,2,-1,⟨-2,2,1⟩,⟨-1,2,2⟩⟩,
   ⟨26,2,-1,-1,⟨0,1,2⟩,⟨-1,2,1⟩⟩,
   ⟨12,-1,1,-1,⟨0,1,2⟩,⟨-1,2,3⟩⟩,
   ⟨6,-1,2,-1,⟨0,1,2⟩,⟨-2,1,1⟩⟩,
   ⟨1,-1,-1,2,⟨2,1,1⟩,⟨1,4,2⟩⟩,
   ⟨24,1,1,0,⟨-2,3,2⟩,E⟩]

def covered (g : Shift) : Bool := reps.any (related g)
def valid (s : Sq) : Bool :=
  s.weight > 0 && positive s.g && positive s.h &&
  covered s.g && covered s.h && covered (divShift s.g s.h)
def coeff (r : Shift) (s : Sq) : Int :=
  s.weight * ((if same r E then s.a*s.a+s.b*s.b+s.c*s.c else 0) +
    (if related r s.g then 2*s.a*s.b else 0) +
    (if related r s.h then 2*s.a*s.c else 0) +
    (if related r (divShift s.g s.h) then 2*s.b*s.c else 0))
def exact (r : Shift) : Bool :=
  (cert.map (coeff r)).sum == 6 * orbitSize r * residual r

theorem affine_census : census = true := by decide +kernel
theorem distinct_reps : (reps.all fun g => positive g &&
    reps.countP (related g) == 1) = true := by decide +kernel
theorem covered_shifts : cert.all valid = true := by decide +kernel
theorem coefficient_identity : reps.all exact = true := by decide +kernel
theorem shift_count : (reps.map orbitSize).sum = 53 := by decide +kernel
theorem diagonal : residual E = 136 := by decide +kernel
-- Cross-multiply 6/7 - 9/42 - 18/77 = 9/22, without truncated division.
theorem localizing_margin :
    (6*42*77 - 9*7*77 - 18*7*42 : Int)*22 = 9*7*42*77 := by decide +kernel
#print axioms affine_census
#print axioms coefficient_identity
end AffineSeventh
