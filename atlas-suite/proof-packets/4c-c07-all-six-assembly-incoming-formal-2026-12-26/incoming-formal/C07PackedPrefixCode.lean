import C07PackedPrefixData
import C07EndpointRows0
import C07NewRateRows0
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace C07PackedPrefixCode
open C07PackedPrefixData
def gap (cl : Nat) (a b : C07EndpointCore.EP) : Nat :=
  let p := getPair cl a.ix
  let q := getPair cl b.ix
  (q.1+q.2*b.n/b.d)-(p.1+(p.2*a.n+a.d-1)/a.d)
def check (e : C07EndpointCore.R) (c : C07NewRateCore.Row) : Bool :=
  decide (c.inc ≤ 2*gap e.cls e.a e.b+gap e.cls e.c e.d)
theorem block0 : (List.zipWith check C07EndpointRows0.block0 C07NewRateRows0.block0.toList).all id=true := by decide +kernel
#print axioms block0
end C07PackedPrefixCode
