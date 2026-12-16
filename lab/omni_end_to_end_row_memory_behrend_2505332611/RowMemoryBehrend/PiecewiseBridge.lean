import RowMemoryBehrend.BridgeCore
import RowMemoryBehrend.CertAll

/-!
# Concrete Certified Witness Instantiation (`RowMemoryBehrend.PiecewiseBridge`)

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Affiliation: Independent Researcher, Spokane, Washington, USA
License: Apache-2.0

Connects the generic witness-to-continuum bridge (`BridgeCore.witnessHyp_of_certs`) to the
24 zero-Mathlib pure-kernel `decide` certificate modules (`CertAll`), yielding the concrete
`WitnessHyp pwW_cert pwP_cert pwH_cert pwJ_cert` with ZERO `sorry`, ZERO custom `axiom`,
and ZERO `native_decide`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace RowMemoryBehrend

/-- The certified piecewise-linear witness `W : ℝ → ℝ` on `[-1/2, 5/6]` (`n = 24,576`). -/
noncomputable def pwW_cert : ℝ → ℝ := pwW Cert.wTree

/-- Exact quadratic primitive `P` of `pwW_cert`. -/
noncomputable def pwP_cert : ℝ → ℝ := pwP Cert.wTree Cert.sTree

/-- Exact cubic double primitive `H` of `pwW_cert`. -/
noncomputable def pwH_cert : ℝ → ℝ := pwH Cert.wTree Cert.sTree Cert.s2Tree

/-- Exact quartic triple primitive `J` of `pwW_cert`. -/
noncomputable def pwJ_cert : ℝ → ℝ := pwJ Cert.wTree Cert.sTree Cert.s2Tree Cert.s3Tree

private theorem checkWRowBridge_eq_cert (i : Nat) (u v : Int) :
    checkWRowBridge i u v = Cert.checkWRow i u v := rfl

/-- **Certified Witness Theorem:**
The concrete `n = 24,576` rational witness `(pwW_cert, pwP_cert, pwH_cert, pwJ_cert)` satisfies
all 21 continuum hypotheses of `WitnessHyp` (`lamC = 116103669 / 200000000 = 0.580518345`). -/
theorem witnessHyp_cert : WitnessHyp pwW_cert pwP_cert pwH_cert pwJ_cert :=
  witnessHyp_of_certs
    Cert.cert_prefix_all
    (fun i hi => by rw [checkWRowBridge_eq_cert]; exact Cert.cert_w_row_all i hi)
    Cert.cert_mark_pieces
    Cert.cert_sproxy_endpoints
    Cert.cert_two_breakpoints
    Cert.cert_ord_all
    Cert.cert_mark_knots_all

end RowMemoryBehrend
