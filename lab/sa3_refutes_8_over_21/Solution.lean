import Challenge

namespace SA3Solution

open SA3Lower50_131 SA3Challenge

theorem proof_all_atoms_nonneg : TargetAllAtomsNonneg :=
  fun x0 x1 x2 x3 h01 h02 h03 h12 h13 h23 =>
    all_degree4_atoms_nonneg x0 x1 x2 x3 h01 h02 h03 h12 h13 h23

theorem proof_pair_3ap_obstruction : TargetPair3APObstruction :=
  fun u v a d huv hd hu0 hu1 hu2 hv0 hv1 hv2 =>
    pair_3ap_tag_sum_le_30 u v a d huv hd hu0 hu1 hu2 hv0 hv1 hv2

theorem proof_cramer_specialization : TargetCramerSpecialization :=
  fun B c0 c1 c2 c3 hB h0 h1 h2 h3 hsum =>
    poly3_specialization_nonzero B c0 c1 c2 c3 hB h0 h1 h2 h3 hsum

theorem proof_literal_refutes_8_over_21 : TargetLiteralRefutes8Over21 :=
  ⟨by decide, literal_interval_sa3_feasible_N1_to_8.2.2.2.2.2⟩

end SA3Solution
