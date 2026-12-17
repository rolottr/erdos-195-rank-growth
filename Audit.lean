import Erdos195

/-!
# Axiom audit

`lake env lean Audit.lean` prints the axioms used by the definitions and theorems of this
repository. `verify.sh` checks that the output lists only `propext`, `Classical.choice` and
`Quot.sound`.
-/

-- Statements (type-check only), pointwise lemmas and rank-growth theorems
example : Prop := Erdos195.erdos_195_rank_growth_ge_stmt (6903 / 2000)
example : Prop := Erdos195.erdos_195_four_forced_stmt
example : Prop := Erdos195.erdos_195_leq_5_bound_stmt
example : Prop := Erdos195.erdos_195_leq_4_bound_stmt
example : Prop := Erdos195.erdos_195_three_le_stmt
#print axioms Erdos195.hasMonotoneAP_iff_direct
#print axioms Erdos195.sSup_erdos195Set_le_of_avoiding
#print axioms Erdos195.three_eq_sSup_erdos195Set_iff
#print axioms Erdos195.four_eq_sSup_erdos195Set_iff
#print axioms Erdos195.bounds_stub
#print axioms Erdos195.two_mul_le_T_Z
#print axioms Erdos195.erdos_195_rank_growth_ge_two
#print axioms Erdos195.erdos_195_rank_growth_implies_ereal_limsup
#print axioms Erdos195.erdos_195_rank_growth_of_four_eq_sSup
#print axioms Erdos195.sSup_le_three_of_not_rank_growth
#print axioms Erdos195.leq_5_of_leq_4
#print axioms Erdos195.three_le_and_le_four_of_witness
#print axioms Erdos195.eq_three_or_four_of_three_le_and_leq_4
#print axioms Erdos195.Pointwise.symm_lt_of_pRad_lt
#print axioms Erdos195.Pointwise.hasMonotoneAP_four_of_pRad_strictMono
#print axioms Erdos195.Pointwise.forbid_AP_pRad
#print axioms Erdos195.Pointwise.forbid_AP_scaled
#print axioms Erdos195.Pointwise.forbid_AP4_zero_start
#print axioms Erdos195.Pointwise.forbid_Fork_two_sign
#print axioms Erdos195.Pointwise.forbid_Fork6_scaled
#print axioms Erdos195.Pointwise.forbid_ChainT1_step
#print axioms Erdos195.Pointwise.forbid_ZeroE_step
#print axioms Erdos195.Pointwise.forbid_r3Z_triple
#print axioms Erdos195.Pointwise.forbid_Band4AP_quadruple
#print axioms Erdos195.Pointwise.odd_cycle_chain_bound
#print axioms Erdos195.Pointwise.tri_upper_pointwise
#print axioms Erdos195.Pointwise.tri_lower_bonferroni_pointwise
#print axioms Erdos195.Pointwise.erdos195_avoiding_four_bounds_sSup
#print axioms Erdos195.Pointwise.four_mem_erdos195Set_of_obstruction
#print axioms Erdos195.RankGrowth.credit_telescoping
#print axioms Erdos195.RankGrowth.exists_F1_cutoff
#print axioms Erdos195.RankGrowth.harmonic_avg_F1_nat
#print axioms Erdos195.RankGrowth.harmonic_scale_shift_Zbox
#print axioms Erdos195.RankGrowth.harmonic_bound_F3a
#print axioms Erdos195.RankGrowth.forbid_ChainT1_hop
#print axioms Erdos195.RankGrowth.harmonic_bound_ChainT1
#print axioms Erdos195.RankGrowth.checkFastCert_sound
#print axioms Erdos195.RankGrowth.uncond_rank_growth_of_cert
#print axioms Erdos195.RankGrowth.uncondCertR5_valid
#print axioms Erdos195.RankGrowth.uncondCertR5_fast_ok
#print axioms Erdos195.RankGrowth.uncondCertR5_pen_eq
#print axioms Erdos195.RankGrowth.rank_growth_ge_of_real_limsup
#print axioms Erdos195.erdos_195_rank_growth_ge_three
#print axioms Erdos195.erdos_195_ereal_limsup_ge_three
#print axioms Erdos195.erdos_195_rank_growth_ge_6903_2000
#print axioms Erdos195.erdos_195_rank_growth_ge_certZ_uncond
#print axioms Erdos195.erdos_195_rank_growth_ge_baseline_uncond
#print axioms Erdos195.erdos_195_ereal_limsup_ge_6903_2000
#print axioms Erdos195.erdos_195_ereal_limsup_gt_two_add_sqrt_two_uncond
#print axioms Erdos195.MultiScale.uncond_multiscale_rank_growth
#print axioms Erdos195.erdos_195_rank_growth_ge_36563_10000
#print axioms Erdos195.erdos_195_ereal_limsup_ge_36563_10000
