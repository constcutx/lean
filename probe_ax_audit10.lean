import eb8_attack
import eb10_attack
import berndt_pilot11
import rn_gap_step3
import lps3
import zsigmondy_bang9
import b24_final

/-! probe_ax_audit10.lean — сводный kernel-probe AUDIT-10 (ночная волна 10).
Каждая декларация сертифицируемых модулей должна зависеть только от
[propext, Classical.choice, Quot.sound]. -/

-- ============================================================
-- eb8_attack (EB-ATTACK-8: §1/§2/§3/§4)
-- ============================================================
#print axioms Eb8Attack.chi_add_mul_p
#print axioms Eb8Attack.BchiPsi8_eq_S2int
#print axioms Eb8Attack.S2int_23
#print axioms Eb8Attack.S2int_31
#print axioms Eb8Attack.S2int_47
#print axioms Eb8Attack.S2int_71
#print axioms Eb8Attack.h2rel_of_B8rel
#print axioms Eb8Attack.gammaOne_of_h2rel
#print axioms Eb8Attack.gammaOne_of_B8rel
#print axioms Eb8Attack.EB8_one_of_B8rel
#print axioms Eb8Attack.th3_remainder_of_B8rel

-- ============================================================
-- eb10_attack (EB-ATTACK-10-REDO: §1–§5)
-- ============================================================
#print axioms Eb10Attack.two_delta_ten_zero_eq
#print axioms Eb10Attack.delta_ten_zero_th1_of_ord
#print axioms Eb10Attack.delta_ten_zero_th2_of_ord
#print axioms Eb10Attack.gamma_ten_one_th1_of_ord
#print axioms Eb10Attack.gamma_ten_one_th2_of_ord
#print axioms Eb10Attack.EBlockB10K1_th1_of_ord
#print axioms Eb10Attack.EBlockB10K1_th2_of_ord
#print axioms Eb10Attack.delta_ten_one_th1_of_K51
#print axioms Eb10Attack.delta_ten_one_th2_of_K51
#print axioms Eb10Attack.th1_delta_goal_3mod8_of_K51
#print axioms Eb10Attack.th2_delta_goal_3mod8_of_K51
#print axioms Eb10Attack.EBlockB10K1_sixtyseven_via_ord

-- ============================================================
-- berndt_pilot11 (BERNDT-LEAN-11: спайк-8 + транспорт + витрины)
-- ============================================================
#print axioms BerndtPilot11.eb8one_rhs_eq_three
#print axioms BerndtPilot11.spike_iff_eb8one_seven
#print axioms BerndtPilot11.spike_iff_eb8one_three
#print axioms BerndtPilot11.spike_iff_eb8one
#print axioms BerndtPilot11.spike_three_form
#print axioms BerndtPilot11.eb8three_rhs_eq_seven
#print axioms BerndtPilot11.eb8three_rhs_eq_three
#print axioms BerndtPilot11.eb8three_of_eb8one
#print axioms BerndtPilot11.eblockB1_b8_iff_spike
#print axioms BerndtPilot11.spike_iff_EBlockB8K1_seven
#print axioms BerndtPilot11.th3_remainder_of_spike
#print axioms BerndtPilot11.h8_profile_of_spike
#print axioms BerndtPilot11.spike_root
#print axioms BerndtPilot11.spike_hundredseven
#print axioms BerndtPilot11.EB8one_hundredseven
#print axioms BerndtPilot11.BerndtTh71_b8_hundredseven
#print axioms BerndtPilot11.h8_profile_hundredseven
#print axioms BerndtPilot11.remainder_hundredtwentyseven
#print axioms BerndtPilot11.BerndtTh71_b8_hundredtwentyseven
#print axioms BerndtPilot11.spike_hundredthirtyone
#print axioms BerndtPilot11.spike_three_instances

-- ============================================================
-- rn_gap_step3 (RN-GAP-3: 13-факторизация, Гензель, тонкий слой)
-- ============================================================
#print axioms Rnagell.rn_gap_quad_diff
#print axioms Rnagell.rn_gap_factors_omega
#print axioms Rnagell.rn_gap_factors_sigma
#print axioms Rnagell.rn_gap_norm_delta
#print axioms Rnagell.rn_gap_norm_91_sub_omega
#print axioms Rnagell.rn_gap_root_24667
#print axioms Rnagell.rn_gap_root_811099
#print axioms Rnagell.rn_gap_root_5005403
#print axioms Rnagell.rn_gap_root_38559835
#print axioms Rnagell.rn_gap_root_239886427
#print axioms Rnagell.rn_gap_root_7756079195
#print axioms Rnagell.rn_gap_thin_21
#print axioms Rnagell.rn_gap_thin_29
#print axioms Rnagell.rn_gap_thin_37
#print axioms Rnagell.rn_gap_thin_45
#print axioms Rnagell.rn_gap_thin_53
#print axioms Rnagell.rn_gap_thin_61
#print axioms Rnagell.rn_gap_thin_69
#print axioms Rnagell.rn_gap_thin_77
#print axioms Rnagell.rn_gap_root_unique_mod13
#print axioms Rnagell.rn_gap_hensel_step_8283
#print axioms Rnagell.rn_gap_root_unique_mod14
#print axioms Rnagell.rn_gap_hensel_lift
#print axioms Rnagell.rn_gap_lift_8283
#print axioms Rnagell.rn_gap_root_unique_mod_succ

-- ============================================================
-- lps3 (LPS-3: генерация витрин, оба графа)
-- ============================================================
#print axioms LPS3.cinv5_spec
#print axioms LPS3.cinv5_mul
#print axioms LPS3.nf5_scale
#print axioms LPS3.wordMat13_det
#print axioms LPS3.order_w2_13
#print axioms LPS3.order_w3_13
#print axioms LPS3.order_w4_13
#print axioms LPS3.order_w7_13
#print axioms LPS3.order_w13_13
#print axioms LPS3.dvd1092_card_H513
#print axioms LPS3.card_H513_eq_1092_or_2184
#print axioms LPS3.H135_eq_top
#print axioms LPS3.closure_genSet135_eq_top
#print axioms LPS3.certWords513_length
#print axioms LPS3.certKeys513_chain
#print axioms LPS3.H513_eq_top
#print axioms LPS3.closure_genSet_eq_top
#print axioms LPS3.card_H513_eq
#print axioms LPS3.lps3_showcase

-- ============================================================
-- zsigmondy_bang9 (Ш2: мост orderOf для Φ_n(x,y)) — полный аудит-лист
-- ============================================================
#print axioms ZsigmondyBang9.zmod_natCast_eq_of_mod_eq
#print axioms ZsigmondyBang9.zmod_natCast_ne_of_mod_ne
#print axioms ZsigmondyBang9.eval_map_cyclotomic₂
#print axioms ZsigmondyBang9.intCast_cyclotomic₂_eval
#print axioms ZsigmondyBang9.dvd_iff_eval_eq_zero
#print axioms ZsigmondyBang9.dvd_of_orderOf_eq
#print axioms ZsigmondyBang9.dvd_eval_pow_of_dvd_eval
#print axioms ZsigmondyBang9.prime_dvd_of_dvd_eval_prime_of_eq
#print axioms ZsigmondyBang9.orderOf_eq_of_dvd_eval
#print axioms ZsigmondyBang9.dvd_eval_cyclotomic₂_iff_orderOf
#print axioms ZsigmondyBang9.orderOf_eq_of_dvd_eval_cyclotomic₂
#print axioms ZsigmondyBang9.dvd_eval_cyclotomic₂_of_orderOf_eq
#print axioms ZsigmondyBang9.not_dvd_eval_cyclotomic₂_of_orderOf_ne
#print axioms ZsigmondyBang9.dvd_sub_one_of_dvd_eval_cyclotomic₂
#print axioms ZsigmondyBang9.dvd_eval_cyclotomic₂_one_iff
#print axioms ZsigmondyBang9.isPrimitivePrimeDivisor_iff_dvd_eval_cyclotomic₂
#print axioms ZsigmondyBang9.demo_orderOf_seven
#print axioms ZsigmondyBang9.demo_orderOf_thirty_one
#print axioms ZsigmondyBang9.demo_orderOf_five
#print axioms ZsigmondyBang9.demo_dvd_seven
#print axioms ZsigmondyBang9.demo_dvd_thirty_one
#print axioms ZsigmondyBang9.demo_not_dvd_five
#print axioms ZsigmondyBang9.demo_iff_three
#print axioms ZsigmondyBang9.demo_iff_five
#print axioms ZsigmondyBang9.demo_one_iff_three
#print axioms ZsigmondyBang9.demo_dvd_sub_one
#print axioms ZsigmondyBang9.demo_primitive_two_three_seven

-- ============================================================
-- b24_final (стабильность: ревизия == AUDIT-8/9)
-- ============================================================
#print axioms B24Final.sum_chi12_eq_Ssum
#print axioms B24Final.BchiPsi_12_eq_neg_hMinus3P
#print axioms B24Final.BchiPsi_12_eq_neg_classNumber
#print axioms B24Final.goal_psi12_bridge_proved
#print axioms B24Final.chi_bridge_cast
#print axioms B24Final.quartet_bridges
#print axioms B24Final.BchiPsi_12_seven
#print axioms B24Final.BchiPsi_12_seventy_one
#print axioms B24Final.quartet_witness_seven
