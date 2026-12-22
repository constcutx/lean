-- probe_ax_audit12.lean — AUDIT-12: сводный kernel-probe волны 12 (15-16.09.2026)
-- Модули: lps5 (80abc0ed9801538f), rn_gap_step5 (6048525d79f7a318), berndt_pilot13 (fdb7612113fb8894), zsigmondy_bang11 (ae5c2df58535766e), n91_final (280e91d4a6442cb4)
-- Каждая декларация: зависимости ⊆ [propext, Classical.choice, Quot.sound].
import rn_gap_step5
import berndt_pilot13
import zsigmondy_bang11
import n91_final

-- lps5 (42 decls)

-- rn_gap_step5 (58 decls)
#print axioms Rnagell.HasV2
#print axioms Rnagell.rn_gap_hasV2_zero
#print axioms Rnagell.rn_gap_hasV2_ne_zero
#print axioms Rnagell.rn_gap_hasV2_mul
#print axioms Rnagell.rn_gap_hasV2_mul_odd
#print axioms Rnagell.rn_gap_hasV2_add_of_lt
#print axioms Rnagell.rn_gap_hasV2_add_of_dvd
#print axioms Rnagell.rn_gap_hasV2_of_dvd_sub
#print axioms Rnagell.rn_gap_hasV2_two_mul_succ
#print axioms Rnagell.rn_gap_hasV2_of_const_add
#print axioms Rnagell.rn_gap_hasV2_one_add
#print axioms Rnagell.rn_gap_pow_mod_four
#print axioms Rnagell.rn_gap_odd_of_four_dvd
#print axioms Rnagell.rn_gap_lte_odd
#print axioms Rnagell.rn_gap_lte_mod_four
#print axioms Rnagell.rn_gap_lte_even_three
#print axioms Rnagell.rn_gap_residues_91
#print axioms Rnagell.rn_gap_lte_2048
#print axioms Rnagell.rn_gap_lte_2048_uniform
#print axioms Rnagell.rn_gap_h_poly
#print axioms Rnagell.rn_gap_cancel_delta
#print axioms Rnagell.rn_gap_residues_8283
#print axioms Rnagell.rn_gap_layer_low
#print axioms Rnagell.rn_gap_layer_high
#print axioms Rnagell.rn_gap_lte_pow_diff
#print axioms Rnagell.rn_gap_s_mod
#print axioms Rnagell.rn_gap_t_mod
#print axioms Rnagell.rn_gap_s_mod_congr
#print axioms Rnagell.rn_gap_t_mod_congr
#print axioms Rnagell.rn_gap_hasV2_of_mod
#print axioms Rnagell.rn_gap_hasV2_of_mod_t
#print axioms Rnagell.rn_gap_norm_form_bridge
#print axioms Rnagell.rn_gap_mid_8205_val
#print axioms Rnagell.rn_gap_mid_8205_norm
#print axioms Rnagell.rn_gap_mid_10253_val
#print axioms Rnagell.rn_gap_mid_10253_norm
#print axioms Rnagell.rn_gap_mid_12301_val
#print axioms Rnagell.rn_gap_mid_12301_norm
#print axioms Rnagell.rn_gap_mid_14349_val
#print axioms Rnagell.rn_gap_mid_14349_norm
#print axioms Rnagell.rn_gap_mid_16397_val
#print axioms Rnagell.rn_gap_mid_16397_norm
#print axioms Rnagell.rn_gap_mid_18445_val
#print axioms Rnagell.rn_gap_mid_18445_norm
#print axioms Rnagell.rn_gap_mid_20493_val
#print axioms Rnagell.rn_gap_mid_20493_norm
#print axioms Rnagell.rn_gap_mid_22541_val
#print axioms Rnagell.rn_gap_mid_22541_norm
#print axioms Rnagell.rn_gap_mid_24589_val
#print axioms Rnagell.rn_gap_mid_24589_norm
#print axioms Rnagell.rn_gap_mid_26637_val
#print axioms Rnagell.rn_gap_mid_26637_norm
#print axioms Rnagell.rn_gap_mid_28685_val
#print axioms Rnagell.rn_gap_mid_28685_norm
#print axioms Rnagell.rn_gap_mid_30733_val
#print axioms Rnagell.rn_gap_mid_30733_norm
#print axioms Rnagell.rn_gap_mid_32781_val
#print axioms Rnagell.rn_gap_mid_32781_norm

-- berndt_pilot13 (42 decls)
#print axioms BerndtPilot13.W_eq_two_gamma_one_add_three_gamma_five
#print axioms BerndtPilot13.gamma_ten_one_3mod8_w
#print axioms BerndtPilot13.gamma_ten_one_3mod8_uncond
#print axioms BerndtPilot13.EBlockB10K1_3mod8_uncond
#print axioms BerndtPilot13.EBlockB10K1_unconditional
#print axioms BerndtPilot13.gamma_ten_one_unconditional
#print axioms BerndtPilot13.gamma_ten_two_3mod8
#print axioms BerndtPilot13.gamma_ten_two_7mod8
#print axioms BerndtPilot13.gamma_ten_two_unconditional
#print axioms BerndtPilot13.gamma_ten_three_unconditional
#print axioms BerndtPilot13.gamma_ten_four_unconditional
#print axioms BerndtPilot13.gamma_ten_five_unconditional
#print axioms BerndtPilot13.gamma_five_one_unconditional
#print axioms BerndtPilot13.gamma_five_two_unconditional
#print axioms BerndtPilot13.EB5_one_unconditional
#print axioms BerndtPilot13.EB5_two_unconditional
#print axioms BerndtPilot13.EB10_three_unconditional
#print axioms BerndtPilot13.EblockB1_b5_unconditional
#print axioms BerndtPilot13.eblockB1_b10_three_conjunct
#print axioms BerndtPilot13.EblockB1_b10_unconditional
#print axioms BerndtPilot13.EblockB1_b8_unconditional
#print axioms BerndtPilot13.EBAssembly_unconditional
#print axioms BerndtPilot13.eb5one_unconditional
#print axioms BerndtPilot13.eb5two_unconditional
#print axioms BerndtPilot13.eb8one_unconditional
#print axioms BerndtPilot13.eb8three_unconditional
#print axioms BerndtPilot13.eb10one_unconditional
#print axioms BerndtPilot13.eb10three_unconditional
#print axioms BerndtPilot13.main_goals_unconditional
#print axioms BerndtPilot13.gamma_set_b10_unconditional
#print axioms BerndtPilot13.delta_ten_profile_unconditional
#print axioms BerndtPilot13.th1_delta_goal_3mod8_unconditional
#print axioms BerndtPilot13.th2_delta_goal_3mod8_unconditional
#print axioms BerndtPilot13.th1_delta_goal_7mod8_unconditional
#print axioms BerndtPilot13.th2_delta_goal_7mod8_unconditional
#print axioms BerndtPilot13.th3_delta_goal_unconditional
#print axioms BerndtPilot13.gamma_set_b10_fortythree
#print axioms BerndtPilot13.gamma_set_b10_seventyone
#print axioms BerndtPilot13.EBAssembly_fortythree
#print axioms BerndtPilot13.main_goals_seventyone
#print axioms BerndtPilot13.EBlockB10K1_eleven_uncond
#print axioms BerndtPilot13.EBAssembly_eleven

-- zsigmondy_bang11 (29 decls)
#print axioms ZsigmondyBang11.intCast_eval_cyclotomic₂_real
#print axioms ZsigmondyBang11.sub_pow_totient_lt_eval_cyclotomic₂_real
#print axioms ZsigmondyBang11.sub_pow_totient_le_eval_cyclotomic₂_real
#print axioms ZsigmondyBang11.eval_cyclotomic₂_lt_add_pow_totient_real
#print axioms ZsigmondyBang11.eval_cyclotomic₂_le_add_pow_totient_real
#print axioms ZsigmondyBang11.eval_cyclotomic₂_pos_real
#print axioms ZsigmondyBang11.sub_pow_totient_lt_eval_cyclotomic₂_int
#print axioms ZsigmondyBang11.sub_pow_totient_le_eval_cyclotomic₂_int
#print axioms ZsigmondyBang11.eval_cyclotomic₂_pos_int
#print axioms ZsigmondyBang11.eval_cyclotomic₂_lt_add_pow_totient_int
#print axioms ZsigmondyBang11.eval_cyclotomic₂_le_add_pow_totient_int
#print axioms ZsigmondyBang11.one_lt_eval_cyclotomic₂_int
#print axioms ZsigmondyBang11.ne_one_eval_cyclotomic₂_int
#print axioms ZsigmondyBang11.two_le_eval_cyclotomic₂_int
#print axioms ZsigmondyBang11.two_pow_totient_le_eval_cyclotomic₂_int
#print axioms ZsigmondyBang11.demo_pos_six
#print axioms ZsigmondyBang11.demo_pos_real_six
#print axioms ZsigmondyBang11.demo_one_lt_five
#print axioms ZsigmondyBang11.demo_ne_one_six
#print axioms ZsigmondyBang11.demo_two_le_eight
#print axioms ZsigmondyBang11.demo_lower_lt_three_two
#print axioms ZsigmondyBang11.demo_lower_le_six_three_one
#print axioms ZsigmondyBang11.demo_upper_lt_six_three_one
#print axioms ZsigmondyBang11.demo_upper_le_twelve_three_two
#print axioms ZsigmondyBang11.demo_lower_lt_real_five
#print axioms ZsigmondyBang11.demo_two_pow_le_five_three_one
#print axioms ZsigmondyBang11.demo_sandwich_twelve
#print axioms ZsigmondyBang11.demo_value_three_two
#print axioms ZsigmondyBang11.demo_value_twelve_three_two

-- n91_final (23 decls)
#print axioms N91Final.gamma_ten_one_3mod8_uncond
#print axioms N91Final.gamma_ten_one_7mod8_uncond
#print axioms N91Final.gamma_ten_one_uncond
#print axioms N91Final.gamma_ten_two_3mod8
#print axioms N91Final.gamma_ten_two_7mod8
#print axioms N91Final.gamma_ten_two_uncond
#print axioms N91Final.gamma_five_one_uncond
#print axioms N91Final.gamma_five_two_uncond
#print axioms N91Final.gamma_set_b10_3mod8_uncond
#print axioms N91Final.gamma_set_b10_7mod8_uncond
#print axioms N91Final.gamma_set_b10_all
#print axioms N91Final.gamma_set_b10_th1_3mod8_uncond
#print axioms N91Final.gamma_set_b10_th2_3mod8_uncond
#print axioms N91Final.gamma_set_b10_th1_7mod8_uncond
#print axioms N91Final.gamma_set_b10_th2_7mod8_uncond
#print axioms N91Final.gamma_eight_one_uncond
#print axioms N91Final.gamma_set_b8_3mod8_uncond
#print axioms N91Final.gamma_set_b8_7mod8_uncond
#print axioms N91Final.gamma_set_b8_all
#print axioms N91Final.gamma_set_b10_sixtyseven_uncond
#print axioms N91Final.gamma_set_b10_nineteen_uncond
#print axioms N91Final.gamma_set_b10_seven_uncond
#print axioms N91Final.gamma_set_b8_eightythree_uncond
