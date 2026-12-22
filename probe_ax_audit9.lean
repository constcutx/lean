-- probe_ax_audit9.lean — сводный kernel-certificate probe AUDIT-9 (14.09.2026, вечер)
-- Покрытие волны 9: b24_final (стабильная ревизия AUDIT-8), berndt_pilot10 (кирпич №10),
-- zsigmondy_bang7 (новая ревизия 18:58:52), cyclo_bridge2 (CYCLO-CLOSE), lps2 (LPS-2),
-- realq_l4 (REALQ-L4), k2p_th3_close2 (K2P-52-CHECK), delta_adv3 (DELTA-CLOSE);
-- плюс контрольная пара печатей k3p_final (ревизия не менялась с AUDIT-8).
-- Все декларации должны зависеть только от [propext, Classical.choice, Quot.sound].
-- Run: python3 ath/research/audit_wave9_probe.py probe_ax_audit9.lean audit_wave9_probe_output.txt

import b24_final
import berndt_pilot10
import zsigmondy_bang7
import cyclo_bridge2
import lps2
import realq_l4
import k2p_th3_close2
import delta_adv3

-- ==== K3pFinal (контроль: ревизия 41d2438c27b96bf7 совпадает с AUDIT-8) ====
#print axioms K3pFinal.main_theorem_K3p
#print axioms K3pFinal.classNumber_K3P_seventy_one

-- ==== B24Final (b24_final.lean, sha16 6ca3351c200ff6ad — не менялся с AUDIT-8) ====
#print axioms B24Final.sum_chi12_eq_Ssum
#print axioms B24Final.BchiPsi_12_eq_neg_hMinus3P
#print axioms B24Final.BchiPsi_12_eq_neg_classNumber
#print axioms B24Final.goal_psi12_bridge_proved
#print axioms B24Final.chi_bridge_cast
#print axioms B24Final.quartet_bridges
#print axioms B24Final.BchiPsi_12_seven
#print axioms B24Final.BchiPsi_12_seventy_one

-- ==== BerndtPilot10 (berndt_pilot10.lean — кирпич №10, p = 43/47/59/71) ====
#print axioms BerndtPilot10.EBAssembly_iff_EblockB1
#print axioms BerndtPilot10.main_goals_of_EBAssembly
#print axioms BerndtPilot10.EBlockB8K1_of_EblockB1_b8
#print axioms BerndtPilot10.EB8_one_iff_EBlockB8K1
#print axioms BerndtPilot10.h2_val_fortythree
#print axioms BerndtPilot10.h5_val_fiftynine
#print axioms BerndtPilot10.h5_val_seventyone_cl
#print axioms BerndtPilot10.EblockB1_b5_fortyseven
#print axioms BerndtPilot10.EblockB1_b8_seventyone
#print axioms BerndtPilot10.EblockB1_b10_fiftynine
#print axioms BerndtPilot10.berndt_b10_fortyseven_via_Eblock
#print axioms BerndtPilot10.sum11_ten_fortyseven_via_Eblock
#print axioms BerndtPilot10.delta_ten_seventyone_via_Eblock
#print axioms BerndtPilot10.th3_remainder_fortyseven_via_Eblock
#print axioms BerndtPilot10.EBAssembly_seventyone
#print axioms BerndtPilot10.orderOf_10_fiftynine

-- ==== ZsigmondyBang7 (новая ревизия 943747bf9d9fcbb6) ====
#print axioms ZsigmondyBang7.isHomogeneous_cyclotomic₂
#print axioms ZsigmondyBang7.cyclotomic₂_ne_zero
#print axioms ZsigmondyBang7.eval_cyclotomic₂
#print axioms ZsigmondyBang7.prod_cyclotomic₂_eq_X_pow_sub
#print axioms ZsigmondyBang7.cyclotomic₂_dvd_X_pow_sub
#print axioms ZsigmondyBang7.eval_cyclotomic₂_dvd
#print axioms ZsigmondyBang7.cyclotomic₂_prime
#print axioms ZsigmondyBang7.cyclotomic₂_prime_pow_succ
#print axioms ZsigmondyBang7.cyclotomic₂_five
#print axioms ZsigmondyBang7.cyclotomic₂_six
#print axioms ZsigmondyBang7.demo_prod_ten
#print axioms ZsigmondyBang7.demo_dvd_four

-- ==== CycloBridge2 (cyclo_bridge2.lean — CYCLO-CLOSE, №61) ====
#print axioms CycloBridge.sum_nthRoots_pow
#print axioms CycloBridge.sum_primitiveRoots_pow
#print axioms CycloBridge.sub_inv_mul_Lp
#print axioms CycloBridge.key_mul_C
#print axioms CycloBridge.mulStatement_general
#print axioms CycloBridge.bridge_general
#print axioms CycloBridge.bridge_all
#print axioms CycloBridge.showcase_15

-- ==== LPS2 (lps2.lean — мост PGL(2,13)-инстанциация, X^{5,13} / X^{13,5}) ====
#print axioms LPS2.genPGL_injective
#print axioms LPS2.genSet_inv_mem
#print axioms LPS2.genSet_card
#print axioms LPS2.lps513_cayley_6reg
#print axioms LPS2.lps513_pgl_showcase
#print axioms LPS2.lps135_bound_strict
#print axioms LPS2.lps135_ramanujan_of_measured
#print axioms LPS2.lps135_cayley_14reg
#print axioms LPS2.lps135_pgl_showcase
#print axioms LPS2.lps2_showcase

-- ==== RealqL4 (realq_l4.lean — юниты, регулятор, вычет ζ_{K₅}) ====
#print axioms RealqL4.torsionOrder_K5
#print axioms RealqL4.rank_K5
#print axioms RealqL4.units_eq_pm_phi_zpow
#print axioms RealqL4.closure_phiUnit_sup_torsion_top
#print axioms RealqL4.regulator_K5
#print axioms RealqL4.dedekindZeta_residue_K5
#print axioms RealqL4.REALQ_L3_units_regulator
#print axioms RealqL4.REALQ_L4_residue_window

-- ==== K2pTh3Close2 (k2p_th3_close2.lean — №52 = одна точка EB8 1) ====
#print axioms K2pTh3Close2.eblockB8K1_iff_EB8one
#print axioms K2pTh3Close2.th3_remainder_iff_EB8one
#print axioms K2pTh3Close2.deltaZero_iff_EB8one
#print axioms K2pTh3Close2.gammaOne_iff_EB8one
#print axioms K2pTh3Close2.k2p_52_remainder_forms_iff_EB8one
#print axioms K2pTh3Close2.eblockB8K1_iff_EblockB1_b8
#print axioms K2pTh3Close2.th3_remainder_of_EBAssembly
#print axioms K2pTh3Close2.BerndtTh71_b8_fortyseven
#print axioms K2pTh3Close2.BerndtTh71_b8_seventyone
#print axioms K2pTh3Close2.remainder_seventynine
#print axioms K2pTh3Close2.remainder_hundredthree
#print axioms K2pTh3Close2.th3_remainder_seven_instances

-- ==== DeltaAdv3 (delta_adv3.lean — DELTA-CLOSE, №90/№91) ====
#print axioms DeltaAdv3.h8_profile_iff_delta_zero
#print axioms DeltaAdv3.h8_profile_of_EblockB1_b8
#print axioms DeltaAdv3.eblockB10_iff_gamma_one
#print axioms DeltaAdv3.delta_ten_zero_of_K1
#print axioms DeltaAdv3.delta_ten_zero_th1_of_K1
#print axioms DeltaAdv3.delta_ten_zero_th2_of_K1
#print axioms DeltaAdv3.delta_ten_one_th1_of_K1_K51
#print axioms DeltaAdv3.delta_ten_one_th2_of_K1_K51
#print axioms DeltaAdv3.th1_delta_goal_3mod8_of_K1_K51
#print axioms DeltaAdv3.th2_delta_goal_3mod8_of_K1_K51
#print axioms DeltaAdv3.h8_profile_eleven_via_one_point
#print axioms DeltaAdv3.delta_ten_one_sixtyseven_via_two_points
