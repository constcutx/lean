-- probe_ax_audit8.lean — kernel-certificate probe for AUDIT-8 (wave 8, 14.09.2026):
-- the three fresh / in-flight files of the evening wave, snapshot after AUDIT-7:
--   * k3p_final      (rev 18:32:42, sha16 41d2438c27b96bf7) — 🏆 K3P pipeline finale
--   * berndt_pilot9  (rev 18:30:51, sha16 dd45365a70148bc2) — Berndt brick #9 (E-block instances)
--   * zsigmondy_bang6(rev 18:35:59, sha16 a704773c4305c770) — Bang, component 6 (n = p^k·q)
-- Run: python3 ath/research/audit_wave8_probe.py probe_ax_audit8.lean audit_wave8_probe_output.txt
import k3p_final
import berndt_pilot9
import zsigmondy_bang6

-- K3pFinal (14 = its own in-file #print set)
#print axioms K3pFinal.main_theorem_K3p
#print axioms K3pFinal.main_theorem_K3p_Ssum
#print axioms K3pFinal.glueGoalK3p_closed
#print axioms K3pFinal.gaussTauM_chi3p
#print axioms K3pFinal.chi3pM_inversion
#print axioms K3pFinal.tau_chi12C
#print axioms K3pFinal.tau_chi4
#print axioms K3pFinal.zeta_factor_K3p
#print axioms K3pFinal.special_value_K3p
#print axioms K3pFinal.lfunction_bridge_chi3p
#print axioms K3pFinal.classNumber_K3P_seven
#print axioms K3pFinal.classNumber_K3P_eleven
#print axioms K3pFinal.classNumber_K3P_nineteen
#print axioms K3pFinal.classNumber_K3P_seventy_one

-- BerndtPilot9 (9 = its own in-file #print set)
#print axioms BerndtPilot9.h2_twentythree
#print axioms BerndtPilot9.BchiPsi5_twentythree
#print axioms BerndtPilot9.main_goals_of_Eblock
#print axioms BerndtPilot9.EblockB1_b5_eleven
#print axioms BerndtPilot9.EblockB1_b8_twentythree
#print axioms BerndtPilot9.EblockB1_b10_nineteen
#print axioms BerndtPilot9.berndt_b10_twentythree_via_Eblock
#print axioms BerndtPilot9.sum7_eight_twentythree_via_Eblock
#print axioms BerndtPilot9.delta_ten_twentythree_via_Eblock

-- ZsigmondyBang6 (8 = AUDIT-7 probe coverage; file itself has no #print)
#print axioms ZsigmondyBang6.padicValNat_two_pow_add_one_eq_one
#print axioms ZsigmondyBang6.exists_primitivePrimeDivisor_prime_pow_mul
#print axioms ZsigmondyBang6.bang_prime_pow_mul
#print axioms ZsigmondyBang6.bang_twelve
#print axioms ZsigmondyBang6.bang_fiftysix
#print axioms ZsigmondyBang6.witness_two_twelve_thirteen
#print axioms ZsigmondyBang6.orderOf_two_zmod_thirteen
#print axioms ZsigmondyBang6.modEq_thirteen_twelve
