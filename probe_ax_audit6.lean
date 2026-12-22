-- probe_ax_audit6.lean — kernel-certificate probe for AUDIT-6 (wave-6 fresh files, 14.09.2026).
-- Imports the 8 audited wave-6 modules; for ~26 key declarations prints the axiom
-- dependency set via #print axioms. Expected: every set ⊆ [propext, Classical.choice, Quot.sound].
-- Run: python3 ath/research/audit_wave6_probe.py probe_ax_audit6.lean audit_wave6_probe_output.txt
import k3p_power
import realq_l3
import cyclo_bridge
import berndt_pilot6
import berndt_pilot7
import zsigmondy_bang4
import mersenne61
import cq_limit

-- K3pPower (4)
#print axioms K3pPower.local_power_goal_K3p_proved
#print axioms K3pPower.aK3p_two_pow
#print axioms K3pPower.aK3p_p_pow
#print axioms K3pPower.aK_mul_goal_K3p_proved

-- RealqL3 (4)
#print axioms RealqL3.fQ_neg_one_irreducible
#print axioms RealqL3.all_embeddings_real
#print axioms RealqL3.discr_K5
#print axioms RealqL3.classNumber_K5

-- CycloBridge (3)
#print axioms CycloBridge.bridge_iff_mul
#print axioms CycloBridge.bridge_prime
#print axioms CycloBridge.showcase_12

-- BerndtPilot6 (3)
#print axioms BerndtPilot6.Bchi_eq_neg_h1
#print axioms BerndtPilot6.EB4_holds
#print axioms BerndtPilot6.main_goals_of_eblock

-- BerndtPilot7 (3)
#print axioms BerndtPilot7.BchiPsi5_zero_eq
#print axioms BerndtPilot7.BerndtTh71_b8_of_Eblock
#print axioms BerndtPilot7.BerndtTh81_b10_via_Eblock_sixtyseven

-- ZsigmondyBang4 (3)
#print axioms ZsigmondyBang4.exists_primitivePrimeDivisor_mul
#print axioms ZsigmondyBang4.exists_primitivePrimeDivisor_of_prime_pow_or_mul
#print axioms ZsigmondyBang4.bang_thirtyfive

-- Mersenne61 (3)
#print axioms Mersenne61.ll_59
#print axioms Mersenne61.ll_test_61
#print axioms Mersenne61.mersenne61_prime

-- CqLimit (3)
#print axioms CqLimit.sum_ramanujanSum_div_eq_mertensSum
#print axioms CqLimit.sum_ramanujanSum_eq_mertensFun
#print axioms CqLimit.tendsto_zero_iff_mertens
