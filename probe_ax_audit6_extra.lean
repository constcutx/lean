-- probe_ax_audit6_extra.lean — kernel-certificate probe for AUDIT-6 in-flight files.
-- Covers zsigmondy_bang5, berndt_pilot8, k3p_identity, b24_bridges (appeared during audit).
-- Run: python3 ath/research/audit_wave6_probe.py probe_ax_audit6_extra.lean audit_wave6_probe_extra_output.txt
import zsigmondy_bang5
import berndt_pilot8
import k3p_identity
import b24_bridges

-- ZsigmondyBang5 (4)
#print axioms ZsigmondyBang5.padicValNat_pow_prime_pow_add_one
#print axioms ZsigmondyBang5.orderOf_eq_two_mul_prime_pow
#print axioms ZsigmondyBang5.exists_primitivePrimeDivisor_two_mul_prime_pow
#print axioms ZsigmondyBang5.bang_two_mul_prime_pow

-- BerndtPilot8 (4)
#print axioms BerndtPilot8.th3_delta_goal_of_BerndtTh71_b8
#print axioms BerndtPilot8.th2_delta_goal_7mod8_of_BerndtTh81_b10
#print axioms BerndtPilot8.th2_delta_goal_7mod8_seven_via_Eblock
#print axioms BerndtPilot8.sum11_ten_seven_via_Eblock

-- K3pIdentity (3)
#print axioms K3pIdentity.coeff_identity_goal_K3p_proved
#print axioms K3pIdentity.coeff_identity_K3p_proved
#print axioms K3pIdentity.next_file_goals_proved

-- B24Bridges (2)
#print axioms B24Bridges.BchiPsi_24_eq_neg_classNumber
#print axioms B24Bridges.BchiPsi_24_sixP_seven
