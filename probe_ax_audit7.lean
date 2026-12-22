-- probe_ax_audit7.lean — kernel-certificate probe for AUDIT-7 (wave-7 files).
-- Covers k3p_identity, berndt_pilot8, zsigmondy_bang5, b24_bridges,
--        kaprekar_wieferich_bridge, dedekind_start, kaprekar_lean.
-- Run: python3 ath/research/audit_wave7_probe.py probe_ax_audit7.lean audit_wave7_probe_output.txt
import k3p_identity
import berndt_pilot8
import zsigmondy_bang5
import b24_bridges
import kaprekar_wieferich_bridge
import dedekind_start
import kaprekar_lean

-- K3pIdentity (4)
#print axioms K3pIdentity.coeff_identity_K3p_proved
#print axioms K3pIdentity.coeff_identity_goal_K3p_proved
#print axioms K3pIdentity.next_file_goals_proved
#print axioms K3pIdentity.identity_chi_period_goal_proved

-- BerndtPilot8 (4)
#print axioms BerndtPilot8.th3_delta_goal_of_BerndtTh71_b8
#print axioms BerndtPilot8.th2_delta_goal_7mod8_of_BerndtTh81_b10
#print axioms BerndtPilot8.th2_delta_goal_7mod8_seven_via_Eblock
#print axioms BerndtPilot8.sum11_ten_seven_via_Eblock

-- ZsigmondyBang5 (4)
#print axioms ZsigmondyBang5.padicValNat_pow_prime_pow_add_one
#print axioms ZsigmondyBang5.orderOf_eq_two_mul_prime_pow
#print axioms ZsigmondyBang5.exists_primitivePrimeDivisor_two_mul_prime_pow
#print axioms ZsigmondyBang5.bang_two_mul_prime_pow

-- B24Bridges (3)
#print axioms B24Bridges.BchiPsi_24_eq_neg_classNumber
#print axioms B24Bridges.BchiPsi_24_sixP_seven
#print axioms B24Bridges.BchiPsi_24_sixP_nineteen

-- KaprekarWieferich (3)
#print axioms KaprekarWieferich.modEq_wieferich_iff_zmod
#print axioms KaprekarWieferich.kaprekar_wieferich_bridge
#print axioms KaprekarWieferich.witness_kaprekar_weak_wieferich_142857

-- DedekindStart (3)
#print axioms DedekindStart.dedekindSum_basic
#print axioms DedekindStart.dedekindSum_reciprocity
#print axioms DedekindStart.dedekindSum_half

-- Kaprekar (2)
#print axioms Kaprekar.kaprekar_iff_wieferich
#print axioms Kaprekar.witness_kaprekar_142857
