-- probe_ax_audit7_extra.lean — additional kernel-certificate prints for AUDIT-7
-- (watches, consequences, reciprocity forms; complements probe_ax_audit7.lean).
-- Run: python3 ath/research/audit_wave7_probe.py probe_ax_audit7_extra.lean audit_wave7_probe_extra_output.txt
import k3p_identity
import berndt_pilot8
import zsigmondy_bang5
import kaprekar_wieferich_bridge
import dedekind_start

-- K3pIdentity (1)
#print axioms K3pIdentity.chi3p_eq_chi6p_mul_chi8

-- BerndtPilot8 (3)
#print axioms BerndtPilot8.th1_delta_goal_3mod8_sixtyseven_via_Eblock
#print axioms BerndtPilot8.th3_consequences_seven_via_Eblock
#print axioms BerndtPilot8.th2_delta_goal_3mod8_nineteen_via_Berndt

-- ZsigmondyBang5 (2)
#print axioms ZsigmondyBang5.bang_six
#print axioms ZsigmondyBang5.witness_two_fifty_twohundredfiftyone

-- KaprekarWieferich (1)
#print axioms KaprekarWieferich.witness_bridge_modeq_zmod_7_10

-- DedekindStart (1)
#print axioms DedekindStart.dedekindSum_reciprocity_nat
