-- ============================================================
-- probe_ax_audit2.lean — сводный kernel-сертификат волны 2
-- (13-14.09.2026, ночные волны; аудит AUDIT-2).
-- #print axioms для ключевых теорем 38 файлов волны 2.
-- Ожидаемые зависимости ядра: подмножество [propext, Classical.choice, Quot.sound].
-- Служебный файл, вне реестра теорем (ср. probe_ax_wave_leanify.lean).
-- ============================================================
import nine_sym_class
import rn_gap_step2
import rn_gap_step
import rotate_neg
import rudnick_fq2
import r2_eight
import wieferich_balance
import costas
import cf_vitrs
import pell_class
import k6p_identity
import orbit_companion
import berndt_pilot
import nest
import ec1_witnesses
import rds_ramanujan
import variance_witnesses
import macmillan_more
import misc_verify
import gp_dlog
import folding_61
import pairs_shifts
import octal_gamma_bridge
import k6p_power
import rnagell_lean
import octal_quarter2
import lc_witnesses
import padic_recip
import pairs_quartic
import pairs_16form
import k6p_basis_close
import midy3
import octal_adv2
import orbit_sums
import k6p_kd
import pseudoprime_repunit
import x_invariants
import weiferich_more

-- nine_sym_class (NineSymClass):
#print axioms NineSymClass.single_orbit_not_enough
#print axioms NineSymClass.showcase_good

-- rn_gap_step2 (Rnagell):
#print axioms Rnagell.rn_gap_div_iff_solution
#print axioms Rnagell.rn_gap_no_slack

-- rn_gap_step (Rnagell):
#print axioms Rnagell.rn_gap_root_91
#print axioms Rnagell.rn_gap_mersenne

-- rotate_neg (RotateNeg):
#print axioms RotateNeg.rot_vs_rotNeg_142857
#print axioms RotateNeg.cyc_rotate_modEq

-- rudnick_fq2 (RudnickFq):
#print axioms RudnickFq.meanDigit_periods_eq_zero
#print axioms RudnickFq.repetend_expansion

-- r2_eight (R2Eight):
#print axioms R2Eight.r2_eq_eight_of_unique
#print axioms R2Eight.jacobi_r2_check

-- wieferich_balance (WieferichBalance):
#print axioms WieferichBalance.v23_summary
#print axioms WieferichBalance.wb_spec_49_k1

-- costas (Costas):
#print axioms Costas.debruijn_ferma_classification
#print axioms Costas.small_P_classification

-- cf_vitrs (CfVitrs):
#print axioms CfVitrs.vitrine_chain
#print axioms CfVitrs.conv_det

-- pell_class (PellClass):
#print axioms PellClass.ljunggren_pell
#print axioms PellClass.admissible_k_239

-- k6p_identity (K6pIdentity):
#print axioms K6pIdentity.identity_chi_mul_goal_proved
#print axioms K6pIdentity.identity_chi_period_goal_proved

-- orbit_companion (OrbitCompanion):
#print axioms OrbitCompanion.orbit_index_eq_reptendIndex
#print axioms OrbitCompanion.nonprimitive_three_exception

-- berndt_pilot (BerndtPilot):
#print axioms BerndtPilot.gamma_bridge_eleven
#print axioms BerndtPilot.delta_bridge_nineteen

-- nest (Nest):
#print axioms Nest.legendre_eq_neg_one_of_odd_index
#print axioms Nest.legendre_eq_one_of_even_index

-- ec1_witnesses (Ec1Witnesses):
#print axioms Ec1Witnesses.ec1_plus_unique_small
#print axioms Ec1Witnesses.not_ec1_minus_claim

-- rds_ramanujan (RdsRamanujan):
#print axioms RdsRamanujan.showcase7_bound
#print axioms RdsRamanujan.T7_card

-- variance_witnesses (VarianceWitnesses):
#print axioms VarianceWitnesses.th2S_b3_37_via_class
#print axioms VarianceWitnesses.witnesses_table

-- macmillan_more (MacmillanMore):
#print axioms MacmillanMore.witness_p23_max_gt_hminus
#print axioms MacmillanMore.witness_hminus17_eq_zero

-- misc_verify (MiscVerify):
#print axioms MiscVerify.reach_three_all
#print axioms MiscVerify.collatz5_dr_in_closure

-- gp_dlog (GpDlog):
#print axioms GpDlog.thirty_one_showcase
#print axioms GpDlog.eleven_no_doubling

-- folding_61 (Folding61):
#print axioms Folding61.fold_chain_142857_modEq
#print axioms Folding61.fold_stable_nine

-- pairs_shifts (PairsShifts):
#print axioms PairsShifts.base12_eq_base5
#print axioms PairsShifts.rho_one_7_13

-- octal_gamma_bridge (OctalGammaBridge):
#print axioms OctalGammaBridge.th3_goal_twentythree_via_scalar
#print axioms OctalGammaBridge.th3_consequences_classNumber_of_delta_one

-- k6p_power (K6pPower):
#print axioms K6pPower.local_power_goal_K6p_proved
#print axioms K6pPower.aK_mul_goal_K6p_proved

-- rnagell_lean (Rnagell):
#print axioms Rnagell.rnagell_classification_of_ideal
#print axioms Rnagell.rn_ideal_reduction_proved

-- octal_quarter2 (OctalQuarter2):
#print axioms OctalQuarter2.gamma_eight_two_classNumber
#print axioms OctalQuarter2.gamma_eight_two_values

-- lc_witnesses (LcWitnesses):
#print axioms LcWitnesses.witness_table
#print axioms LcWitnesses.witness_delta_ne_one

-- padic_recip (PadicRecip):
#print axioms PadicRecip.L_eq_rot
#print axioms PadicRecip.shift_action_modEq

-- pairs_quartic (PairsQuartic):
#print axioms PairsQuartic.quartic_eq_neg_one_iff
#print axioms PairsQuartic.quartic_2221_4441

-- pairs_16form (Pairs16Form):
#print axioms Pairs16Form.rep_iff_mod16_nine
#print axioms Pairs16Form.pair_verdict

-- k6p_basis_close (K6pBasisClose):
#print axioms K6pBasisClose.kd_next_file_goals_closed
#print axioms K6pBasisClose.omega_int_sq

-- midy3 (Midy3):
#print axioms Midy3.m3_three_ne_one_iff_seven
#print axioms Midy3.block_3_7

-- octal_adv2 (OctalAdv2):
#print axioms OctalAdv2.delta10_two_eq_neg_one
#print axioms OctalAdv2.gamma10_three_eq_one

-- orbit_sums (OrbitSums):
#print axioms OrbitSums.os_rn_mul_pow_eq_p_sub
#print axioms OrbitSums.OrbitSumsWitness.w13_orb_closed

-- k6p_kd (K6pKD):
#print axioms K6pKD.primesOver_norm_dichotomy
#print axioms K6pKD.ground_split_closed

-- pseudoprime_repunit (PseudoprimeRepunit):
#print axioms PseudoprimeRepunit.dvd_R_iff_2821
#print axioms PseudoprimeRepunit.orderOf_10_zmod_2821_dvd

-- x_invariants (XInvariants):
#print axioms XInvariants.xn_main_restated
#print axioms XInvariants.xkn_reflect_even

-- weiferich_more (WeiferichMore):
#print axioms WeiferichMore.wm_new_pairs_all_nat
#print axioms WeiferichMore.wm_b25p53471161
