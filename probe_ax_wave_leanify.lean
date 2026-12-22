-- ============================================================
-- probe_ax_wave_leanify.lean — сводный kernel-сертификат волны LEANIFY
-- (13.09.2026; аудит AUDIT-NOSORRY).
-- #print axioms для ключевых теорем волны (31 файл).
-- Ожидаемые зависимости ядра: подмножество [propext, Classical.choice, Quot.sound].
-- Служебный файл, вне реестра теорем (ср. probe_ax_wave60.lean).
-- ============================================================
import sym13
import k_delta_rule
import k_orbits
import carmichael_periods
import ramanujan_sums2
import ramanujan_dft
import flat_perm
import wieferich_kaprekar
import gauss_period_13
import half_period
import dlog_table
import ramanujan_misc
import rota_music
import wn_f4_structure
import legendre_window
import wn_ensemble
import pairs_criterion
import nth_minimal_bases
import k6p_ground
import k6p_qr
import pell_witnesses
import paley
import cayley_spectrum
import repunit_prime
import fermat_mersenne
import weiferich_witnesses
import ramanujan_sums
import rn_gap_step
import octal_quarter
import macmillan_minmax
import mseq_window

-- sym13 (Sym13):
#print axioms Sym13.pow_half_eq_neg_one_of_nqr
#print axioms Sym13.nqr_chain_digit_complement

-- k_delta_rule (KDelta):
#print axioms KDelta.kd_delta_rule_even
#print axioms KDelta.kd_delta_rule_odd

-- k_orbits (KOrbits):
#print axioms KOrbits.ko_chain_coset_eq_iff
#print axioms KOrbits.ko_mT_eq_neg_one_iff

-- carmichael_periods (CarmichaelPeriods):
#print axioms CarmichaelPeriods.orderOf_10_zmod_561
#print axioms CarmichaelPeriods.isCarmichael_1729

-- ramanujan_sums2 (RamanujanSums2):
#print axioms RamanujanSums2.ramanujanSum_gcd
#print axioms RamanujanSums2.vonSterneck_squarefree

-- ramanujan_dft (RamanujanDFT):
#print axioms RamanujanDFT.dft_cU_eq_sum
#print axioms RamanujanDFT.cU_eq_cR

-- flat_perm (FlatPerm):
#print axioms FlatPerm.flat_imp_aut_eq
#print axioms FlatPerm.no_flat4
#print axioms FlatPerm.flat_all_N3

-- wieferich_kaprekar (WieferichKaprekar):
#print axioms WieferichKaprekar.wieferich_10_487
#print axioms WieferichKaprekar.witness_kaprekar_iff_weak
#print axioms WieferichKaprekar.weakWieferich_iff_zsigLean

-- gauss_period_13 (GaussPeriod13):
#print axioms GaussPeriod13.eta1_sq_eq
#print axioms GaussPeriod13.eta1_eq

-- half_period (HalfPeriod):
#print axioms HalfPeriod.half_period_iff_quadratic
#print axioms HalfPeriod.orderOf_eq_q_iff_of_safe_prime
#print axioms HalfPeriod.counterexample_37_not_half

-- dlog_table (DlogTable):
#print axioms DlogTable.legendreSym_eq_neg_one_pow_dlog
#print axioms DlogTable.dlog_mul

-- ramanujan_misc (RamanujanMisc):
#print axioms RamanujanMisc.six_ninety_one_dvd_bernoulli_twelve_num
#print axioms RamanujanMisc.hasSum_repunit_sq
#print axioms RamanujanMisc.nest_P47

-- rota_music (RotaMusic):
#print axioms RotaMusic.rot_cycle_list
#print axioms RotaMusic.nine_dvd_seven_rot

-- wn_f4_structure (WnF4Structure):
#print axioms WnF4Structure.energy_floor
#print axioms WnF4Structure.flat_of_floor_attained
#print axioms WnF4Structure.zc_flat
#print axioms WnF4Structure.no_flat_16

-- legendre_window (LegendreWindow):
#print axioms LegendreWindow.legendreDFT_norm
#print axioms LegendreWindow.qrDFT_sq

-- wn_ensemble (WnEnsemble):
#print axioms WnEnsemble.ensemble_spectrum_identity
#print axioms WnEnsemble.ensemble_N4

-- pairs_criterion (PairsCriterion):
#print axioms PairsCriterion.sg_pair_iff_criterion_prime_tests
#print axioms PairsCriterion.full_order_iff_half_neg_one_prime_tests

-- nth_minimal_bases (NthMinimalBases):
#print axioms NthMinimalBases.b_min_showcases
#print axioms NthMinimalBases.midy_counterexamples

-- k6p_ground (K6pGround):
#print axioms K6pGround.f6_irreducible
#print axioms K6pGround.finrank_K6P
#print axioms K6pGround.minpoly_omegaK6

-- k6p_qr (K6pQR):
#print axioms K6pQR.split_iff_qr
#print axioms K6pQR.ground_goal_qr_proved

-- pell_witnesses (PellWitnesses):
#print axioms PellWitnesses.ljunggren_239_13
#print axioms PellWitnesses.base_L2_of_pell

-- paley (Paley):
#print axioms Paley.paley_gauss_p7
#print axioms Paley.ramanujan_bound
#print axioms Paley.ramanujan_p7

-- cayley_spectrum (CayleySpectrum):
#print axioms CayleySpectrum.spectrum_eq_dft
#print axioms CayleySpectrum.S17_eigen
#print axioms CayleySpectrum.T17_real

-- repunit_prime (RepunitPrime):
#print axioms RepunitPrime.prime_R19
#print axioms RepunitPrime.orderOf_ten_R23
#print axioms RepunitPrime.prime_R23

-- fermat_mersenne (FermatMersenne):
#print axioms FermatMersenne.F_4_prime
#print axioms FermatMersenne.F_5_not_prime
#print axioms FermatMersenne.orderOf_two_fermat

-- weiferich_witnesses (WeiferichWitnesses):
#print axioms WeiferichWitnesses.ww_1093
#print axioms WeiferichWitnesses.ww_3511

-- ramanujan_sums (RamanujanSums):
#print axioms RamanujanSums.c9_eq_zero_iff
#print axioms RamanujanSums.digitSet_eq_units
#print axioms RamanujanSums.cyclic_seven

-- rn_gap_step (Rnagell):
#print axioms Rnagell.rn_gap_mersenne
#print axioms Rnagell.rn_gap_root_8283

-- octal_quarter (OctalQuarter):
#print axioms OctalQuarter.gamma_half_classNumber
#print axioms OctalQuarter.gamma_ten_five_eq

-- macmillan_minmax (MacMillanMinMax):
#print axioms MacMillanMinMax.min_add_max_eq_zero
#print axioms MacMillanMinMax.witness_p13_minmax

-- mseq_window (MseqWindow):
#print axioms MseqWindow.mseq_spec_eq
#print axioms MseqWindow.m15_spectrum
#print axioms MseqWindow.m31_spectrum
#print axioms MseqWindow.m63_spectrum
