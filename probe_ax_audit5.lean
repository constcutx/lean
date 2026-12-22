-- ============================================================
-- probe_ax_audit5.lean — kernel-сертификат AUDIT-5 (wave-5 fresh files, 14.09.2026).
-- Импорт: k3p_kd (K3pKD), berndt_pilot5 (BerndtPilot5), zsigmondy_bang3
-- (ZsigmondyBang3), realq_l2 (RealqL2). 25 ключевых деклараций.
-- Ожидаемые зависимости ядра: подмножество [propext, Classical.choice, Quot.sound].
-- Служебный файл, вне реестра теорем.
-- ============================================================
import k3p_kd
import berndt_pilot5
import zsigmondy_bang3
import realq_l2

-- --- k3p_kd (K3pKD): заземление KD-базы, формы разложений, span'ы (6) ---
#print axioms K3pKD.ground_ringOfIntegers_closed
#print axioms K3pKD.ground_split_closed
#print axioms K3pKD.split_ideal_form_closed
#print axioms K3pKD.inert_ideal_form_closed
#print axioms K3pKD.PramTwoKD_span
#print axioms K3pKD.finrank_ringOfIntegers

-- --- berndt_pilot5 (BerndtPilot5): лифты (B3), тривиальный ψ₀, ψ₅^{(10)} (6) ---
#print axioms BerndtPilot5.BchiPsi8_zero_eq
#print axioms BerndtPilot5.BchiPsi10_zero_eq
#print axioms BerndtPilot5.BchiPsi10_five_eq
#print axioms BerndtPilot5.BchiPsi8_zero_seven
#print axioms BerndtPilot5.BchiPsi10_zero_nineteen
#print axioms BerndtPilot5.BchiPsi10_five_sixtyseven

-- --- zsigmondy_bang3 (ZsigmondyBang3): LTE-связки, n = p^k (7) ---
#print axioms ZsigmondyBang3.padicValNat_pow_prime_pow_sub_one
#print axioms ZsigmondyBang3.padicValNat_geom_sum_eq_one
#print axioms ZsigmondyBang3.orderOf_eq_prime_pow_of_dvd_geom_sum
#print axioms ZsigmondyBang3.exists_primitivePrimeDivisor_prime_pow
#print axioms ZsigmondyBang3.bang_prime_pow
#print axioms ZsigmondyBang3.exists_primitivePrimeDivisor_of_prime_pow
#print axioms ZsigmondyBang3.witness_two_twentyfive_601

-- --- realq_l2 (RealqL2): L(1,χ₅) пилот, лог-синусное тождество, витрины (6) ---
#print axioms RealqL2.chi5_eq_chi_p_re
#print axioms RealqL2.chi_p_neg_one_of_mod_four_one
#print axioms RealqL2.logSineSum5_eq
#print axioms RealqL2.logSineValue5_eq
#print axioms RealqL2.realqLGoal5_of_logSineBridge
#print axioms RealqL2.logSineValue5_bounds
