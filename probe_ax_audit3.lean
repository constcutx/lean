-- ============================================================
-- probe_ax_audit3.lean — сводный kernel-сертификат волны «Публикации+Финал-2»
-- (14.09.2026, утренняя волна; аудит AUDIT-3).
-- #print axioms для 40 ключевых теорем 10 файлов волны:
--   zsigmondy_ab_pilot, berndt_pilot2, freq_pilot, lps_pilot, k6p_final,
--   realq_l, k3p_ground, berndt_pilot3, zsigmondy_bang_pilot, realq_l.
-- Ожидаемые зависимости ядра: подмножество [propext, Classical.choice, Quot.sound].
-- Служебный файл, вне реестра теорем (ср. probe_ax_audit2.lean).
-- ============================================================
import zsigmondy_ab_pilot
import berndt_pilot2
import freq_pilot
import lps_pilot
import k6p_final
import realq_l
import k3p_ground
import berndt_pilot3
import zsigmondy_bang_pilot

-- zsigmondy_ab_pilot (ZsigAB): случай n=2 общей (a,b)-Зигмонди
#print axioms ZsigAB.zsigmondy_n2_iff
#print axioms ZsigAB.zsigmondy_general_goal_n2
#print axioms ZsigAB.no_primitive_two_one_six
#print axioms ZsigAB.witness_2_1_11

-- berndt_pilot2 (BerndtPilot2): Berndt b=8 (q≡7 mod 8), Th3-дельты
#print axioms BerndtPilot2.th3_consequences_of_b8
#print axioms BerndtPilot2.delta_eight_h8
#print axioms BerndtPilot2.th3_consequences_seven
#print axioms BerndtPilot2.th3_consequences_twentythree

-- freq_pilot (FreqPilot): частоты цифр, оконные формулы, мост zcount/ncount
#print axioms FreqPilot.winFreq_eq_sum
#print axioms FreqPilot.posFreq_le
#print axioms FreqPilot.bridge_values_seven
#print axioms FreqPilot.quarterShare_thirteen_ten

-- lps_pilot (LPSPilot): LPS-графы/pq-спектр, Рамануджан 5.13
#print axioms LPSPilot.degree_mulCayley
#print axioms LPSPilot.lps513_ramanujan_of_measured
#print axioms LPSPilot.lps135_ramanujan_4
#print axioms LPSPilot.lps513_showcase

-- k6p_final (K6pFinal): финал K6p — замыкание цели, main theorem, витрины
#print axioms K6pFinal.glueGoalK6p_closed
#print axioms K6pFinal.main_theorem_K6p
#print axioms K6pFinal.main_theorem_K6p_Ssum
#print axioms K6pFinal.classNumber_K6P_seven
#print axioms K6pFinal.classNumber_K6P_eleven
#print axioms K6pFinal.classNumber_K6P_nineteen

-- realq_l (RealqL): q-Lindemann/φ-оценки (pilot)
#print axioms RealqL.phi_norm
#print axioms RealqL.phi_bounds
#print axioms RealqL.plus4_solution_eq_phi_sq

-- k3p_ground (K3pGround): ground-слой K3p (кольцо целых, дискриминант, базис)
#print axioms K3pGround.irreducible_quad_plus
#print axioms K3pGround.f3_irreducible
#print axioms K3pGround.sigmaK3_sq_omega
#print axioms K3pGround.discr_field_of_obasis
#print axioms K3pGround.integral_basis_coord

-- berndt_pilot3 (BerndtPilot3): Berndt b=10 (χ10), Th1/Th2-дельты, q=67
#print axioms BerndtPilot3.delta_ten_one_sixtyseven
#print axioms BerndtPilot3.delta_ten_one_sixtyseven_val
#print axioms BerndtPilot3.delta_ten_th1_seven_thirtyone
#print axioms BerndtPilot3.delta_ten_th2_three_nineteen

-- zsigmondy_bang_pilot (ZsigmondyBang): Bang b=1 — базовая машина + Bang 2/3/4
#print axioms ZsigmondyBang.bang_two
#print axioms ZsigmondyBang.bang_three
#print axioms ZsigmondyBang.bang_four
#print axioms ZsigmondyBang.exists_primitivePrimeDivisor_two_iff
#print axioms ZsigmondyBang.exists_primitivePrimeDivisor_four
#print axioms ZsigmondyBang.no_primitive_two_six
