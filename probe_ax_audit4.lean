-- ============================================================
-- probe_ax_audit4.lean — сводный kernel-сертификат волны 4
-- (14.09.2026; аудит AUDIT-4). #print axioms для 28 ключевых деклараций
-- 5 свежих файлов:
--   k3p_qr, berndt_pilot4, zsigmondy_bang2, k2p_th3, sumpsi_x.
-- Ожидаемые зависимости ядра: подмножество [propext, Classical.choice, Quot.sound].
-- Служебный файл, вне реестра теорем (ср. probe_ax_audit2/audit3).
-- ============================================================
import k3p_qr
import berndt_pilot4
import zsigmondy_bang2
import k2p_th3
import sumpsi_x

-- k3p_qr (K3pQR): K3p — квадратичная резольвента: критерии QR, цели split/inert/ground
#print axioms K3pQR.root_iff_qr
#print axioms K3pQR.split_iff_qr
#print axioms K3pQR.inert_iff_qr
#print axioms K3pQR.goal_split_proved
#print axioms K3pQR.ground_goal_qr_proved

-- berndt_pilot4 (BerndtPilot4): B(χ)ψ = −h(−2p)/−h(−5p): мосты и витрины q=67
#print axioms BerndtPilot4.sum_chi8_eq_zsum
#print axioms BerndtPilot4.sum_chi5_eq_zsum
#print axioms BerndtPilot4.BchiPsi_eight_eq_neg_classNumber
#print axioms BerndtPilot4.BchiPsi_five_eq_neg_classNumber
#print axioms BerndtPilot4.BchiPsi8_sixtyseven
#print axioms BerndtPilot4.BchiPsi5_sixtyseven

-- zsigmondy_bang2 (ZsigmondyBang2): Bang для b=2 (n=2^m), примарные делители, витрины
#print axioms ZsigmondyBang2.exists_primitivePrimeDivisor_pow_two
#print axioms ZsigmondyBang2.bang_pow_two
#print axioms ZsigmondyBang2.bang_prime
#print axioms ZsigmondyBang2.witness_two_thirty_two_65537
#print axioms ZsigmondyBang2.witness_three_five_eleven

-- k2p_th3 (K2pTh3): Th3-профиль ⟺ скаляр (q=31), коцели и витрина q=23
#print axioms K2pTh3.th3_profile_iff_scalar
#print axioms K2pTh3.scalar_iff_gamma_one
#print axioms K2pTh3.delta_sum_four
#print axioms K2pTh3.th3_goal_twentythree_of_scalar
#print axioms K2pTh3.first_consequence_twentythree

-- sumpsi_x (SumPsiX): ΣψX-тождество: телескоп, биекция, мастер, ветви T чётно/нечётно, витрина p=53
#print axioms SumPsiX.spsi_telescope
#print axioms SumPsiX.spsi_phi_inj
#print axioms SumPsiX.spsi_phi_surj
#print axioms SumPsiX.spsi_master
#print axioms SumPsiX.spsi_sumpsi_x_even
#print axioms SumPsiX.spsi_sumpsi_x_odd
#print axioms SumPsiX.Witness.w53_final
