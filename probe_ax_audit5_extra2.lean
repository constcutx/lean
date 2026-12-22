-- ============================================================
-- probe_ax_audit5_extra2.lean — доп. kernel-сертификат AUDIT-5:
-- in-flight файл k2p_th3_close.lean (K2pTh3Close, создан параллельным
-- агентом K2P 14.09 15:56:31 во время аудита; ревизия №1 (860f1f335011b7c3)
-- НЕ компилировалась — ошибка 146:6 (rewrite failed) + sorryAx error-recovery
-- у 8 деклараций; исправленная ревизия №2 (d7998a359bf2ee66, 15:59:33) — rc=0).
-- import k2p_th3_close; 8 ключевых деклараций §2-§5.
-- Ожидаемые зависимости ядра: подмножество [propext, Classical.choice, Quot.sound].
-- Служебный файл, вне реестра теорем.
-- ============================================================
import k2p_th3_close

-- k2p_th3_close (K2pTh3Close): замыкание Th.3 Гирстмайра (b = 8, ветвь 7 mod 8)
#print axioms K2pTh3Close.Bchi_eq_neg_h1
#print axioms K2pTh3Close.eblock_rhs_eq_h1_sub
#print axioms K2pTh3Close.th3_remainder_iff_EBlock
#print axioms K2pTh3Close.th3_profile_of_EBlock
#print axioms K2pTh3Close.gamma_three_of_EBlock
#print axioms K2pTh3Close.first_consequence_of_EBlock
#print axioms K2pTh3Close.eblock_fortyseven
#print axioms K2pTh3Close.th3_profile_fortyseven
