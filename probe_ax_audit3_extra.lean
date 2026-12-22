-- ============================================================
-- probe_ax_audit3_extra.lean — доп. kernel-сертификат AUDIT-3:
-- файлы, появившиеся в ходе аудита (параллельные агенты K2P/K3P).
-- import k2p_th3, k3p_qr; 11 ключевых теорем.
-- Ожидаемые зависимости ядра: подмножество [propext, Classical.choice, Quot.sound].
-- Служебный файл, вне реестра теорем.
-- ============================================================
import k2p_th3
import k3p_qr

-- k2p_th3 (K2pTh3): Th3-профиль/скаляр, коцели, витрины q=23
#print axioms K2pTh3.delta_sum_four
#print axioms K2pTh3.th3_goal_twentythree_of_scalar
#print axioms K2pTh3.first_consequence_twentythree
#print axioms K2pTh3.th3_profile_seven
#print axioms K2pTh3.gamma1_thirtyone_via_scalar

-- k3p_qr (K3pQR): квадратичная резольвента K3p, цели split/inert/ramified
#print axioms K3pQR.root_iff_qr
#print axioms K3pQR.split_iff_qr
#print axioms K3pQR.inert_iff_qr
#print axioms K3pQR.goal_split_proved
#print axioms K3pQR.goal_inert_proved
#print axioms K3pQR.ground_goal_qr_proved
