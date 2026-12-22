-- ============================================================
-- probe_ax_audit4_extra.lean — доп. kernel-сертификат AUDIT-4:
-- in-flight файл k3p_kd.lean (K3pKD, создан параллельным агентом K3P
-- 14.09.2026 13:48, во время аудита; sha256[:16] = c9a7d25acc356598).
-- import k3p_kd; 9 ключевых деклараций (§5–§7).
-- Ожидаемые зависимости ядра: подмножество [propext, Classical.choice, Quot.sound].
-- Служебный файл, вне реестра теорем.
-- ============================================================
import k3p_kd

-- k3p_kd (K3pKD): KD-классификация K3p = ℚ(√−3p), замыкания целей заземления
#print axioms K3pKD.ground_ringOfIntegers_closed
#print axioms K3pKD.ground_split_closed
#print axioms K3pKD.ground_ramified_two_closed
#print axioms K3pKD.ground_ramified_three_closed
#print axioms K3pKD.ground_ramified_p_closed
#print axioms K3pKD.split_ideal_form_closed
#print axioms K3pKD.inert_ideal_form_closed
#print axioms K3pKD.root_iff_chi3p
#print axioms K3pKD.primesOver_norm_dichotomy
