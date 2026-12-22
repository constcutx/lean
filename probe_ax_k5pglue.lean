import glue_m

-- ============================================================
-- probe_ax_k5pglue.lean — kernel-сертификат задачи K5PGLUE (13.09.2026).
-- Печатает аксиомы безусловной формулы Дирихле для χ_{5p} (§11 glue_m.lean)
-- и её кирпичей h_fourier/hL1 (модуль-нейтральные порты W-E5).
-- Ожидание: только [propext, Classical.choice, Quot.sound] (ничего лишнего).
-- Служебный probe: теорем не содержит, вне реестра.
-- ============================================================

#print axioms GlueM.glue_m_formula_chi5p_unconditional
#print axioms GlueM.glueGoalM_closed
#print axioms GlueM.h_fourier_general
#print axioms GlueM.hasSum_l1_general

-- Сигнатура без гипотез h_fourier/hL1 (для сверки): все аргументы явно.
#check @GlueM.glue_m_formula_chi5p_unconditional
