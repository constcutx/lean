-- ============================================================
-- probe_ax_wave60.lean — kernel-сертификат волны 60
-- Часть 1 (Лежандр): legendre_quad_involution — инволюция L(L(q)) = q
-- Часть 2 (Вейвлет): wavelet_2d — 2D-сепарабельный Хаар
-- Служебный файл, вне реестра теорем (ср. probe_ax_wave59.lean).
-- ============================================================
import legendre_quad_involution
import wavelet_2d

-- Лежандр-инволюция (namespace LegendreQuadInv):
#print axioms LegendreQuadInv.ltransform_gQuad
#print axioms LegendreQuadInv.ltransform_involution_gQuad
#print axioms LegendreQuadInv.ltransform_comp_add
#print axioms LegendreQuadInv.lq_via_rules

-- 2D-Хаар (namespace Wavelet2D):
#print axioms Wavelet2D.energy2_haarStepRow
#print axioms Wavelet2D.energy2_haarStep2D
#print axioms Wavelet2D.haarUnstep2D_haarStep2D
#print axioms Wavelet2D.haarStep2D_haarUnstep2D
#print axioms Wavelet2D.energy2_eq_LL_add_LH_add_HL_add_HH
#print axioms Wavelet2D.energy_haarStep2D_four_bands
