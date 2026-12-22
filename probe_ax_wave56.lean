import legendre_transform
import wavelet_transform

-- ============================================================
-- probe_ax_wave56.lean — kernel-сертификат волны 56 (12.09.2026).
-- Печатает аксиомы, от которых зависят ключевые теоремы новых файлов
-- legendre_transform.lean и wavelet_transform.lean.
-- Ожидание: только [propext, Classical.choice, Quot.sound] (ничего лишнего).
-- Служебный probe: теорем не содержит, вне реестра.
-- ============================================================

#print axioms LegendreTransform.ltransform_sq_half
#print axioms LegendreTransform.fenchel_young
#print axioms LegendreTransform.ltransformOn_young
#print axioms LegendreTransform.dltransform_zero

#print axioms WaveletTransform.energy_haarStep
#print axioms WaveletTransform.energy_haarPyramid
#print axioms WaveletTransform.altSum_eq_pairDiffSum_of_even
#print axioms WaveletTransform.integral_phi_mul_psi
