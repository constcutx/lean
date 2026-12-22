import legendre_transform
import legendre_quadratic
import wavelet_transform
import wavelet_cwt
import wavelet_cwt_phi

-- ============================================================
-- probe_ax_wave58.lean — kernel-сертификат волны 58 (12.09.2026).
-- Печатает аксиомы ключевых теорем новых файлов
-- wavelet_cwt_phi.lean и legendre_quadratic.lean.
-- Ожидание: только [propext, Classical.choice, Quot.sound].
-- Служебный probe: теорем не содержит, вне реестра.
-- ============================================================

#print axioms WaveletCWTPhi.cwt_phi_mid
#print axioms WaveletCWTPhi.cwt_phi_right
#print axioms WaveletCWTPhi.cwt_phi_left
#print axioms WaveletCWTPhi.cwt_phi_sawtooth_of_abs_le_one
#print axioms LegendreQuadratic.ltransform_sq_affine
#print axioms LegendreQuadratic.ltransform_sq_affine_neg_unbounded
#print axioms LegendreQuadratic.ltransform_linear_unbounded
