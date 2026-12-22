import legendre_transform
import legendre_extra
import wavelet_transform
import wavelet_cwt

-- ============================================================
-- probe_ax_wave57.lean — kernel-сертификат волны 57 (12.09.2026).
-- Печатает аксиомы ключевых теорем новых файлов
-- legendre_extra.lean и wavelet_cwt.lean.
-- Ожидание: только [propext, Classical.choice, Quot.sound] (ничего лишнего).
-- Служебный probe: теорем не содержит, вне реестра.
-- ============================================================

#print axioms LegendreExtra.ltransformOn_neg_log
#print axioms LegendreExtra.ltransform_relu
#print axioms LegendreExtra.ltransform_sq_half_involution

#print axioms WaveletCWT.cwt_translate
#print axioms WaveletCWT.cwt_dilate
#print axioms WaveletCWT.cwt_psi_shift_half
#print axioms WaveletCWT.integral_psi10_sq
#print axioms WaveletCWT.cwt_psi_shift_scale
