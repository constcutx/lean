-- probe_ax_wave59.lean — kernel-сертификат волны 59 (4 файла: Лежандр + вейвлеты).
-- Проверяет, что ключевые теоремы волны 59 зависят ТОЛЬКО от
-- [propext, Classical.choice, Quot.sound] — без sorry/axiom/admit/unsafe.
-- Часть 1: Лежандр-Моро + Лежандр-Фенхель; часть 2: Хаар-пирамида-инверсия + ψ-тент CWT.
import legendre_transform
import legendre_moreau
import legendre_fenchel
import wavelet_transform
import wavelet_haar_invert
import wavelet_cwt_psi

-- § Лежандр-Моро (Фенхель–Моро, minConv-инф-свёртка, квадратичные)
#print axioms LegendreMoreau.biconj_le
#print axioms LegendreMoreau.ltransform_minConv_sq_eq_add
#print axioms LegendreMoreau.fenchel_young_eq_iff
-- § Лежандр-Фенхель (инф-свёртка infConv, субаддитивность сопряжённой)
#print axioms LegendreFenchel.fenchel_moreau_le
#print axioms LegendreFenchel.biconj_sq_half
#print axioms LegendreFenchel.ltransform_infConv_le
-- § Хаар-пирамида-инверсия (unstepPyramid — обратная к haarPyramid для всех n и списков)
#print axioms WaveletHaarInvert.unstepPyramid_haarPyramid
#print axioms WaveletHaarInvert.haarPyramid_unstepPyramid
#print axioms WaveletHaarInvert.sumL_haarStepList
#print axioms WaveletHaarInvert.altSum_pairDiffList_of_four_mul
-- § ψ-тент CWT (автокорреляция ψ·ψ: 1−3|b| / |b|−1 / 0)
#print axioms WaveletCWTPsi.cwt_psi_mid
#print axioms WaveletCWTPsi.cwt_psi_flank_left
#print axioms WaveletCWTPsi.cwt_psi_tent_mid_abs
#print axioms WaveletCWTPsi.cwt_psi_tent_of_abs_le_one
