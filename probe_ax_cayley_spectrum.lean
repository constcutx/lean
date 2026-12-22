-- probe_ax_cayley_spectrum.lean — kernel-сертификат CAYLEY-LEAN (§70 + §69, агент A5).
-- Проверяет, что ключевые теоремы cayley_spectrum.lean зависят ТОЛЬКО от
-- [propext, Classical.choice, Quot.sound] — без sorry/axiom/admit/unsafe/native_decide.
import cayley_spectrum

-- §70: спектр абелева графа Кэли = DFT индикатора (A·v_j = λ_j•v_j; λ_j = (𝓕1_S)(−j))
#print axioms CayleySpectrum.charFun_add
#print axioms CayleySpectrum.adjOp_charFun
#print axioms CayleySpectrum.adjOp_charFun_eigen
#print axioms CayleySpectrum.connSum_zero
#print axioms CayleySpectrum.sum_univ_ite
#print axioms CayleySpectrum.connSum_eq_dft
#print axioms CayleySpectrum.spectrum_eq_dft
-- §4: сопряжение / симметрия / 2Re-форма / точная форма пары
#print axioms CayleySpectrum.conj_stdAddChar
#print axioms CayleySpectrum.connSum_conj
#print axioms CayleySpectrum.connSum_image_neg
#print axioms CayleySpectrum.connSum_neg_eq
#print axioms CayleySpectrum.connSum_symm
#print axioms CayleySpectrum.connSum_conj_eq_of_symm
#print axioms CayleySpectrum.connSum_real_of_symm
#print axioms CayleySpectrum.connSum_union
#print axioms CayleySpectrum.connSum_symmetrize
#print axioms CayleySpectrum.connSum_pair_mul
-- §5: витрина n = 17 (S = {10,10⁻¹}, T = {5,7,10,12})
#print axioms CayleySpectrum.S17_ten_inv
#print axioms CayleySpectrum.T17_eq
#print axioms CayleySpectrum.T17_eigen
#print axioms CayleySpectrum.T17_dft
#print axioms CayleySpectrum.T17_real
#print axioms CayleySpectrum.T17_eq_two_re
#print axioms CayleySpectrum.S17_normSq
-- §6: витрина p = 31 — НЕ Рамануджан (точное λ_5 и нарушение 2√3)
#print axioms CayleySpectrum.qr_ten
#print axioms CayleySpectrum.exp_pair_15_16
#print axioms CayleySpectrum.exp_pair_19_12
#print axioms CayleySpectrum.connSum_T31_five
#print axioms CayleySpectrum.lam31_5
#print axioms CayleySpectrum.lam31_5_norm
#print axioms CayleySpectrum.not_ramanujan_31
#print axioms CayleySpectrum.p31_showcase
