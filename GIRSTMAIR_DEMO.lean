import Mathlib
import x_alt_convolve
import x_alt_class_number
import witness_hminus
import x_alt_master
import witness_numerator
import witness_more
import witness_half

/-!
# GIRSTMAIR_DEMO.lean — «витрина»: X_{T/2} = −(b+1)·h(−p)   (волна 7, res-θ1)

Демонстрационный файл (для рецензента/читателя): никакой новой математики —
все утверждения уже доказаны в x_alt_convolve.lean (общая теорема),
witness_hminus.lean (цифры периодов, h₋), witness_p7.lean / witness_p19.lean
(числа классов), x_alt_class_number.lean (сборка). Здесь те же результаты
выставлены под короткими читаемыми именами + прямые числовые проверки сумм цифр.

## Формулировка (K. Girstmair, «popular» class number formula)

Пусть p — простое, p ≥ 7, p ≡ 3 (mod 4), и b — первообразный корень по модулю p
(частный случай b = 10 — десятичная запись). Разложение 1/p = 0.(d_0 d_1 … d_{T−1})
периодично с T = p − 1. Знакопеременная сумма цифр полного периода

    X_{T/2} := Σ_{i=0}^{T−1} d_i·(−1)^i = −(b+1)·h(−p),

где h(−p) — число классов мнимого квадратичного поля ℚ(√−p).
В исходной нотации Girstmair индексация с единицы (d_i = x_{i+1}) и знак
противоположный: (x_2 + x_4 + …) − (x_1 + x_3 + …) = (g+1)·h(−p) —
см. ath/docs/LITERATURE_CONNECTIONS.md §1 (сверка обозначений).

## Статус формализации

  • ОБЩИЙ случай (любые p, b с условиями выше) — структурный, в терминах суммы
    Дирихле h₋(p) := −(1/p)·Σ_{a=0}^{p−1} (a/p)·a. По формуле Дирихле h₋(p) = h(−p);
    формальное равенство h₋(p) = classNumber ℚ(√−p) в Lean не доказано — для
    p = 7, 19 обе стороны вычислены независимо (см. gd_hminus_eq_classNumber7/19):
      gd_general  ≙  XAltConvolve.xac_main.
  • p = 7 и p = 19 (b = 10) — БЕЗУСЛОВНО, вплоть до настоящего числа классов:
      gd_main7  ≙  XAltClassNumber.xcn_X7,   gd_main19  ≙  XAltClassNumber.xcn_X19,
    где classNumber K7 = classNumber K19 = 1 доказаны границей Минковского
    (witness_p7.lean / witness_p19.lean).

## Атрибуция

K. Girstmair, «A "popular" class number formula», Amer. Math. Monthly
101 (1994), no. 10, 997–1001. Наша работа — независимое переоткрытие и первая
формализация в Lean; подробности: ath/docs/LITERATURE_CONNECTIONS.md.

## Как собрано (каскад источников; все rc = 0, без sorry)

  1. 13z / длинное деление (conv_s3_real.lean, ConvS3Real.r3_main):
     цифра d_i = ⌊b·r_i/p⌋, r_{i+1} ≡ b·r_i (mod p)  ⇒  X = E,
     E := Σ_{x=1}^{p−1} (x/p)·⌊b·x/p⌋.
  2. Свёртка X = E + Эйзенштейн–Лерх (conv_s4.lean, ConvS4.s4_main_of_order):
     p·E = (b+1)·S,  S := Σ_{a=0}^{p−1} (a/p)·a.
  3. Делимость p ∣ S(p) (x_alt_hminus.lean, XAltHminus.a1_hminus_int)
     ⇒ ОБЩАЯ ТЕОРЕМА X = −(b+1)·h₋(p) (x_alt_convolve.lean: xac_convolve_sum,
     xac_main).
  4. Численные свидетели (witness_hminus.lean): цифры wh_d7 (142857, T = 6),
     wh_d19 (052631578947368421, T = 18); X = −(10+1)·h₋(p); h₋(7) = h₋(19) = 1.
  5. Числа классов (witness_p7.lean / witness_p19.lean):
     K7 = ℚ[X]/(X²−X+2) ≅ ℚ(√−7),  K19 = ℚ[X]/(X²−X+5) ≅ ℚ(√−19),
     classNumber K7 = classNumber K19 = 1 — безусловно (граница Минковского).
  6. Сборка (x_alt_class_number.lean): xcn_X7, xcn_X19 — знакопеременная сумма
     цифр периода = −(10+1)·classNumber.
  7. Числители (x_alt_numerator.lean, волна B5): X_{T/2}(n/P) = (n/p)·X_{T/2}(1/P);
     СШИВКА с п.3 — МАСТЕР-ТЕОРЕМА X_{T/2}(n/P) = −(n/p)·(b+1)·h₋(p)
     (x_alt_master.lean: XAltMaster.xam_master); численная витрина n/7:
     witness_numerator.lean (wn_master7).
  8. Другие базы/режимы: b = 2 (p = 11), b = 3 (p = 43) — classNumber K11 = K43 = 1
     безусловно (witness_more.lean: Minkowski + Kummer–Dedekind); k = 2
     (полурептенд p ≡ 5 (mod 8), b = 10): X = (b+1)·Re B₁,ψ₄ (witness_half.lean).

## Свежие витрины (08.09)

Добавлены (все — псевдонимы уже доказанного, rc = 0, без sorry):

  • gd_xam_master — МАСТЕР-ТЕОРЕМА для любого числителя 1 ≤ n < p:
        X_{T/2}(n/P) = −(n/p)·(b+1)·h₋(p)          (alias XAltMaster.xam_master);
  • gd_legendre7 — «символ Лежандра из цифр»: ∀ n ∈ 1..6 знакопеременная сумма
        цифр периода дроби n/7 равна −(n/7)·11    (alias wn_master7);
  • gd_cn11, gd_cn43 — classNumber K11 = 1 (b = 2), classNumber K43 = 1 (b = 3),
        плюс X-витрины gd_x11 = −(2+1)·h, gd_x43 = −(3+1)·h (alias wm_*);
  • gd_half13, gd_half_vis — k = 2-свидетель (p = 13, b = 10): период 0.(076923),
        X = 0−7+6−9+2−3 = −11 = (b+1)·Re B₁,ψ₄ = 11·(−1) (alias whf_X13/whf_ReB13).

Ниже — «витрина»: переформулировки под читаемыми именами (namespace GirstmairDemo)
плюс числовые проверки сумм цифр (значения X = −11 сверены python'ом
с выписанными периодами: 1−4+2−8+5−7 = −11; 0−5+2−6+3−1+5−7+8−9+4−7+3−6+8−4+2−1 = −11).
-/

noncomputable section

open scoped BigOperators

namespace GirstmairDemo

-- ============================================================
-- 1. ЦИФРЫ И ЗНАКИ (берём из WitnessHminus: wh_d7, wh_d19, wh_sgn)
-- ============================================================

/-- Период 1/7 = 0.(142857): знакопеременная сумма 1−4+2−8+5−7 = −11.
Цепочка «как в теореме»: wh_main7 (X = −(10+1)·h₋(7)) → wh_hminus7 (h₋(7) = 1). -/
theorem gd_X7_digits :
    (∑ i ∈ Finset.range 6, (WitnessHminus.wh_d7 i : ℤ) * (WitnessHminus.wh_sgn i)) = -11 := by
  rw [WitnessHminus.wh_main7, WitnessHminus.wh_hminus7]
  norm_num

/-- Период 1/19 = 0.(052631578947368421): знакопеременная сумма
0−5+2−6+3−1+5−7+8−9+4−7+3−6+8−4+2−1 = −11 (знаки и сумма проверены python'ом). -/
theorem gd_X19_digits :
    (∑ i ∈ Finset.range 18, (WitnessHminus.wh_d19 i : ℤ) * (WitnessHminus.wh_sgn i)) = -11 := by
  rw [WitnessHminus.wh_main19, WitnessHminus.wh_hminus19]
  norm_num

/-- Короткое имя той же проверки (gd_X7 = gd_X7_digits). -/
theorem gd_X7 :
    (∑ i ∈ Finset.range 6, (WitnessHminus.wh_d7 i : ℤ) * (WitnessHminus.wh_sgn i)) = -11 :=
  gd_X7_digits

/-- Короткое имя той же проверки (gd_X19 = gd_X19_digits). -/
theorem gd_X19 :
    (∑ i ∈ Finset.range 18, (WitnessHminus.wh_d19 i : ℤ) * (WitnessHminus.wh_sgn i)) = -11 :=
  gd_X19_digits

-- ============================================================
-- 2. СТЫКОВКА МИРОВ: h₋(p) = classNumber ℚ(√−p) — численно для p = 7, 19
-- ============================================================

/-- h₋(7) = classNumber K7 = 1: обе стороны доказаны независимо
(wh_hminus7 — через сумму Дирихле; witness7_classNumber_one — границей Минковского). -/
theorem gd_hminus_eq_classNumber7 :
    WitnessHminus.wh_hminus 7 = (NumberField.classNumber (WitnessP7.K7) : ℤ) := by
  rw [WitnessHminus.wh_hminus7, WitnessP7.witness7_classNumber_one]
  norm_num

/-- h₋(19) = classNumber K19 = 1 (аналогично; K19 = ℚ[X]/(X²−X+5) ≅ ℚ(√−19)). -/
theorem gd_hminus_eq_classNumber19 :
    WitnessHminus.wh_hminus 19 = (NumberField.classNumber (WitnessP19.K19) : ℤ) := by
  rw [WitnessHminus.wh_hminus19, WitnessP19.witness19_classNumber_one]
  norm_num

-- ============================================================
-- 3. ГЛАВНЫЕ ЧИСЛЕННЫЕ ТЕОРЕМЫ (classNumber-форма) — псевдонимы xcn_X7 / xcn_X19
-- ============================================================

/-- p = 7, b = 10: X = 1−4+2−8+5−7 = −(10+1)·classNumber K7 = −11.
K7 = ℚ[X]/(X²−X+2) ≅ ℚ(√−7); classNumber K7 = 1 — безусловно (Минковский). -/
theorem gd_main7 :
    (∑ i ∈ Finset.range 6, (WitnessHminus.wh_d7 i : ℤ) * (WitnessHminus.wh_sgn i)) =
      -((10 + 1 : ℕ) : ℤ) * (NumberField.classNumber (WitnessP7.K7)) := by
  exact XAltClassNumber.xcn_X7

/-- p = 19, b = 10: X = 0−5+2−…−2+1 = −(10+1)·classNumber K19 = −11.
K19 = ℚ[X]/(X²−X+5) ≅ ℚ(√−19); classNumber K19 = 1 — безусловно. -/
theorem gd_main19 :
    (∑ i ∈ Finset.range 18, (WitnessHminus.wh_d19 i : ℤ) * (WitnessHminus.wh_sgn i)) =
      -((10 + 1 : ℕ) : ℤ) * (NumberField.classNumber (WitnessP19.K19)) := by
  exact XAltClassNumber.xcn_X19

-- ============================================================
-- 4. ОБЩАЯ ТЕОРЕМА (h₋-форма) — псевдоним XAltConvolve.xac_main
-- ============================================================

/-- Общая теорема Girstmair: p ≥ 7 простое, p ≡ 3 (mod 4), b взаимно просто с p
и первообразный корень по модулю p. Тогда
X = Σ_{i<p−1} (−1)^i·d_i = −(b+1)·h₋(p), где d_i = r3_d p b i — цифры полного
периода 1/p при основании b (вычисляются делением в столбик), а
h₋(p) = −(1/p)·Σ_{a=0}^{p−1} (a/p)·a — сумма Дирихле (= h(−p) при p ≡ 3 (mod 4);
численную стыковку с classNumber для p = 7, 19 см. в gd_hminus_eq_classNumber7/19). -/
theorem gd_general (p b : ℕ) [Fact p.Prime] (hp7 : 7 ≤ p) (hp4 : p % 4 = 3)
    (hcop : Nat.Coprime b p) (hord : orderOf (b : ZMod p) = p - 1) :
    ConvS3Real.s3_X p (ConvS3Real.r3_d p b) = -((b : ℤ) + 1) * XAltHminus.hminus p := by
  exact XAltConvolve.xac_main p b hp7 hp4 hcop hord

-- ============================================================
-- 5. МАСТЕР-ТЕОРЕМА X_{T/2}(n/P) = −(n/p)·(b+1)·h₋(p) — псевдоним XAltMaster.xam_master
-- ============================================================

/-- МАСТЕР-ТЕОРЕМА (витрина; alias XAltMaster.xam_master): p ≥ 7 простое,
p ≡ 3 (mod 4), b — первообразный корень по модулю p (hord), b ⊥ p (hcop),
и 1 ≤ n < p. Тогда знакопеременная сумма цифр полного периода дроби n/p равна
символу Лежандра (n/p), умноженному на −(b+1)·h₋(p):
    X_{T/2}(n/P) = −(n/p)·(b+1)·h₋(p)
(XAltNumerator.xn_X p b n — сумма по i < p−1 знаков (−1)^i и цифр периода;
h₋(p) — «сумма Дирихле» = h(−p) при p ≡ 3 (mod 4). Доказательство — сшивка
xn_main (X(n) = (n/p)·X(1)) → xam_bridge1 (X(1) = s3_X) → xac_main, см.
x_alt_master.lean.) -/
theorem gd_xam_master (p b n : ℕ) [Fact p.Prime] (hp7 : 7 ≤ p) (hp4 : p % 4 = 3)
    (hcop : Nat.Coprime b p) (hord : orderOf (b : ZMod p) = p - 1)
    (hn1 : 1 ≤ n) (hnp : n < p) :
    XAltNumerator.xn_X p b n
      = -(legendreSym p (n : ℤ)) * ((b : ℤ) + 1) * XAltHminus.hminus p := by
  exact XAltMaster.xam_master p b n hp7 hp4 hcop hord hn1 hnp

-- ============================================================
-- 6. «СИМВОЛ ЛЕЖАНДРА ИЗ ЦИФР» (p = 7, b = 10) — псевдоним WitnessNumerator.wn_master7
-- ============================================================

/-- «Символ Лежандра из цифр» (alias WitnessNumerator.wn_master7): для всех
n = 1..6 знакопеременная сумма цифр периода дроби n/7 равна −(n/7)·11 —
значение X(n/7) читается по числителю n как символ Лежандра (n/7):
квадратичные вычеты {1, 2, 4} дают −11, невычеты {3, 5, 6} дают +11
(11 = b+1 при b = 10; h₋(7) = 1, ср. wn_master7_hminus). Периоды n/7 —
циклические сдвиги 1/7 = 0.(142857), см. witness_numerator.lean. -/
theorem gd_legendre7 : ∀ n ∈ Finset.Icc 1 6,
    WitnessNumerator.wn_Xn n = -(legendreSym 7 (n : ℤ)) * 11 :=
  WitnessNumerator.wn_master7

-- ============================================================
-- 7. ЧИСЛА КЛАССОВ K11 (b = 2) И K43 (b = 3) — витрина WitnessMore
-- ============================================================

/-- classNumber K11 = 1 (alias WitnessMore.wm11_classNumber_one): K11 = ℚ(√−11)
= ℚ[X]/(X²−X+3) — безусловно (Galois-Минковский + Kummer–Dedekind, M K11 < 3;
см. WitnessMore.W11 в witness_more.lean). -/
theorem gd_cn11 : NumberField.classNumber (WitnessMore.W11.K11) = 1 :=
  WitnessMore.wm11_classNumber_one

/-- classNumber K43 = 1 (alias WitnessMore.wm43_classNumber_one): K43 = ℚ(√−43)
= ℚ[X]/(X²−X+11) — безусловно (Galois-Минковский + Kummer–Dedekind, M K43 < 5,
проверка p = 2, 3; см. WitnessMore.W43 в witness_more.lean). -/
theorem gd_cn43 : NumberField.classNumber (WitnessMore.W43.K43) = 1 :=
  WitnessMore.wm43_classNumber_one

/-- p = 11, b = 2 (full-reptend): X_{T/2} = Σ_{i<10} d_i·(−1)^i = −(2+1)·classNumber K11
= −3 (alias WitnessMore.wm_x11; период 1/11 = 0.(0001011101)₂, T = 10). -/
theorem gd_x11 :
    (∑ i ∈ Finset.range 10, (WitnessMore.wm_d11_2 i : ℤ) * (WitnessMore.wm_sgn i)) =
      -(((2 : ℕ) + 1) : ℤ) * (NumberField.classNumber (WitnessMore.W11.K11)) :=
  WitnessMore.wm_x11

/-- p = 43, b = 3 (full-reptend): X_{T/2} = Σ_{i<42} d_i·(−1)^i = −(3+1)·classNumber K43
= −4 (alias WitnessMore.wm_x43; период 1/43 = 0.(000121221202001112...)₃, T = 42). -/
theorem gd_x43 :
    (∑ i ∈ Finset.range 42, (WitnessMore.wm_d43_3 i : ℤ) * (WitnessMore.wm_sgn i)) =
      -(((3 : ℕ) + 1) : ℤ) * (NumberField.classNumber (WitnessMore.W43.K43)) :=
  WitnessMore.wm_x43

-- ============================================================
-- 8. k = 2-СВИДЕТЕЛИ (полурептенд, b = 10): X = (b+1)·Re B₁,ψ₄ — WitnessHalf
-- ============================================================

/-- k = 2, p = 13 (alias WitnessHalf.whf_X13): период 1/13 = 0.(076923),
T = (p−1)/2 = 6; знакопеременная сумма X = 0−7+6−9+2−3 = −11 = (b+1)·Re B₁,ψ₄
при b = 10 (Re B₁,ψ₄ = X/11 = −1; ψ₄ — характер порядка 4 mod p, DFT-3 k = 2).
Прочие свидетели (p = 157, 197, 293, 373, 557): whf_X157 … whf_X557, см.
witness_half.lean. -/
theorem gd_half13 :
    (∑ i ∈ Finset.range 6, (WitnessHalf.whf_d13 i : ℤ) * (WitnessHalf.whf_sgn i)) = -11 :=
  WitnessHalf.whf_X13

/-- Та же витрина в форме «X = 11·(−1)» (alias WitnessHalf.whf_ReB13): множитель
11 = b+1 — это (b+1)·Re B₁,ψ₄, т.е. Re B₁,ψ₄ = −1. -/
theorem gd_half_vis :
    (∑ i ∈ Finset.range 6, (WitnessHalf.whf_d13 i : ℤ) * (WitnessHalf.whf_sgn i)) =
      (11 : ℤ) * -1 :=
  WitnessHalf.whf_ReB13

end GirstmairDemo
