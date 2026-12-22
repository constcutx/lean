/-
# legendre_window.lean — Лежандр-окно: ДПФ индикатора QR = гауссова сумма

План LEANIFY, строки 43–44 (агент A4). Новый файл; `flat_windows_more.lean`
НЕ изменяется (аудит — см. `ath/research/legendre_window_report.md`).

## Конвенция и постановка

ДПФ окна `w : ZMod p → ℂ` определяется в «плюсовой» конвенции
`X_k = Σ_a w_a·ζ^{k·a}`, где `ζ = ZMod.stdAddChar (N := p) (1) = exp(2πi/p)`
(значения `stdAddChar` — `Complex.exp`). Для вещественных окон смена знака
экспоненты (`ζ ↦ ζ⁻¹`) не меняет `|X_k|` — ср. M5 (`normSq_conj_spec`) в
`flat_windows_more.lean`; поэтому результат статьи wnw (`|X_k| = √p` для
Лежандр-окна) не зависит от конвенции.

Три окна (все — из плана §43 и статьи wn1 §3.4):

* `legendreWindow p a = χ_p(a) = (a/p)` (три значения `−1, 0, +1`,
  `a = 0..p−1`) — «Лежандр-окно» в смысле данных проекта: `|X_k| = √p`
  (совпадает с `|τ(χ)|`);
* `centredWindow p a = χ_p(a)/2` — центрированный индикатор QR
  (статья wn1, `sec34:thm-qr`): `|X_k| = √p/2`;
* `qrWindow p a = 1` при `χ_p(a) = 1`, иначе `0` — точный индикатор
  ненулевых QR.

## Главные тождества (все — для простого p, `k ≠ 0` в ZMod p)

Пусть `τ = GaussSums.tau p = gaussSum (chi_p p) stdAddChar` (классическая
гауссова сумма). Тогда

* `legendreDFT_spec`:  `X_k = χ(k)·τ` (DFT Лежандр-окна = гауссова сумма);
* `centredDFT_spec`:   `X_k = χ(k)·τ/2`;
* `qrDFT_spec`:        `X_k = (χ(k)·τ − 1)/2`  — классика
  `Σ_{a ∈ QR(p)} ζ^{k·a} = (τ·χ(k) − 1)/2` (постоянная «−1» — вклад
  нулевой частоты `Σ_{a≠0} ζ^{ka} = −1`);
* `qrDFT_zero` (k = 0): `X_0 = (p−1)/2` (число ненулевых квадратов);
* `legendreDFT_zero` (k = 0): `X_0 = Σ_a χ(a) = 0`;
* `qrDFT_sq`:          `(2·X_k + 1)² = χ(−1)·p` (точно, без знаковой ветви);
* `legendreDFT_normSq` / `legendreDFT_norm`: `|X_k|² = p`, `‖X_k‖ = √p`
  — согласование с данными wnw («Лежандр-окно |X_k| = √p»);
* `qrDFT_normSq_chi_one` / `_neg_one` / `_cases` (p ≡ 1 mod 4):
  `|X_k|² = ((√p − 1)/2)²` при `χ(k) = 1` и `((√p + 1)/2)²` при `χ(k) = −1`
  — уточнение: `(√p ± 1)/2` относится к индикатору QR, а `√p` — к χ-окну
  и `√p/2` — к центрированному χ/2.

## Витрина p = 17 (ζ = exp(2πi/17))

* `tau_seventeen`: `τ(χ₁₇) = √17` (знаковая теорема Гаусса, p ≡ 1 mod 4 —
  из `GaussSignTheta2.signGoal_oneModFour`);
* `qrDFT_seventeen_one`: `Σ_{a ∈ QR(17)} ζ^a = (√17 − 1)/2`;
* `qrDFT_seventeen_exp`: то же в явной exp-форме `ζ^a = exp(2πi·a/17)`;
* `qrDFT_seventeen_zero`: `Σ_{a ∈ QR(17)} 1 = 8`;
* `tau_seventeen_eq_qr_sum`: `2·Σ_{a∈QR(17)} ζ^a + 1 = √17`;
* `qrDFT_seventeen_quadratic`: `(2·Σ_{a∈QR(17)} ζ^a + 1)² = 17`
  (точное квадратичное уравнение без знаковой ветви);
* `qrDFT_seventeen_normSq_cases`: `|X_k|² ∈ {((√17−1)/2)², ((√17+1)/2)²}`.

0 sorry / axiom / native_decide / unsafe.
-/

import Mathlib
import analytic_L
import gauss_sums_probe
import gauss_sign_theta2

noncomputable section

open scoped BigOperators

namespace LegendreWindow

-- ============================================================
-- §1. ОПРЕДЕЛЕНИЯ
-- ============================================================

/-- ДПФ окна `w : ZMod p → ℂ` в «плюсовой» конвенции:
`X_k = Σ_{a} w_a·ζ^{k·a}`, где `ζ = ZMod.stdAddChar 1 = exp(2πi/p)`. -/
def windowDFT (p : ℕ) [Fact p.Prime] (w : ZMod p → ℂ) (k : ZMod p) : ℂ :=
  ∑ a : ZMod p, w a * ZMod.stdAddChar (N := p) (k * a)

/-- Лежандр-окно: `w_a = χ_p(a) = (a/p)` (значения `{−1, 0, +1}`). -/
def legendreWindow (p : ℕ) [Fact p.Prime] : ZMod p → ℂ :=
  fun a => AnalyticL.chi_p p a

/-- Центрированный индикатор QR: `w_a = χ_p(a)/2` (статья wn1, sec34:thm-qr). -/
def centredWindow (p : ℕ) [Fact p.Prime] : ZMod p → ℂ :=
  fun a => AnalyticL.chi_p p a / 2

/-- Точный индикатор ненулевых квадратичных вычетов:
`w_a = 1` при `χ_p(a) = 1`, иначе `0`. -/
def qrWindow (p : ℕ) [Fact p.Prime] : ZMod p → ℂ :=
  fun a => if AnalyticL.chi_p p a = 1 then 1 else 0

-- ============================================================
-- §2. БАЗОВЫЕ ЛЕММЫ О χ_p И ИНДИКАТОРЕ QR
-- ============================================================

/-- `χ_p(0) = 0`. -/
lemma chi_p_zero (p : ℕ) [Fact p.Prime] : AnalyticL.chi_p p 0 = 0 := by
  simp [AnalyticL.chi_p_apply]

/-- На ненулевом аргументе `χ_p` принимает значение `±1`. -/
lemma chi_p_dichotomy (p : ℕ) [Fact p.Prime] {k : ZMod p} (hk : k ≠ 0) :
    AnalyticL.chi_p p k = 1 ∨ AnalyticL.chi_p p k = -1 := by
  rcases quadraticChar_dichotomy (F := ZMod p) hk with h | h
  · left
    rw [AnalyticL.chi_p_apply, h]
    norm_num
  · right
    rw [AnalyticL.chi_p_apply, h]
    norm_num

/-- `χ_p(k)² = 1` при `k ≠ 0`. -/
lemma chi_p_sq_eq_one (p : ℕ) [Fact p.Prime] {k : ZMod p} (hk : k ≠ 0) :
    AnalyticL.chi_p p k ^ 2 = 1 := by
  rcases chi_p_dichotomy p hk with h | h <;> rw [h] <;> norm_num

/-- `Σ_a χ_p(a) = 0` (ортогональность нетривиального характера) при `p ≠ 2`. -/
lemma sum_chi_p_zero (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    (∑ a : ZMod p, AnalyticL.chi_p p a) = 0 := by
  have hrc : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n p]
    exact hp2
  have hZ := quadraticChar_sum_zero (F := ZMod p) hrc
  have h : ((∑ a : ZMod p, quadraticChar (ZMod p) a : ℤ) : ℂ) = 0 := by
    rw [hZ]
    norm_num
  rw [Int.cast_sum] at h
  simpa [AnalyticL.chi_p_apply] using h

/-- `χ_p(−1) = 1` при `p ≡ 1 (mod 4)`. -/
lemma chi_p_neg_one_one (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1) :
    AnalyticL.chi_p p (-1 : ZMod p) = 1 := by
  have hp2 : p ≠ 2 := by omega
  have hrc : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n p]
    exact hp2
  rw [AnalyticL.chi_p_apply, quadraticChar_neg_one (F := ZMod p) hrc, ZMod.card,
    ZMod.χ₄_nat_one_mod_four hp4]
  norm_num

/-- `qrWindow p 0 = 0` (нуль не является ненулевым QR). -/
lemma qrWindow_zero (p : ℕ) [Fact p.Prime] : qrWindow p 0 = 0 := by
  simp [qrWindow, AnalyticL.chi_p_apply]

/-- На ненулевом аргументе индикатор QR выражается через характер:
`w_a = (χ_p(a) + 1)/2`, `a ≠ 0`. -/
lemma qrWindow_apply_of_ne_zero (p : ℕ) [Fact p.Prime] {a : ZMod p} (ha : a ≠ 0) :
    qrWindow p a = (AnalyticL.chi_p p a + 1) / 2 := by
  simp only [qrWindow]
  rcases chi_p_dichotomy p ha with h | h
  · rw [ite_eq_left h, h]
    norm_num
  · rw [ite_eq_right (show ¬ (AnalyticL.chi_p p a = 1) from by rw [h]; norm_num), h]
    norm_num

/-- Поправка на нулевую точку (единая формула для всех `a`):
`w_a = (χ_p(a) + 1)/2 − [a = 0]/2`. -/
lemma qrWindow_correction (p : ℕ) [Fact p.Prime] (a : ZMod p) :
    qrWindow p a = (AnalyticL.chi_p p a + 1) / 2 - (if a = 0 then (1 : ℂ) / 2 else 0) := by
  by_cases ha : a = 0
  · subst ha
    simp [qrWindow, chi_p_zero p]
  · rw [qrWindow_apply_of_ne_zero p ha, ite_eq_right ha]
    ring

/-- `Σ_a ζ^{k·a} = 0` при `k ≠ 0` (аддитивная ортогональность,
примитивность `ZMod.stdAddChar`). -/
lemma sum_stdAddChar_mul_zero (p : ℕ) [Fact p.Prime] {k : ZMod p} (hk : k ≠ 0) :
    (∑ a : ZMod p, ZMod.stdAddChar (N := p) (k * a)) = 0 := by
  have hprim : (ZMod.stdAddChar (N := p)).IsPrimitive := ZMod.isPrimitive_stdAddChar p
  have h := AddChar.sum_mulShift (R := ZMod p) (R' := ℂ)
    (ψ := ZMod.stdAddChar (N := p)) k hprim
  rw [ite_eq_right hk] at h
  have h2 : (∑ a : ZMod p, ZMod.stdAddChar (N := p) (k * a))
      = ∑ a : ZMod p, ZMod.stdAddChar (N := p) (a * k) := by
    apply Finset.sum_congr rfl
    intro a _
    rw [mul_comm]
  rw [h2]
  simpa using h

/-- Перестановочная формула: `Σ_a χ_p(a)·ζ^{k·a} = χ_p(k)·τ(χ_p)`
(частный случай `gaussSum_mulShift_eq` + самосопряжённость χ_p). -/
lemma sum_chi_mul_stdAddChar (p : ℕ) [Fact p.Prime] (k : ZMod p) (hk : k ≠ 0) :
    (∑ a : ZMod p, AnalyticL.chi_p p a * ZMod.stdAddChar (N := p) (k * a))
      = AnalyticL.chi_p p k * GaussSums.tau p := by
  have hm := gaussSum_mulShift_eq (AnalyticL.chi_p p) (ZMod.stdAddChar (N := p))
    (Units.mk0 k hk)
  simpa [GaussSums.tau, Units.val_mk0, AnalyticL.chi_p_inv p, gaussSum] using hm

-- ============================================================
-- §3. ДПФ ТРЁХ ОКОН: ЛЕЖАНДР, ЦЕНТРИРОВАННЫЙ, ИНДИКАТОР
-- ============================================================

/-- **ДПФ Лежандр-окна = гауссова сумма** (k ≠ 0):
`X_k = Σ_a χ_p(a)·ζ^{k·a} = χ_p(k)·τ(χ_p)`. -/
theorem legendreDFT_spec (p : ℕ) [Fact p.Prime] (k : ZMod p) (hk : k ≠ 0) :
    windowDFT p (legendreWindow p) k = AnalyticL.chi_p p k * GaussSums.tau p := by
  simp only [windowDFT, legendreWindow]
  exact sum_chi_mul_stdAddChar p k hk

/-- **ДПФ центрированного индикатора** (k ≠ 0): `X_k = χ_p(k)·τ/2`. -/
theorem centredDFT_spec (p : ℕ) [Fact p.Prime] (k : ZMod p) (hk : k ≠ 0) :
    windowDFT p (centredWindow p) k = AnalyticL.chi_p p k * GaussSums.tau p / 2 := by
  have hpt : ∀ a : ZMod p,
      centredWindow p a * ZMod.stdAddChar (N := p) (k * a)
        = (AnalyticL.chi_p p a * ZMod.stdAddChar (N := p) (k * a)) / 2 := by
    intro a
    simp only [centredWindow]
    ring
  simp only [windowDFT]
  rw [Finset.sum_congr rfl (fun a _ => hpt a), ← Finset.sum_div,
    sum_chi_mul_stdAddChar p k hk]

/-- **ГЛАВНАЯ ФОРМУЛА (§43)**: ДПФ индикатора QR есть гауссова сумма:
для `k ≠ 0`  `Σ_{a ∈ QR(p)} ζ^{k·a} = (χ_p(k)·τ(χ_p) − 1)/2`. -/
theorem qrDFT_spec (p : ℕ) [Fact p.Prime] (k : ZMod p) (hk : k ≠ 0) :
    windowDFT p (qrWindow p) k
      = (AnalyticL.chi_p p k * GaussSums.tau p - 1) / 2 := by
  have h1 : ∀ a : ZMod p, qrWindow p a * ZMod.stdAddChar (N := p) (k * a)
      = ((AnalyticL.chi_p p a + 1) / 2) * ZMod.stdAddChar (N := p) (k * a)
        - (if a = 0 then (1 : ℂ) / 2 else 0) * ZMod.stdAddChar (N := p) (k * a) := by
    intro a
    rw [qrWindow_correction p a]
    ring
  have h2 : (∑ a : ZMod p, ((AnalyticL.chi_p p a + 1) / 2)
        * ZMod.stdAddChar (N := p) (k * a))
      = (1 / 2) * (∑ a : ZMod p, AnalyticL.chi_p p a
          * ZMod.stdAddChar (N := p) (k * a))
        + (1 / 2) * (∑ a : ZMod p, ZMod.stdAddChar (N := p) (k * a)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    ring
  have h3 : (∑ a : ZMod p, (if a = 0 then (1 : ℂ) / 2 else 0)
        * ZMod.stdAddChar (N := p) (k * a)) = 1 / 2 := by
    have hterm : ∀ a : ZMod p, (if a = 0 then (1 : ℂ) / 2 else 0)
        * ZMod.stdAddChar (N := p) (k * a) = if a = 0 then (1 : ℂ) / 2 else 0 := by
      intro a
      by_cases ha : a = 0
      · subst ha
        simp
      · rw [ite_eq_right ha, zero_mul]
    calc (∑ a : ZMod p, (if a = 0 then (1 : ℂ) / 2 else 0)
          * ZMod.stdAddChar (N := p) (k * a))
        = ∑ a : ZMod p, (if a = 0 then (1 : ℂ) / 2 else 0) :=
          Finset.sum_congr rfl (fun a _ => hterm a)
      _ = 1 / 2 := by
          rw [Finset.sum_ite_eq']
          simp
  simp only [windowDFT]
  rw [Finset.sum_congr rfl (fun a _ => h1 a), Finset.sum_sub_distrib, h2, h3,
    sum_stdAddChar_mul_zero p hk, sum_chi_mul_stdAddChar p k hk]
  ring

/-- **Случай k = 0 (число QR)**: `X_0 = Σ_a w_a = (p−1)/2` для нечётного p. -/
theorem qrDFT_zero (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    windowDFT p (qrWindow p) 0 = ((p : ℂ) - 1) / 2 := by
  have hχsum := sum_chi_p_zero p hp2
  have hpoint : ∀ a : ZMod p, AnalyticL.chi_p p a
      = 2 * qrWindow p a - (if a = 0 then (0 : ℂ) else 1) := by
    intro a
    by_cases ha : a = 0
    · subst ha
      simp [qrWindow, chi_p_zero p]
    · rcases chi_p_dichotomy p ha with h | h
      · have hw : qrWindow p a = 1 := by
          rw [qrWindow_apply_of_ne_zero p ha, h]
          norm_num
        rw [h, hw, ite_eq_right ha]
        norm_num
      · have hw : qrWindow p a = 0 := by
          rw [qrWindow_apply_of_ne_zero p ha, h]
          norm_num
        rw [h, hw, ite_eq_right ha]
        norm_num
  have hsum : (∑ a : ZMod p, (2 * qrWindow p a - (if a = 0 then (0 : ℂ) else 1))) = 0 := by
    calc (∑ a : ZMod p, (2 * qrWindow p a - (if a = 0 then (0 : ℂ) else 1)))
        = ∑ a : ZMod p, AnalyticL.chi_p p a :=
          Finset.sum_congr rfl (fun a _ => (hpoint a).symm)
      _ = 0 := hχsum
  have hcount : (∑ a : ZMod p, (if a = 0 then (0 : ℂ) else 1)) = (p : ℂ) - 1 := by
    have h1 : (∑ a : ZMod p, (if a = 0 then (1 : ℂ) else 0)) = 1 := by
      rw [Finset.sum_ite_eq']
      simp
    calc (∑ a : ZMod p, (if a = 0 then (0 : ℂ) else 1))
        = ∑ a : ZMod p, ((1 : ℂ) - (if a = 0 then (1 : ℂ) else 0)) := by
          apply Finset.sum_congr rfl
          intro a _
          by_cases ha : a = 0 <;> simp [ha]
      _ = (∑ a : ZMod p, (1 : ℂ)) - ∑ a : ZMod p, (if a = 0 then (1 : ℂ) else 0) := by
          rw [Finset.sum_sub_distrib]
      _ = (p : ℂ) - 1 := by
          rw [h1]
          simp [Finset.sum_const, ZMod.card]
  have h2 : (∑ a : ZMod p, qrWindow p a) = ((p : ℂ) - 1) / 2 := by
    have hmul : 2 * (∑ a : ZMod p, qrWindow p a) - ((p : ℂ) - 1) = 0 := by
      calc 2 * (∑ a : ZMod p, qrWindow p a) - ((p : ℂ) - 1)
          = (∑ a : ZMod p, 2 * qrWindow p a)
              - ∑ a : ZMod p, (if a = 0 then (0 : ℂ) else 1) := by
            rw [Finset.mul_sum, hcount]
        _ = ∑ a : ZMod p, (2 * qrWindow p a - (if a = 0 then (0 : ℂ) else 1)) := by
            rw [Finset.sum_sub_distrib]
        _ = 0 := hsum
    have hmul' : 2 * (∑ a : ZMod p, qrWindow p a) = (p : ℂ) - 1 := sub_eq_zero.mp hmul
    calc (∑ a : ZMod p, qrWindow p a) = 2 * (∑ a : ZMod p, qrWindow p a) / 2 := by ring
      _ = ((p : ℂ) - 1) / 2 := by rw [hmul']
  have h0 : windowDFT p (qrWindow p) 0 = ∑ a : ZMod p, qrWindow p a := by
    simp only [windowDFT]
    apply Finset.sum_congr rfl
    intro a _
    rw [zero_mul, AddChar.map_zero_eq_one, mul_one]
  rw [h0, h2]

/-- **Случай k = 0 для Лежандр-окна**: `X_0 = Σ_a χ_p(a) = 0`. -/
theorem legendreDFT_zero (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    windowDFT p (legendreWindow p) 0 = 0 := by
  have h0 : windowDFT p (legendreWindow p) 0 = ∑ a : ZMod p, AnalyticL.chi_p p a := by
    simp only [windowDFT, legendreWindow]
    apply Finset.sum_congr rfl
    intro a _
    rw [zero_mul, AddChar.map_zero_eq_one, mul_one]
  rw [h0, sum_chi_p_zero p hp2]

-- ============================================================
-- §4. ТОЧНОЕ КВАДРАТИЧНОЕ УРАВНЕНИЕ И МОДУЛИ
-- ============================================================

/-- **Точное квадратичное уравнение** (без знаковой ветви): для `k ≠ 0`
`(2·X_k + 1)² = χ_p(−1)·p`, где `X_k` — ДПФ индикатора QR.
(Ибо `2·X_k + 1 = χ_p(k)·τ`, `τ² = χ_p(−1)·p`, `χ_p(k)² = 1`.) -/
theorem qrDFT_sq (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (k : ZMod p) (hk : k ≠ 0) :
    (2 * windowDFT p (qrWindow p) k + 1) ^ 2
      = (AnalyticL.chi_p p (-1 : ZMod p)) * (p : ℂ) := by
  have hX := qrDFT_spec p k hk
  have hsq := chi_p_sq_eq_one p hk
  have hτ := GaussSums.gauss_sq p hp2
  have hlin : 2 * windowDFT p (qrWindow p) k + 1
      = AnalyticL.chi_p p k * GaussSums.tau p := by
    rw [hX]
    ring
  rw [hlin, mul_pow, hsq, one_mul, hτ]

/-- **Следствие p ≡ 1 (mod 4)**: `(2·X_k + 1)² = p` (точно). -/
theorem qrDFT_sq_oneModFour (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1) (k : ZMod p)
    (hk : k ≠ 0) : (2 * windowDFT p (qrWindow p) k + 1) ^ 2 = (p : ℂ) := by
  have hp2 : p ≠ 2 := by omega
  rw [qrDFT_sq p hp2 k hk, chi_p_neg_one_one p hp4, one_mul]

/-- `|τ(χ_p)|² = p`. -/
lemma normSq_tau (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    Complex.normSq (GaussSums.tau p) = (p : ℝ) := by
  have h := GaussSums.gauss_abs_sq p hp2
  have h' : (Complex.normSq (GaussSums.tau p) : ℂ) = (p : ℂ) := by
    rw [Complex.normSq_eq_conj_mul_self, mul_comm]
    exact h
  exact Complex.ofReal_injective h'

/-- **Согласование с данными wnw**: для Лежандр-окна `|X_k|² = p` при `k ≠ 0`. -/
theorem legendreDFT_normSq (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (k : ZMod p)
    (hk : k ≠ 0) : Complex.normSq (windowDFT p (legendreWindow p) k) = (p : ℝ) := by
  rw [legendreDFT_spec p k hk, Complex.normSq_mul]
  have hχ : Complex.normSq (AnalyticL.chi_p p k) = 1 := by
    rcases chi_p_dichotomy p hk with h | h
    · rw [h]; simp
    · rw [h]; simp
  rw [hχ, one_mul, normSq_tau p hp2]

/-- `‖X_k‖ = √p` для Лежандр-окна (форма «abs(X_k) = √p» из плана). -/
theorem legendreDFT_norm (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (k : ZMod p) (hk : k ≠ 0) :
    ‖windowDFT p (legendreWindow p) k‖ = Real.sqrt (p : ℝ) := by
  have h := legendreDFT_normSq p hp2 k hk
  rw [Complex.normSq_eq_norm_sq] at h
  rw [← h]
  exact (Real.sqrt_sq (norm_nonneg _)).symm

/-- **(√p − 1)/2-ветвь**: при `p ≡ 1 (mod 4)` и `χ_p(k) = 1`
`|X_k|² = ((√p − 1)/2)²` для ДПФ индикатора QR. -/
theorem qrDFT_normSq_chi_one (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1) (k : ZMod p)
    (hk : k ≠ 0) (hχ : AnalyticL.chi_p p k = 1) :
    Complex.normSq (windowDFT p (qrWindow p) k) = ((Real.sqrt (p : ℝ) - 1) / 2) ^ 2 := by
  have hτ : GaussSums.tau p = (Real.sqrt (p : ℝ) : ℂ) :=
    GaussSignTheta2.signGoal_oneModFour p hp4
  rw [qrDFT_spec p k hk, hχ, hτ]
  have hcast : ((1 : ℂ) * (Real.sqrt (p : ℝ) : ℂ) - 1) / 2
      = (((Real.sqrt (p : ℝ) - 1) / 2 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hcast, Complex.normSq_ofReal]
  ring

/-- **((√p + 1)/2)-ветвь**: при `p ≡ 1 (mod 4)` и `χ_p(k) = −1`
`|X_k|² = ((√p + 1)/2)²`. -/
theorem qrDFT_normSq_chi_neg_one (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1) (k : ZMod p)
    (hk : k ≠ 0) (hχ : AnalyticL.chi_p p k = -1) :
    Complex.normSq (windowDFT p (qrWindow p) k) = ((Real.sqrt (p : ℝ) + 1) / 2) ^ 2 := by
  have hτ : GaussSums.tau p = (Real.sqrt (p : ℝ) : ℂ) :=
    GaussSignTheta2.signGoal_oneModFour p hp4
  rw [qrDFT_spec p k hk, hχ, hτ]
  have hcast : ((-1 : ℂ) * (Real.sqrt (p : ℝ) : ℂ) - 1) / 2
      = -(((Real.sqrt (p : ℝ) + 1) / 2 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hcast, Complex.normSq_neg, Complex.normSq_ofReal]
  ring

/-- **Дизъюнкция для индикатора QR** (p ≡ 1 mod 4, k ≠ 0):
`|X_k|² = ((√p − 1)/2)²` или `((√p + 1)/2)²` — точная форма следствия
«|X_k| = (√p ± 1)/2». -/
theorem qrDFT_normSq_cases (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1) (k : ZMod p)
    (hk : k ≠ 0) :
    Complex.normSq (windowDFT p (qrWindow p) k) = ((Real.sqrt (p : ℝ) - 1) / 2) ^ 2
      ∨ Complex.normSq (windowDFT p (qrWindow p) k) = ((Real.sqrt (p : ℝ) + 1) / 2) ^ 2 := by
  rcases chi_p_dichotomy p hk with h | h
  · exact Or.inl (qrDFT_normSq_chi_one p hp4 k hk h)
  · exact Or.inr (qrDFT_normSq_chi_neg_one p hp4 k hk h)

-- ============================================================
-- §5. ВИТРИНА p = 17 (ζ = exp(2πi/17))
-- ============================================================

instance instFactPrimeSeventeen : Fact (Nat.Prime 17) := ⟨by norm_num⟩

/-- `τ(χ₁₇) = √17` — знаковая теорема Гаусса для p ≡ 1 (mod 4). -/
theorem tau_seventeen : GaussSums.tau 17 = (Real.sqrt (17 : ℝ) : ℂ) :=
  GaussSignTheta2.signGoal_oneModFour 17 (by norm_num)

/-- `Σ_{a ∈ QR(17)} 1 = 8` (k = 0; число ненулевых квадратов mod 17). -/
theorem qrDFT_seventeen_zero : windowDFT 17 (qrWindow 17) 0 = 8 := by
  rw [qrDFT_zero 17 (by norm_num)]
  norm_num

/-- **Витрина p = 17, k = 1**: `Σ_{a ∈ QR(17)} ζ^a = (√17 − 1)/2`. -/
theorem qrDFT_seventeen_one :
    windowDFT 17 (qrWindow 17) (1 : ZMod 17) = ((Real.sqrt (17 : ℝ) : ℂ) - 1) / 2 := by
  rw [qrDFT_spec 17 (1 : ZMod 17) (by norm_num), tau_seventeen,
    show AnalyticL.chi_p 17 (1 : ZMod 17) = 1 from MulChar.map_one _]
  ring

/-- **Витрина p = 17 в явной exp-форме** (ζ = exp(2πi/17)):
`Σ_{a ∈ QR(17)} exp(2πi·a/17) = (√17 − 1)/2`. -/
theorem qrDFT_seventeen_exp :
    (∑ a : ZMod 17, qrWindow 17 a
        * Complex.exp (2 * Real.pi * Complex.I * (a.val : ℂ) / ((17 : ℕ) : ℂ)))
      = ((Real.sqrt (17 : ℝ) : ℂ) - 1) / 2 := by
  rw [← qrDFT_seventeen_one]
  simp only [windowDFT]
  apply Finset.sum_congr rfl
  intro a _
  rw [one_mul, GaussSums.stdAddChar_exp 17 a]

/-- Классическая связь `τ = 1 + 2·Σ_{a∈QR} ζ^a` при p = 17. -/
theorem tau_seventeen_eq_qr_sum :
    2 * windowDFT 17 (qrWindow 17) (1 : ZMod 17) + 1 = (Real.sqrt (17 : ℝ) : ℂ) := by
  rw [qrDFT_seventeen_one]
  ring

/-- Точное квадратичное уравнение витрины: `(2·Σ_{a∈QR(17)} ζ^a + 1)² = 17`. -/
theorem qrDFT_seventeen_quadratic :
    (2 * windowDFT 17 (qrWindow 17) (1 : ZMod 17) + 1) ^ 2 = (17 : ℂ) :=
  qrDFT_sq_oneModFour 17 (by norm_num) 1 (by norm_num)

/-- Модули при p = 17: `|X_k|² ∈ {((√17−1)/2)², ((√17+1)/2)²}`. -/
theorem qrDFT_seventeen_normSq_cases (k : ZMod 17) (hk : k ≠ 0) :
    Complex.normSq (windowDFT 17 (qrWindow 17) k) = ((Real.sqrt (17 : ℝ) - 1) / 2) ^ 2
      ∨ Complex.normSq (windowDFT 17 (qrWindow 17) k) = ((Real.sqrt (17 : ℝ) + 1) / 2) ^ 2 :=
  qrDFT_normSq_cases 17 (by norm_num) k hk

/-- Лежандр-окно при p = 17: `|X_k|² = 17` при `k ≠ 0` (данные wnw). -/
theorem legendreDFT_seventeen_normSq (k : ZMod 17) (hk : k ≠ 0) :
    Complex.normSq (windowDFT 17 (legendreWindow 17) k) = 17 :=
  legendreDFT_normSq 17 (by norm_num) k hk

end LegendreWindow
