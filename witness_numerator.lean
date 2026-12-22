import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Algebra.BigOperators.Ring.Finset
import witness_hminus

/-!
# witness_numerator.lean — витрина DFT-3b: «символ Лежандра из цифр» (p = 7, b = 10)

Для p = 7, b = 10 знакопеременная сумма цифр периода дроби n/7
    X(n/7) = Σ_{i<6} d_i(n/7)·(−1)^i
равна −(n/7)·11: для КВАДРАТИЧЕСКИХ ВЫЧЕТОВ n ∈ QR = {1, 2, 4} она равна −11,
для НЕВЫЧЕТОВ n ∈ NQR = {3, 5, 6} равна +11. Значение X(n/7) читается
по числителю n как символ Лежандра (n/7) — «символ Лежандра из цифр».
(Мастер-теорема x_alt_numerator.lean (xn_main + wh_main7): X(n/7) = (n/7)·X(1/7)
= −(n/7)·11·h₋(7) с h₋(7) = 1; здесь — численная витрина для всех шести n.)

Период дроби n/7 — ЦИКЛИЧЕСКИЙ СДВИГ периода 1/7 = 0.(142857) на s(n)
позиций, где 10^{s(n)} ≡ n (mod 7) (wn_shift; проверено python'ом:
10^0 ≡ 1, 10^1 ≡ 3, 10^2 ≡ 2, 10^3 ≡ 6, 10^4 ≡ 4, 10^5 ≡ 5 (mod 7)):
  n = 1: 142857   n = 2: 285714   n = 3: 428571
  n = 4: 571428   n = 5: 714285   n = 6: 857142
Знакопеременные суммы (проверено python'ом ДО записи):
  1−4+2−8+5−7 = −11   2−8+5−7+1−4 = −11   4−2+8−5+7−1 = +11
  5−7+1−4+2−8 = −11   7−1+4−2+8−5 = +11   8−5+7−1+4−2 = +11
Квадратичные вычеты mod 7: 1 = 1², 2 = 3², 4 = 2²; невычеты: 3, 5, 6.

Все вычисления — norm_num: значения символа Лежандра norm_num считает через
norm_num-расширение (сведение к символу Якоби + квадратичный закон
взаимности), простоту p = 7 — через NormNum.Prime (как в witness_hminus.lean).
-/

namespace WitnessNumerator

noncomputable section

-- ============================================================
-- определения (самодостаточные копии по образцу WitnessHminus.wh_d7/wh_sgn)
-- ============================================================

/-- Знак: sgn i = (−1)^i -/
def wn_sgn (i : ℕ) : ℤ := (-1 : ℤ) ^ i

/-- Цифры периода 1/7 = 0.(142857) (повтор периода) -/
def wn_d7 : ℕ → ℕ
  | 0 => 1
  | 1 => 4
  | 2 => 2
  | 3 => 8
  | 4 => 5
  | 5 => 7
  | _ => 0

/-- Сдвиг s(n): период дроби n/7 получается из периода 1/7 циклическим
сдвигом на s(n) позиций, где 10^{s(n)} ≡ n (mod 7)
(s(1) = 0, s(2) = 2, s(3) = 1, s(4) = 4, s(5) = 5, s(6) = 3 — 10³ = 1000 ≡ 6). -/
def wn_shift : ℕ → ℕ
  | 1 => 0
  | 2 => 2
  | 3 => 1
  | 4 => 4
  | 5 => 5
  | 6 => 3
  | _ => 0

/-- Цифра i периода дроби n/7: d_i(n) = d_{(i + s(n)) mod 6}(1/7) —
циклический сдвиг периода 1/7 на s(n) позиций (для n вне 1..6 — нули). -/
def wn_d7n (n i : ℕ) : ℕ := wn_d7 ((i + wn_shift n) % 6)

/-- X(n/7) = Σ_{i<6} (−1)^i·d_i(n/7) — знакопеременная сумма цифр периода дроби n/7. -/
def wn_Xn (n : ℕ) : ℤ :=
  ∑ i ∈ Finset.range 6, wn_sgn i * (wn_d7n n i : ℤ)

-- ============================================================
-- значения X(n/7) для всех n = 1..6 (сверено с python)
-- ============================================================

theorem wn_X1 : wn_Xn 1 = -11 := by
  norm_num [wn_Xn, wn_d7n, wn_shift, wn_d7, wn_sgn, Finset.sum_range_succ]

theorem wn_X2 : wn_Xn 2 = -11 := by
  norm_num [wn_Xn, wn_d7n, wn_shift, wn_d7, wn_sgn, Finset.sum_range_succ]

theorem wn_X3 : wn_Xn 3 = 11 := by
  norm_num [wn_Xn, wn_d7n, wn_shift, wn_d7, wn_sgn, Finset.sum_range_succ]

theorem wn_X4 : wn_Xn 4 = -11 := by
  norm_num [wn_Xn, wn_d7n, wn_shift, wn_d7, wn_sgn, Finset.sum_range_succ]

theorem wn_X5 : wn_Xn 5 = 11 := by
  norm_num [wn_Xn, wn_d7n, wn_shift, wn_d7, wn_sgn, Finset.sum_range_succ]

theorem wn_X6 : wn_Xn 6 = 11 := by
  norm_num [wn_Xn, wn_d7n, wn_shift, wn_d7, wn_sgn, Finset.sum_range_succ]

-- ============================================================
-- витрина: квадратичные вычеты (1, 2, 4) → −11, невычеты (3, 5, 6) → +11
-- ============================================================

/-- Квадратичные вычеты mod 7: X(n/7) = −11 для n ∈ QR = {1, 2, 4}. -/
theorem wn_QR : (wn_Xn 1 = -11) ∧ (wn_Xn 2 = -11) ∧ (wn_Xn 4 = -11) := by
  simp [wn_X1, wn_X2, wn_X4]

/-- Неквадратичные вычеты mod 7: X(n/7) = +11 для n ∈ NQR = {3, 5, 6}. -/
theorem wn_NQR : (wn_Xn 3 = 11) ∧ (wn_Xn 5 = 11) ∧ (wn_Xn 6 = 11) := by
  simp [wn_X3, wn_X5, wn_X6]

/-- Символ Лежандра на вычетах: (n/7) = 1 для n ∈ QR = {1, 2, 4}. -/
theorem wn_legendreQR : (legendreSym 7 (1 : ℤ) = 1) ∧ (legendreSym 7 (2 : ℤ) = 1)
    ∧ (legendreSym 7 (4 : ℤ) = 1) := by
  norm_num

/-- Символ Лежандра на невычетах: (n/7) = −1 для n ∈ NQR = {3, 5, 6}. -/
theorem wn_legendreNQR : (legendreSym 7 (3 : ℤ) = -1) ∧ (legendreSym 7 (5 : ℤ) = -1)
    ∧ (legendreSym 7 (6 : ℤ) = -1) := by
  norm_num

-- ============================================================
-- ФИНАЛ (витрина DFT-3b): X(n/7) = −(n/7)·11 для всех n = 1..6
-- ============================================================

/-- МАСТЕР-ВИТРИНА: для всех n ∈ {1, …, 6} знакопеременная сумма цифр периода
дроби n/7 равна −(n/7)·11 (11 = b + 1 при b = 10; h₋(7) = 1, см. wn_master7_hminus). -/
theorem wn_master7 : ∀ n ∈ Finset.Icc 1 6, wn_Xn n = -(legendreSym 7 (n : ℤ)) * 11 := by
  intro n hn
  rcases Finset.mem_Icc.mp hn with ⟨hn1, hn6⟩
  interval_cases n <;>
    norm_num [wn_Xn, wn_d7n, wn_shift, wn_d7, wn_sgn, Finset.sum_range_succ]

/-- Та же витрина в форме мастер-теоремы с h₋(7): X(n/7) = −(n/7)·11·h₋(7). -/
theorem wn_master7_hminus : ∀ n ∈ Finset.Icc 1 6,
    wn_Xn n = -(legendreSym 7 (n : ℤ)) * 11 * WitnessHminus.wh_hminus 7 := by
  intro n hn
  rw [WitnessHminus.wh_hminus7]
  rw [wn_master7 n hn]
  norm_num

-- ============================================================
-- связь с h₋-версией (witness_hminus.lean: X(1/7) = −(b+1)·h₋(7))
-- ============================================================

/-- X(1/7) = −11·h₋(7) (связь с WitnessHminus: wh_main7 = −(10+1)·h₋(7), h₋(7) = 1). -/
theorem wn_hminus_link : wn_Xn 1 = -11 * WitnessHminus.wh_hminus 7 := by
  rw [wn_X1, WitnessHminus.wh_hminus7]
  norm_num

end

end WitnessNumerator
