import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# witness_numerator2.lean — витрина DFT-3b: «символ Лежандра из ДВОИЧНЫХ цифр» (p = 11, b = 2)

Для p = 11, b = 2 (full-reptend: ord₂(11) = 10 = p−1, p ≡ 3 mod 4) знакопеременная
сумма цифр периода дроби n/11
    X(n/11) = Σ_{i<10} d_i(n/11)·(−1)^i
равна −(n/11)·(2+1)·h₋(11) = −3·(n/11): для КВАДРАТИЧЕСКИХ ВЫЧЕТОВ
n ∈ QR = {1, 3, 4, 5, 9} она равна −3, для НЕВЫЧЕТОВ n ∈ NQR = {2, 6, 7, 8, 10}
равна +3. Значение X(n/11) читается по числителю n как символ Лежандра (n/11) —
«символ Лежандра из цифр». (h₋(11) = 1: classNumber K11 = 1 доказан в
witness_more.lean (W11.witness11_classNumber_one, wm11_classNumber_one),
wm_x11 : X(1/11, b=2) = −3; здесь — численная витрина для всех десяти n.)

Период 1/11 в базе 2: 0.(0001011101)₂, так как (2¹⁰−1)/11 = 1023/11 = 93 =
= 0001011101₂ (10 бит); X(1/11) = 0−0+0−1+0−1+1−1+0−1 = −3 (сверено с wm_x11).

Период дроби n/11 — ЦИКЛИЧЕСКИЙ СДВИГ периода 1/11 на s(n) позиций, где
2^{s(n)} ≡ n (mod 11) (wn2_shift; проверено python'ом: 2⁰ = 1, 2¹ = 2, 2² = 4,
2³ = 8, 2⁴ = 16 ≡ 5, 2⁵ = 32 ≡ 10, 2⁶ = 64 ≡ 9, 2⁷ = 128 ≡ 7, 2⁸ = 256 ≡ 3,
2⁹ = 512 ≡ 6 (mod 11)):
  s(1) = 0, s(2) = 1, s(3) = 8, s(4) = 2, s(5) = 4,
  s(6) = 9, s(7) = 7, s(8) = 3, s(9) = 6, s(10) = 5.
Знакопеременные суммы (проверено python'ом ДО записи, все 10):
  0001011101 → −3 (n=1)  0010111010 → +3 (n=2)  0100010111 → −3 (n=3)
  0101110100 → −3 (n=4)  0111010001 → −3 (n=5)  1000101110 → +3 (n=6)
  1010001011 → +3 (n=7)  1011101000 → +3 (n=8)  1101000101 → −3 (n=9)
  1110100010 → +3 (n=10)
Квадратичные вычеты mod 11: 1 = 1², 3 = 5², 4 = 2², 5 = 4², 9 = 3²;
невычеты: 2, 6, 7, 8, 10. Так как 2 — невычет mod 11 (11 ≡ 3 mod 8) и
(n/11) = (2^{s(n)}/11) = (−1)^{s(n)}, то X(n/11) = (−1)^{s(n)}·(−3) = −(n/11)·3.

Все вычисления — norm_num: значения символа Лежандра norm_num считает через
norm_num-расширение (сведение к символу Якоби + квадратичный закон
взаимности), простоту p = 11 — через NormNum.Prime (как в witness_numerator.lean).
-/

namespace WitnessNumerator2

noncomputable section

-- ============================================================
-- простота p = 11 как инстанс (как instPrime7 в witness_hminus.lean)
-- ============================================================

/-- Факт простоты 11: нужен символу Лежандра `legendreSym 11` (типкласс `Fact (Nat.Prime 11)`). -/
instance wn2_instPrime11 : Fact (Nat.Prime 11) := ⟨by norm_num⟩

-- ============================================================
-- определения (самодостаточные копии по образцу WitnessNumerator.wn_*)
-- ============================================================

/-- Знак: sgn i = (−1)^i -/
def wn2_sgn (i : ℕ) : ℤ := (-1 : ℤ) ^ i

/-- Цифры периода 1/11 в базе 2 = 0.(0001011101)₂ (повтор периода, T = 10) -/
def wn2_d11 : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 1
  | 4 => 0
  | 5 => 1
  | 6 => 1
  | 7 => 1
  | 8 => 0
  | 9 => 1
  | _ => 0

/-- Сдвиг s(n): период дроби n/11 получается из периода 1/11 циклическим
сдвигом на s(n) позиций, где 2^{s(n)} ≡ n (mod 11)
(s(1)=0, s(2)=1, s(3)=8, s(4)=2, s(5)=4, s(6)=9, s(7)=7, s(8)=3, s(9)=6,
s(10)=5 — 2⁹ = 512 ≡ 6, 2⁷ = 128 ≡ 7, 2⁸ = 256 ≡ 3 (mod 11)). -/
def wn2_shift : ℕ → ℕ
  | 1 => 0
  | 2 => 1
  | 3 => 8
  | 4 => 2
  | 5 => 4
  | 6 => 9
  | 7 => 7
  | 8 => 3
  | 9 => 6
  | 10 => 5
  | _ => 0

/-- Цифра i периода дроби n/11: d_i(n) = d_{(i + s(n)) mod 10}(1/11) —
циклический сдвиг периода 1/11 на s(n) позиций (для n вне 1..10 — нули). -/
def wn2_d11n (n i : ℕ) : ℕ := wn2_d11 ((i + wn2_shift n) % 10)

/-- X(n/11) = Σ_{i<10} (−1)^i·d_i(n/11) — знакопеременная сумма цифр периода дроби n/11. -/
def wn2_Xn (n : ℕ) : ℤ :=
  ∑ i ∈ Finset.range 10, wn2_sgn i * (wn2_d11n n i : ℤ)

-- ============================================================
-- значения X(n/11) для всех n = 1..10 (сверено с python)
-- ============================================================

theorem wn2_X1 : wn2_Xn 1 = -3 := by
  norm_num [wn2_Xn, wn2_d11n, wn2_shift, wn2_d11, wn2_sgn, Finset.sum_range_succ]

theorem wn2_X2 : wn2_Xn 2 = 3 := by
  norm_num [wn2_Xn, wn2_d11n, wn2_shift, wn2_d11, wn2_sgn, Finset.sum_range_succ]

theorem wn2_X3 : wn2_Xn 3 = -3 := by
  norm_num [wn2_Xn, wn2_d11n, wn2_shift, wn2_d11, wn2_sgn, Finset.sum_range_succ]

theorem wn2_X4 : wn2_Xn 4 = -3 := by
  norm_num [wn2_Xn, wn2_d11n, wn2_shift, wn2_d11, wn2_sgn, Finset.sum_range_succ]

theorem wn2_X5 : wn2_Xn 5 = -3 := by
  norm_num [wn2_Xn, wn2_d11n, wn2_shift, wn2_d11, wn2_sgn, Finset.sum_range_succ]

theorem wn2_X6 : wn2_Xn 6 = 3 := by
  norm_num [wn2_Xn, wn2_d11n, wn2_shift, wn2_d11, wn2_sgn, Finset.sum_range_succ]

theorem wn2_X7 : wn2_Xn 7 = 3 := by
  norm_num [wn2_Xn, wn2_d11n, wn2_shift, wn2_d11, wn2_sgn, Finset.sum_range_succ]

theorem wn2_X8 : wn2_Xn 8 = 3 := by
  norm_num [wn2_Xn, wn2_d11n, wn2_shift, wn2_d11, wn2_sgn, Finset.sum_range_succ]

theorem wn2_X9 : wn2_Xn 9 = -3 := by
  norm_num [wn2_Xn, wn2_d11n, wn2_shift, wn2_d11, wn2_sgn, Finset.sum_range_succ]

theorem wn2_X10 : wn2_Xn 10 = 3 := by
  norm_num [wn2_Xn, wn2_d11n, wn2_shift, wn2_d11, wn2_sgn, Finset.sum_range_succ]

-- ============================================================
-- витрина: квадратичные вычеты (1, 3, 4, 5, 9) → −3, невычеты (2, 6, 7, 8, 10) → +3
-- ============================================================

/-- Квадратичные вычеты mod 11: X(n/11) = −3 для n ∈ QR = {1, 3, 4, 5, 9}. -/
theorem wn2_QR : (wn2_Xn 1 = -3) ∧ (wn2_Xn 3 = -3) ∧ (wn2_Xn 4 = -3)
    ∧ (wn2_Xn 5 = -3) ∧ (wn2_Xn 9 = -3) := by
  simp [wn2_X1, wn2_X3, wn2_X4, wn2_X5, wn2_X9]

/-- Неквадратичные вычеты mod 11: X(n/11) = +3 для n ∈ NQR = {2, 6, 7, 8, 10}. -/
theorem wn2_NQR : (wn2_Xn 2 = 3) ∧ (wn2_Xn 6 = 3) ∧ (wn2_Xn 7 = 3)
    ∧ (wn2_Xn 8 = 3) ∧ (wn2_Xn 10 = 3) := by
  simp [wn2_X2, wn2_X6, wn2_X7, wn2_X8, wn2_X10]

/-- Символ Лежандра на вычетах: (n/11) = 1 для n ∈ QR = {1, 3, 4, 5, 9}. -/
theorem wn2_legendreQR : (legendreSym 11 (1 : ℤ) = 1) ∧ (legendreSym 11 (3 : ℤ) = 1)
    ∧ (legendreSym 11 (4 : ℤ) = 1) ∧ (legendreSym 11 (5 : ℤ) = 1)
    ∧ (legendreSym 11 (9 : ℤ) = 1) := by
  norm_num

/-- Символ Лежандра на невычетах: (n/11) = −1 для n ∈ NQR = {2, 6, 7, 8, 10}. -/
theorem wn2_legendreNQR : (legendreSym 11 (2 : ℤ) = -1) ∧ (legendreSym 11 (6 : ℤ) = -1)
    ∧ (legendreSym 11 (7 : ℤ) = -1) ∧ (legendreSym 11 (8 : ℤ) = -1)
    ∧ (legendreSym 11 (10 : ℤ) = -1) := by
  norm_num

-- ============================================================
-- ФИНАЛ (витрина DFT-3b): X(n/11) = −(n/11)·3 для всех n = 1..10
-- ============================================================

/-- МАСТЕР-ВИТРИНА: для всех n ∈ {1, …, 10} знакопеременная сумма цифр периода
дроби n/11 (в базе 2) равна −(n/11)·3 (3 = b + 1 при b = 2;
h₋(11) = 1, classNumber K11 = 1 — см. witness_more.lean). -/
theorem wn2_master11 : ∀ n ∈ Finset.Icc 1 10, wn2_Xn n = -(legendreSym 11 (n : ℤ)) * 3 := by
  intro n hn
  rcases Finset.mem_Icc.mp hn with ⟨hn1, hn10⟩
  interval_cases n <;>
    norm_num [wn2_Xn, wn2_d11n, wn2_shift, wn2_d11, wn2_sgn, Finset.sum_range_succ]

/-- Та же витрина как X(n/11) = −(n/11)·(2+1): явная форма b+1 при b = 2. -/
theorem wn2_master11_b : ∀ n ∈ Finset.Icc 1 10,
    wn2_Xn n = -(legendreSym 11 (n : ℤ)) * (((2 : ℕ) + 1) : ℤ) := by
  intro n hn
  rw [wn2_master11 n hn]
  norm_num

end

end WitnessNumerator2
