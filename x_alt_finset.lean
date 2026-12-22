import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum.Basic

-- ============================================================
-- x_alt_finset.lean — ПОЛНАЯ Finset-ФОРМАЛИЗАЦИЯ Миди-телескопа (07.09, pro_math_prove)
-- Теорема (алгебраическое ядро 14k): для ЛЮБОЙ базы b и периода длины T = 4k:
-- если вторая половина периода — Миди-комплемент первой
-- (d_{2k+i} = (b−1) − d_i, т.е. T ≡ 0 mod 4 ⟹ сдвиг на 2k сохраняет знак),
-- то знакопеременная сумма X = Σ_{i<T} d_i·(−1)^i = 0.
-- Это полная Finset-формализация «Миди-телескопа» (X_{T/2} = 0 при T ≡ 0 mod 4);
-- компоненты в чистом Lean (без Mathlib) — midy_telescope.lean.
-- ============================================================

-- Знак: sgn i = (−1)^i
def sgn (i : ℕ) : ℤ := (-1 : ℤ) ^ i

@[simp] theorem sgn_zero : sgn 0 = 1 := by
  unfold sgn
  simp

-- sgn(2m) = 1
theorem sgn_two_mul (m : ℕ) : sgn (2 * m) = 1 := by
  unfold sgn
  rw [pow_mul]
  rw [show ((-1 : ℤ) ^ 2) = 1 by norm_num]
  simp

-- sgn(2m+1) = −1
theorem sgn_two_mul_add_one (m : ℕ) : sgn (2 * m + 1) = -1 := by
  unfold sgn
  rw [pow_succ]
  rw [show ((-1 : ℤ) ^ (2 * m)) = 1 by exact sgn_two_mul m]
  norm_num

-- sgn(i + 2m) = sgn(i) (безусловно: сдвиг на чётное число сохраняет знак)
theorem sgn_add_two_mul (i m : ℕ) : sgn (i + 2 * m) = sgn i := by
  unfold sgn
  rw [pow_add]
  rw [show ((-1 : ℤ) ^ (2 * m)) = 1 by exact sgn_two_mul m]
  simp

-- ============================================================
-- П.6 НАЧАЛО (07.09): k=1-случай X_{T/2} = −(b+1)h(−p), p ≡ 3 mod 4.
-- ШАГ 1: редукция к половине периода (Миди + нечётный сдвиг знака).
-- Для p ≡ 3 mod 4: T = p−1 ≡ 2 mod 4, T = 2m, m НЕЧЁТНО (m = 2k+1).
-- ============================================================

-- sgn(i + 1) = −sgn(i)
theorem sgn_add_one (i : ℕ) : sgn (i + 1) = -sgn i := by
  unfold sgn
  rw [pow_add]
  norm_num

-- sgn(i + (2k+1)) = −sgn(i) (нечётный сдвиг меняет знак)
theorem sgn_add_two_mul_add_one (i k : ℕ) : sgn (i + (2 * k + 1)) = -sgn i := by
  rw [show i + (2 * k + 1) = i + 2 * k + 1 by omega]
  rw [sgn_add_one]
  rw [sgn_add_two_mul i k]

-- РЕДУКЦИЯ k=1: T = 2m (m = 2k+1 нечётно), Миди-комплемент d_{m+i} = (b−1)−d_i.
-- X_{T/2} := Σ_{i<2m} d_i·(−1)^i = Σ_{i<m} (−1)^i·(2·d_i − (b−1)).
theorem midy_reduce_k1 (b k : ℕ) (d : ℕ → ℕ) (hd : ∀ i, d i ≤ b - 1)
    (hcomp : ∀ i, i < 2 * k + 1 → d (2 * k + 1 + i) = b - 1 - d i) :
    (∑ i ∈ Finset.range (2 * (2 * k + 1)), (d i : ℤ) * sgn i)
      = ∑ i ∈ Finset.range (2 * k + 1), ((2 : ℤ) * (d i : ℤ) - ((b - 1 : ℕ) : ℤ)) * sgn i := by
  rw [show 2 * (2 * k + 1) = (2 * k + 1) + (2 * k + 1) by omega]
  rw [Finset.sum_range_add]
  have hsecond : (∑ i ∈ Finset.range (2 * k + 1), (d (2 * k + 1 + i) : ℤ) * sgn (2 * k + 1 + i))
      = ∑ i ∈ Finset.range (2 * k + 1), ((b - 1 - d i : ℕ) : ℤ) * (-sgn i) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hil : i < 2 * k + 1 := Finset.mem_range.mp hi
    rw [hcomp i hil]
    rw [show 2 * k + 1 + i = i + (2 * k + 1) by omega]
    rw [sgn_add_two_mul_add_one i k]
  rw [hsecond]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have hsum : ((b - 1 - d i : ℕ) : ℤ) = ((b - 1 : ℕ) : ℤ) - (d i : ℤ) := by
    have hn : d i ≤ b - 1 := hd i
    rw [← Nat.cast_sub hn]
  rw [hsum]
  ring

-- СВИДЕТЕЛЬСКИЙ ЭКЗЕМПЛЯР p=7, b=10: цифры 142857, X_3 = 1−4+2−8+5−7 = −11.
-- h(−7) = 1 (формула Дирихле — здесь как факт), (b+1) = 11 ⟹ X = −(b+1)·h(−7).
def d7 : ℕ → ℕ
  | 0 => 1
  | 1 => 4
  | 2 => 2
  | 3 => 8
  | 4 => 5
  | 5 => 7
  | _ => 0

theorem x_alt_p7 : (∑ i ∈ Finset.range 6, (d7 i : ℤ) * sgn i) = -11 := by
  norm_num [Finset.sum_range_succ, d7, sgn]

theorem midy_p7_hcomp : ∀ i, i < 3 → d7 (3 + i) = 10 - 1 - d7 i := by
  intro i hi
  interval_cases i <;> norm_num [d7]

-- h(−7) = 1 (формула Дирихле — отдельная тема),
-- свидетельская форма X_{T/2} = −(b+1)·h(−p) для p=7, b=10:
theorem x_alt_p7_class_number :
    (∑ i ∈ Finset.range 6, (d7 i : ℤ) * sgn i) = -((10 + 1 : ℕ) : ℤ) * 1 := by
  rw [x_alt_p7]
  norm_num
-- Сумма знаков по чётному числу членов = 0 (геометрическая прогрессия x = −1)
theorem sum_sgn_two_mul (k : ℕ) : (∑ i ∈ Finset.range (2 * k), sgn i) = 0 := by
  have hg := geom_sum_mul (x := (-1 : ℤ)) (n := 2 * k)
  have hz : (∑ i ∈ Finset.range (2 * k), sgn i) * ((-1 : ℤ) - 1) = 0 := by
    rw [show (∑ i ∈ Finset.range (2 * k), sgn i)
           = (∑ i ∈ Finset.range (2 * k), (-1 : ℤ) ^ i) by rfl]
    rw [hg]
    rw [show ((-1 : ℤ) ^ (2 * k)) = 1 by exact sgn_two_mul k]
    norm_num
  have hmul := mul_eq_zero.mp hz
  rcases hmul with hS | hneg
  · exact hS
  · norm_num at hneg

-- ГЛАВНАЯ ТЕОРЕМА (Миди-телескоп, Finset, любая база b):
-- X = Σ_{i < 4k} d_i·(−1)^i = 0 при Миди-комплементе d_{2k+i} = (b−1) − d_i.
theorem midy_telescope (b k : ℕ) (d : ℕ → ℕ)
    (hd : ∀ i, d i ≤ b - 1)
    (hcomp : ∀ i, i < 2 * k → d (2 * k + i) = b - 1 - d i) :
    (∑ i ∈ Finset.range (4 * k), (d i : ℤ) * sgn i) = 0 := by
  rw [show 4 * k = 2 * k + 2 * k by omega]
  rw [Finset.sum_range_add]
  -- вторая половина ⟹ комплемент первой
  have hsecond : (∑ i ∈ Finset.range (2 * k), (d (2 * k + i) : ℤ) * sgn (2 * k + i))
               = ∑ i ∈ Finset.range (2 * k), ((b - 1 - d i : ℕ) : ℤ) * sgn i := by
    apply Finset.sum_congr rfl
    intro i hi
    have hil : i < 2 * k := Finset.mem_range.mp hi
    rw [hcomp i hil]
    rw [show 2 * k + i = i + 2 * k by omega]
    rw [sgn_add_two_mul i k]
  rw [hsecond]
  -- сумма двух половин = сумма пар
  rw [← Finset.sum_add_distrib]
  -- каждая пара даёт (b−1)·sgn i
  have hnine : ∀ i, (d i : ℤ) * sgn i + ((b - 1 - d i : ℕ) : ℤ) * sgn i = ((b - 1 : ℕ) : ℤ) * sgn i := by
    intro i
    have hsumB : (d i : ℤ) + ((b - 1 - d i : ℕ) : ℤ) = (b - 1 : ℕ) := by
      have hn : d i + (b - 1 - d i) = b - 1 := Nat.add_sub_of_le (hd i)
      omega
    calc
      (d i : ℤ) * sgn i + ((b - 1 - d i : ℕ) : ℤ) * sgn i
          = ((d i : ℤ) + ((b - 1 - d i : ℕ) : ℤ)) * sgn i := by rw [add_mul]
      _ = ((b - 1 : ℕ) : ℤ) * sgn i := by rw [hsumB]
  rw [Finset.sum_congr rfl (fun i hi => hnine i)]
  rw [← Finset.mul_sum]
  rw [sum_sgn_two_mul k]
  norm_num
