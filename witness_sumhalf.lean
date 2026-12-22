import Mathlib
import witness_half
import midy_general
import witness_hminus

set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

/-!
# witness_sumhalf.lean — СУММА ЦИФР half-периода 1/p (Theorem 1, Girstmair arXiv:2606.29930, m = 1)

Пусть l = T = (p−1)/2 — порядок b по модулю p (half-reptend, m = 1), S = Σ_{j<T} c_j —
сумма цифр периода дроби 1/p. Theorem 1 работы (m = 1, χ₁ — символ Лежандра mod p,
[B_{χ}]₀ — «нулевая» компонента обобщённого числа Бернулли):

  • p ≡ 1 (mod 4)   ⟹  S = (b−1)·(p−1)/4 = (b−1)·T/2    [случай 2^{m+1} = 4 | p−1];
  • p ≡ 3 (mod 4)   ⟹  S = (b−1)·(p−1)/4 + (b−1)·[B_{χ₁}]₀/2.

Во втором случае (p−1)/4 = T/2 — полуцелое, а поправка [B_{χ₁}]₀ = B_{χ₁} (характер
порядка 2 веществен) = (1/p)·Σ_{k<p} k·(k/p) = −h₋(p), где h₋ — наша сумма Дирихле
(WitnessHminus.wh_hminus, h₋(p) = h(−p)). Итог: S = (b−1)·(T − h₋(p))/2 (поправка
Girstmair'а: для p ≡ 3 (mod 4) половинки НЕ комплементарны — T нечётно — и равномерность
нарушается ровно на h₋).

Содержание файла (namespace WitnessSumHalf, префикс wsh_):
  1. ФОРМАЛЬНАЯ ЛЕММА КОМПЛЕМЕНТА wsh_sum_complement: если вторая половина периода —
     поразрядный комплемент первой (d_{m+i} = (b−1) − d_i для i < m), то
     Σ_{i<2m} d_i = m·(b−1)  (в ℤ).  [поразрядный комплемент d_{m+i} = b−1−d_i
     для half-периода выводится из r_{m+i} = p − r_i — см. MidyGeneral.mg_complement;
     здесь лемма чистая, на произвольных цифрах d]
  2. Свидетели (а), p ≡ 5 (mod 8) (T = (p−1)/2 чётно; цифры периода 1/p — комплемент
     половинок, b = 10):  S = 9·T/2:
       p =  13: T =   6 → S =  27      p = 373: T = 186 → S = 837
       p = 157: T =  78 → S = 351      p = 557: T = 278 → S = 1251
       p = 197: T =  98 → S = 441
       p = 293: T = 146 → S = 657
     (цифры — готовые match-функции WitnessHalf.whf_d13/d157/d197/d293/d373/d557,
     периоды проверены python-ом: num·p = 10^T − 1 и комплемент половинок).
  3. Свидетели (б), p ≡ 3 (mod 4) (T нечётно; b = 10): S = 9·(T − h₋(p))/2:
       p = 31: T = 15, период 1/31 = 0.(032258064516129), h₋(31) = 3
               → S = 9·(15−3)/2 = 54
       p = 43: T = 21, период 1/43 = 0.(023255813953488372093), h₋(43) = 1
               → S = 9·(21−1)/2 = 90
     (h₋ — общая функция WitnessHminus.wh_hminus; значения h₋(31) = 3, h₋(43) = 1
     получены из сумм Дирихле norm_num-ом: S_Dir(31) = −93, S_Dir(43) = −43.)

Все вычисления — decide (длинные суммы, как в witness_half) и norm_num
(суммы Дирихле/значения h₋ — как в witness_hminus2). БЕЗ sorry.
-/

namespace WitnessSumHalf

noncomputable section

open scoped BigOperators

-- ============================================================
-- 1. ФОРМАЛЬНАЯ ЛЕММА КОМПЛЕМЕНТА (чистая, произвольные цифры d : ℕ → ℕ)
-- ============================================================

/-- Если вторая половина набора цифр — поразрядный комплемент первой
(d_{m+i} = (b−1) − d_i для всех i < m; цифры d_i ≤ b−1), то сумма ВСЕГО набора
Σ_{i<2m} d_i равна m·(b−1) (в ℤ). Для half-периода (T = 2m = (p−1)/2, p ≡ 1 mod 4)
это S = T·(b−1)/2. Доказательство: split Σ_{i<2m} = Σ_{i<m} + Σ_{m≤i<2m}
(sum_range_add), переиндексация второй половинки (i = m+j), подстановка комплемента
и сокращение d_j + (b−1−d_j) = b−1. -/
theorem wsh_sum_complement (b m : ℕ) (d : ℕ → ℕ) (hb1 : 1 ≤ b)
    (hd : ∀ i, i < m → d i ≤ b - 1)
    (hcomp : ∀ i, i < m → d (m + i) = b - 1 - d i) :
    (∑ i ∈ Finset.range (2 * m), (d i : ℤ)) = (m : ℤ) * ((b : ℤ) - 1) := by
  rw [two_mul]
  rw [Finset.sum_range_add]
  rw [← Finset.sum_add_distrib]
  trans (∑ i ∈ Finset.range m, (((b : ℤ) - 1)))
  · apply Finset.sum_congr rfl
    intro i hi
    have him : i < m := Finset.mem_range.mp hi
    have hcast : ((b - 1 - d i : ℕ) : ℤ) = ((b : ℤ) - 1) - (d i : ℤ) := by
      rw [Nat.cast_sub (hd i him)]
      rw [Nat.cast_sub hb1]
      ring
    calc
      (d i : ℤ) + (d (m + i) : ℤ) = (d i : ℤ) + ((b - 1 - d i : ℕ) : ℤ) := by
            rw [hcomp i him]
      _ = (d i : ℤ) + (((b : ℤ) - 1) - (d i : ℤ)) := by rw [hcast]
      _ = (b : ℤ) - 1 := by ring
  · rw [Finset.sum_const, Finset.card_range]
    simp

-- ============================================================
-- 2. Свидетели (а): p ≡ 5 (mod 8), b = 10, S = Σ_{i<T} d_i = 9·T/2
--    (цифры — WitnessHalf.whf_d13/d157/d197/d293/d373/d557, T = (p−1)/2)
-- ============================================================

/-- p = 13: период 1/13 = 0.(076923), T = 6: S = 0+7+6+9+2+3 = 27 = 9·6/2. -/
theorem wsh_S13 :
    (∑ i ∈ Finset.range 6, (WitnessHalf.whf_d13 i : ℤ)) = 27 := by
  decide

/-- p = 157: T = 78: S = 351 = 9·78/2. -/
theorem wsh_S157 :
    (∑ i ∈ Finset.range 78, (WitnessHalf.whf_d157 i : ℤ)) = 351 := by
  decide

/-- p = 197: T = 98: S = 441 = 9·98/2. -/
theorem wsh_S197 :
    (∑ i ∈ Finset.range 98, (WitnessHalf.whf_d197 i : ℤ)) = 441 := by
  decide

/-- p = 293: T = 146: S = 657 = 9·146/2. -/
theorem wsh_S293 :
    (∑ i ∈ Finset.range 146, (WitnessHalf.whf_d293 i : ℤ)) = 657 := by
  decide

/-- p = 373: T = 186: S = 837 = 9·186/2. -/
theorem wsh_S373 :
    (∑ i ∈ Finset.range 186, (WitnessHalf.whf_d373 i : ℤ)) = 837 := by
  decide

/-- p = 557: T = 278: S = 1251 = 9·278/2. -/
theorem wsh_S557 :
    (∑ i ∈ Finset.range 278, (WitnessHalf.whf_d557 i : ℤ)) = 1251 := by
  decide

-- ============================================================
-- 2б. Демонстрация формальной леммы на p = 13: половинки периода 1/13
--     (m = 3 = T/2) комплементарны (d_{3+i} = 9 − d_i), откуда
--     Σ_{i<6} d_i = m·(b−1) = 3·9 = 27.
-- ============================================================

/-- Цифры периода 1/13 ограничены: d_i ≤ 9 = b−1 при i < 3 (= m). -/
theorem wsh_d13_le9 : ∀ i, i < 3 → WitnessHalf.whf_d13 i ≤ 9 := by
  intro i hi
  interval_cases i <;> decide

/-- Половинки периода 1/13 комплементарны: d_{3+i} = 10−1−d_i = 9−d_i при i < 3. -/
theorem wsh_d13_complement :
    ∀ i, i < 3 → WitnessHalf.whf_d13 (3 + i) = 10 - 1 - WitnessHalf.whf_d13 i := by
  intro i hi
  interval_cases i <;> decide

/-- p = 13 по формальной лемме комплемента: Σ_{i<6} d_i = 3·(10−1) = 27. -/
theorem wsh_S13_of_complement :
    (∑ i ∈ Finset.range 6, (WitnessHalf.whf_d13 i : ℤ)) = (3 : ℤ) * ((10 : ℤ) - 1) := by
  exact wsh_sum_complement 10 3 WitnessHalf.whf_d13 (by norm_num) wsh_d13_le9
    wsh_d13_complement

-- ============================================================
-- 3. Свидетели (б): p ≡ 3 (mod 4), b = 10, S = 9·(T − h₋(p))/2
--    простоты p = 31, 43 (для norm_num-вычислений символа Лежандра)
-- ============================================================

instance instPrime31 : Fact (Nat.Prime 31) := ⟨by norm_num⟩

instance instPrime43 : Fact (Nat.Prime 43) := ⟨by norm_num⟩

-- ============================================================
-- цифры периодов 1/p (повтор периода; выписаны делением в столбик,
-- проверены python-ом: num·p = 10^T − 1)
-- ============================================================

/-- Цифры периода 1/31 = 0.(032258064516129) (T = 15 = (p−1)/2) -/
def wsh_d31 : ℕ → ℕ
  | 0 => 0
  | 1 => 3
  | 2 => 2
  | 3 => 2
  | 4 => 5
  | 5 => 8
  | 6 => 0
  | 7 => 6
  | 8 => 4
  | 9 => 5
  | 10 => 1
  | 11 => 6
  | 12 => 1
  | 13 => 2
  | 14 => 9
  | _ => 0

/-- Цифры периода 1/43 = 0.(023255813953488372093) (T = 21 = (p−1)/2) -/
def wsh_d43 : ℕ → ℕ
  | 0 => 0
  | 1 => 2
  | 2 => 3
  | 3 => 2
  | 4 => 5
  | 5 => 5
  | 6 => 8
  | 7 => 1
  | 8 => 3
  | 9 => 9
  | 10 => 5
  | 11 => 3
  | 12 => 4
  | 13 => 8
  | 14 => 8
  | 15 => 3
  | 16 => 7
  | 17 => 2
  | 18 => 0
  | 19 => 9
  | 20 => 3
  | _ => 0

-- ============================================================
-- суммы цифр периода: S = Σ_{i<T} d_i
-- ============================================================

/-- p = 31: T = 15: S = 54 = 9·(15−3)/2 (h₋ = 3). -/
theorem wsh_S31 :
    (∑ i ∈ Finset.range 15, (wsh_d31 i : ℤ)) = 54 := by
  decide

/-- p = 43: T = 21: S = 90 = 9·(21−1)/2 (h₋ = 1). -/
theorem wsh_S43 :
    (∑ i ∈ Finset.range 21, (wsh_d43 i : ℤ)) = 90 := by
  decide

-- ============================================================
-- суммы Дирихле: S_Dir(31) = Σ_{a<31} (a/31)·a = −93,
--                 S_Dir(43) = Σ_{a<43} (a/43)·a = −43
-- ============================================================

theorem wsh_dirichletSum31 : WitnessHminus.wh_dirichletSum 31 = -93 := by
  norm_num [WitnessHminus.wh_dirichletSum, Finset.sum_range_succ]

theorem wsh_dirichletSum43 : WitnessHminus.wh_dirichletSum 43 = -43 := by
  norm_num [WitnessHminus.wh_dirichletSum, Finset.sum_range_succ]

-- ============================================================
-- h₋(p): h₋(31) = 3, h₋(43) = 1  (h₋(p) = −S_Dir(p)/p = h(−p))
-- ============================================================

theorem wsh_hminus31 : WitnessHminus.wh_hminus 31 = 3 := by
  unfold WitnessHminus.wh_hminus
  rw [wsh_dirichletSum31]
  norm_num

theorem wsh_hminus43 : WitnessHminus.wh_hminus 43 = 1 := by
  unfold WitnessHminus.wh_hminus
  rw [wsh_dirichletSum43]
  norm_num

-- ============================================================
-- ФОРМУЛА (б): S = (b−1)·(T − h₋(p))/2 при b = 10 (поправка Girstmair'а)
-- ============================================================

/-- p = 31: S = 9·(15 − h₋(31))/2 = 9·12/2 = 54, где h₋(31) = 3. -/
theorem wsh_S31_hminus :
    (∑ i ∈ Finset.range 15, (wsh_d31 i : ℤ))
      = ((10 : ℤ) - 1) * ((15 : ℤ) - WitnessHminus.wh_hminus 31) / 2 := by
  rw [wsh_S31, wsh_hminus31]
  norm_num

/-- p = 43: S = 9·(21 − h₋(43))/2 = 9·20/2 = 90, где h₋(43) = 1. -/
theorem wsh_S43_hminus :
    (∑ i ∈ Finset.range 21, (wsh_d43 i : ℤ))
      = ((10 : ℤ) - 1) * ((21 : ℤ) - WitnessHminus.wh_hminus 43) / 2 := by
  rw [wsh_S43, wsh_hminus43]
  norm_num

/-- Численная запись (h₋ = 3 подставлено): S = (10−1)·(15−3)/2 = 54. -/
theorem wsh_S31_h :
    (∑ i ∈ Finset.range 15, (wsh_d31 i : ℤ))
      = ((10 : ℤ) - 1) * ((15 : ℤ) - 3) / 2 := by
  rw [wsh_S31]
  norm_num

/-- Численная запись (h₋ = 1 подставлено): S = (10−1)·(21−1)/2 = 90. -/
theorem wsh_S43_h :
    (∑ i ∈ Finset.range 21, (wsh_d43 i : ℤ))
      = ((10 : ℤ) - 1) * ((21 : ℤ) - 1) / 2 := by
  rw [wsh_S43]
  norm_num

end

end WitnessSumHalf
