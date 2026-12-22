import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import witness_hminus

set_option maxHeartbeats 3000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1000

/-!
# witness_k3_other.lean — численные свидетели k=3 (полные 3-рептенды, p ≡ 7 (mod 12))
в ДРУГИХ БАЗАХ: b = 2 и b = 3

Аналог witness_k3.lean (b = 10) для оснований b = 2, 3. 3-reptend:
ord_b(p) = (p−1)/3, т.е. T = (p−1)/3 — длина периода дроби 1/p в базе b.
Для p ≡ 7 (mod 12) имеем T ≡ 2 (mod 4) — чётно, знакопеременная сумма цифр
периода X = Σ_{i<T} d_i·(−1)^i связана с обобщённым числом Бернулли B₁,ψ₆
(ψ₆ — характер порядка 6 по mod p, DFT-3, k=3) и классовым числом h₋(p):
  X = (b+1)·(2·Re B₁,ψ₆ − h₋(p))/3,   где h₋(p) — сумма Дирихле
(WitnessHminus.wh_hminus: h₋(p) = −S(p)/p, S(p) = Σ_{a<p} (a/p)·a), а
Re B₁,ψ₆ = (3·X/(b+1) + h₋)/2 — целое (проверено python-ом: (b+1) | 3·X
и чётность (3·X/(b+1) + h₋)). Численно (b+1 подставлено):
  b = 2: X = 3·(2·ReB − h₋)/3 = 2·ReB − h₋
  b = 3: X = 4·(2·ReB − h₋)/3

Свидетели (периоды проверены python-ом делением в столбик: num·p = b^T − 1;
X, h₋ = −S(p)/p и ReB посчитаны python-ом ДО записи файла):
  b = 2: p =  43: T = 14, X = −3, h₋ = 1, S_Dir =  −43, ReB₁,ψ₆ = −1
  b = 3: p =  67: T = 22, X = −4, h₋ = 1, S_Dir =  −67, ReB₁,ψ₆ = −1
         p = 103: T = 34, X = −4, h₋ = 5, S_Dir = −515, ReB₁,ψ₆ =  1
         p = 151: T = 50, X = −4, h₋ = 7, S_Dir = −1057, ReB₁,ψ₆ =  2

(Все p ≡ 7 (mod 12): 43 = 12·3+7, 67 = 12·5+7, 103 = 12·8+7, 151 = 12·12+7;
ord_b(p) = (p−1)/3 проверено python-ом: это ПЕРВЫЕ такие p с T < 80:
  b = 2: p < 1000 даёт только p = 43 при T = (p−1)/3 < 80 (следующие 283, 307,
         499, ... имеют T ≥ 94); p = 127 не годится: ord_2(127) = 7 ≠ 42.
  b = 3: p = 67, 103, 151 (T = 22, 34, 50); следующие 367, 439, ... — T ≥ 122.)

Цифры периодов (повтор периода; b-ичные):
  1/43  = 0.(00000101111101)₂            T = 14   (2^14 − 1 = 16383 = 43·381)
  1/67  = 0.(0001012122022212101002)₃    T = 22
  1/103 = 0.(0000210020021212022220122022010102)₃   T = 34
  1/151 = 0.(00001121110011021212102102222110111221120101012012)₃  T = 50

Структура (namespace WitnessK3Other, префикс w3o_):
  • w3o_sgn — знак (−1)^i;  w3o_d2_43/d3_67/d3_103/d3_151 — match-цифры периодов;
  • w3o_X2_43/X3_67/X3_103/X3_151 — свидетели знакопеременных сумм (decide);
  • w3o_dirichletSum43/67/103/151 — суммы Дирихле S(p) = Σ_{a<p} (a/p)·a (norm_num);
  • w3o_hminus43/67/103/151 — значения h₋(p) = −S(p)/p (через WitnessHminus.wh_hminus);
  • w3o_ReB<p> — X = (b+1)·(2·ReB − h₋)/3 с ЧИСЛАМИ r = ReB₁,ψ₆(p), h = h₋(p)
    (b = 2: X = 3·(2r−h)/3 = 2r−h;  b = 3: X = 4·(2r−h)/3);
  • w3o_formula<p> — то же через WitnessHminus.wh_hminus p (h₋ из суммы Дирихле).

Все вычисления — decide (знакопеременные суммы цифр) и norm_num (суммы
Дирихле/значения h₋, как в witness_k3/witness_hminus2). БЕЗ sorry.
-/

namespace WitnessK3Other

noncomputable section

-- ============================================================
-- определения (самодостаточные копии, префикс w3o_)
-- ============================================================

/-- Знак: sgn i = (−1)^i -/
def w3o_sgn (i : ℕ) : ℤ := (-1 : ℤ) ^ i

-- ============================================================
-- простоты p = 43, 67, 103, 151 (для численных вычислений legendreSym
-- в WitnessHminus.wh_dirichletSum / wh_hminus)
-- ============================================================

instance instPrime43 : Fact (Nat.Prime 43) := ⟨by norm_num⟩

instance instPrime67 : Fact (Nat.Prime 67) := ⟨by norm_num⟩

instance instPrime103 : Fact (Nat.Prime 103) := ⟨by norm_num⟩

instance instPrime151 : Fact (Nat.Prime 151) := ⟨by norm_num⟩

-- ============================================================
-- цифры периодов 1/p (повтор периода; выписаны по делению в столбик,
-- проверены python-ом: num·p = b^T − 1)
-- ============================================================

/-- Цифры периода 1/43 в базе 2: 0.(00000101111101)₂ (T = 14 = (p−1)/3);
381 = (2^14−1)/43, 381 = 101111101₂ = 14 бит: 00000101111101₂. -/
def w3o_d2_43 : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 1
  | 6 => 0
  | 7 => 1
  | 8 => 1
  | 9 => 1
  | 10 => 1
  | 11 => 1
  | 12 => 0
  | 13 => 1
  | _ => 0

/-- Цифры периода 1/67 в базе 3: 0.(0001012122022212101002)₃ (T = 22 = (p−1)/3) -/
def w3o_d3_67 : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 1
  | 4 => 0
  | 5 => 1
  | 6 => 2
  | 7 => 1
  | 8 => 2
  | 9 => 2
  | 10 => 0
  | 11 => 2
  | 12 => 2
  | 13 => 2
  | 14 => 1
  | 15 => 2
  | 16 => 1
  | 17 => 0
  | 18 => 1
  | 19 => 0
  | 20 => 0
  | 21 => 2
  | _ => 0

/-- Цифры периода 1/103 в базе 3: 0.(0000210020021212022220122022010102)₃
(T = 34 = (p−1)/3) -/
def w3o_d3_103 : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 2
  | 5 => 1
  | 6 => 0
  | 7 => 0
  | 8 => 2
  | 9 => 0
  | 10 => 0
  | 11 => 2
  | 12 => 1
  | 13 => 2
  | 14 => 1
  | 15 => 2
  | 16 => 0
  | 17 => 2
  | 18 => 2
  | 19 => 2
  | 20 => 2
  | 21 => 0
  | 22 => 1
  | 23 => 2
  | 24 => 2
  | 25 => 0
  | 26 => 2
  | 27 => 2
  | 28 => 0
  | 29 => 1
  | 30 => 0
  | 31 => 1
  | 32 => 0
  | 33 => 2
  | _ => 0

/-- Цифры периода 1/151 в базе 3:
0.(00001121110011021212102102222110111221120101012012)₃ (T = 50 = (p−1)/3) -/
def w3o_d3_151 : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 1
  | 5 => 1
  | 6 => 2
  | 7 => 1
  | 8 => 1
  | 9 => 1
  | 10 => 0
  | 11 => 0
  | 12 => 1
  | 13 => 1
  | 14 => 0
  | 15 => 2
  | 16 => 1
  | 17 => 2
  | 18 => 1
  | 19 => 2
  | 20 => 1
  | 21 => 0
  | 22 => 2
  | 23 => 1
  | 24 => 0
  | 25 => 2
  | 26 => 2
  | 27 => 2
  | 28 => 2
  | 29 => 1
  | 30 => 1
  | 31 => 0
  | 32 => 1
  | 33 => 1
  | 34 => 1
  | 35 => 2
  | 36 => 2
  | 37 => 1
  | 38 => 1
  | 39 => 2
  | 40 => 0
  | 41 => 1
  | 42 => 0
  | 43 => 1
  | 44 => 0
  | 45 => 1
  | 46 => 2
  | 47 => 0
  | 48 => 1
  | 49 => 2
  | _ => 0

-- ============================================================
-- знакопеременные суммы цифр периода (X = Σ_{i<T} d_i·(−1)^i)
-- ============================================================

/-- b = 2, p = 43: T = 14: X = −3 (численно проверено python-ом). -/
theorem w3o_X2_43 : (∑ i ∈ Finset.range 14, (w3o_d2_43 i : ℤ) * w3o_sgn i) = -3 := by
  decide

/-- b = 3, p = 67: T = 22: X = −4 (численно проверено python-ом). -/
theorem w3o_X3_67 : (∑ i ∈ Finset.range 22, (w3o_d3_67 i : ℤ) * w3o_sgn i) = -4 := by
  decide

/-- b = 3, p = 103: T = 34: X = −4 (численно проверено python-ом). -/
theorem w3o_X3_103 : (∑ i ∈ Finset.range 34, (w3o_d3_103 i : ℤ) * w3o_sgn i) = -4 := by
  decide

/-- b = 3, p = 151: T = 50: X = −4 (численно проверено python-ом). -/
theorem w3o_X3_151 : (∑ i ∈ Finset.range 50, (w3o_d3_151 i : ℤ) * w3o_sgn i) = -4 := by
  decide

-- ============================================================
-- суммы Дирихле: S(43) = −43, S(67) = −67, S(103) = −515, S(151) = −1057
-- (через WitnessHminus.wh_dirichletSum; norm_num считает legendreSym p a
-- для числовых p, a — как в witness_k3)
-- ============================================================

theorem w3o_dirichletSum43 : WitnessHminus.wh_dirichletSum 43 = -43 := by
  norm_num [WitnessHminus.wh_dirichletSum, Finset.sum_range_succ]

theorem w3o_dirichletSum67 : WitnessHminus.wh_dirichletSum 67 = -67 := by
  norm_num [WitnessHminus.wh_dirichletSum, Finset.sum_range_succ]

theorem w3o_dirichletSum103 : WitnessHminus.wh_dirichletSum 103 = -515 := by
  norm_num [WitnessHminus.wh_dirichletSum, Finset.sum_range_succ]

theorem w3o_dirichletSum151 : WitnessHminus.wh_dirichletSum 151 = -1057 := by
  norm_num [WitnessHminus.wh_dirichletSum, Finset.sum_range_succ]

-- ============================================================
-- h₋(p): h₋(43) = 1, h₋(67) = 1, h₋(103) = 5, h₋(151) = 7  (h₋(p) = −S_Dir(p)/p)
-- ============================================================

theorem w3o_hminus43 : WitnessHminus.wh_hminus 43 = 1 := by
  unfold WitnessHminus.wh_hminus
  rw [w3o_dirichletSum43]
  norm_num

theorem w3o_hminus67 : WitnessHminus.wh_hminus 67 = 1 := by
  unfold WitnessHminus.wh_hminus
  rw [w3o_dirichletSum67]
  norm_num

theorem w3o_hminus103 : WitnessHminus.wh_hminus 103 = 5 := by
  unfold WitnessHminus.wh_hminus
  rw [w3o_dirichletSum103]
  norm_num

theorem w3o_hminus151 : WitnessHminus.wh_hminus 151 = 7 := by
  unfold WitnessHminus.wh_hminus
  rw [w3o_dirichletSum151]
  norm_num

-- ============================================================
-- ФОРМУЛА: X = (b+1)·(2·ReB − h₋)/3
--   b = 2: X = 3·(2·ReB − h₋)/3 = 2·ReB − h₋
--   b = 3: X = 4·(2·ReB − h₋)/3
-- Численная запись: ReB₁,ψ₆(p) и h₋(p) подставлены числами (python):
--   b=2, p =  43: r = −1, h = 1: 3·(2·(−1) − 1)/3   = −9/3   = −3
--   b=3, p =  67: r = −1, h = 1: 4·(2·(−1) − 1)/3   = −12/3  = −4
--   b=3, p = 103: r =  1, h = 5: 4·(2·1 − 5)/3      = −12/3  = −4
--   b=3, p = 151: r =  2, h = 7: 4·(2·2 − 7)/3      = −12/3  = −4
-- ============================================================

/-- b = 2, p = 43: X = 3·(2·ReB₁,ψ₆(43) − h₋(43))/3 = 3·(2·(−1) − 1)/3 = −3
(= 2·ReB₁,ψ₆ − h₋ = −2 − 1 = −3). -/
theorem w3o_ReB2_43 :
    (∑ i ∈ Finset.range 14, (w3o_d2_43 i : ℤ) * w3o_sgn i) = (3 : ℤ) * (2 * (-1) - 1) / 3 := by
  rw [w3o_X2_43]
  norm_num

/-- b = 3, p = 67: X = 4·(2·ReB₁,ψ₆(67) − h₋(67))/3 = 4·(2·(−1) − 1)/3 = −4. -/
theorem w3o_ReB3_67 :
    (∑ i ∈ Finset.range 22, (w3o_d3_67 i : ℤ) * w3o_sgn i) = (4 : ℤ) * (2 * (-1) - 1) / 3 := by
  rw [w3o_X3_67]
  norm_num

/-- b = 3, p = 103: X = 4·(2·ReB₁,ψ₆(103) − h₋(103))/3 = 4·(2·1 − 5)/3 = −4. -/
theorem w3o_ReB3_103 :
    (∑ i ∈ Finset.range 34, (w3o_d3_103 i : ℤ) * w3o_sgn i) = (4 : ℤ) * (2 * 1 - 5) / 3 := by
  rw [w3o_X3_103]
  norm_num

/-- b = 3, p = 151: X = 4·(2·ReB₁,ψ₆(151) − h₋(151))/3 = 4·(2·2 − 7)/3 = −4. -/
theorem w3o_ReB3_151 :
    (∑ i ∈ Finset.range 50, (w3o_d3_151 i : ℤ) * w3o_sgn i) = (4 : ℤ) * (2 * 2 - 7) / 3 := by
  rw [w3o_X3_151]
  norm_num

-- ============================================================
-- та же формула с h₋ из суммы Дирихле (WitnessHminus.wh_hminus p)
-- ============================================================

/-- b = 2, p = 43: X = 3·(2·(−1) − h₋(43))/3, h₋(43) = 1 (из суммы Дирихле). -/
theorem w3o_formula2_43 :
    (∑ i ∈ Finset.range 14, (w3o_d2_43 i : ℤ) * w3o_sgn i)
      = (3 : ℤ) * (2 * (-1) - WitnessHminus.wh_hminus 43) / 3 := by
  rw [w3o_X2_43, w3o_hminus43]
  norm_num

/-- b = 3, p = 67: X = 4·(2·(−1) − h₋(67))/3, h₋(67) = 1 (из суммы Дирихле). -/
theorem w3o_formula3_67 :
    (∑ i ∈ Finset.range 22, (w3o_d3_67 i : ℤ) * w3o_sgn i)
      = (4 : ℤ) * (2 * (-1) - WitnessHminus.wh_hminus 67) / 3 := by
  rw [w3o_X3_67, w3o_hminus67]
  norm_num

/-- b = 3, p = 103: X = 4·(2·1 − h₋(103))/3, h₋(103) = 5 (из суммы Дирихле). -/
theorem w3o_formula3_103 :
    (∑ i ∈ Finset.range 34, (w3o_d3_103 i : ℤ) * w3o_sgn i)
      = (4 : ℤ) * (2 * 1 - WitnessHminus.wh_hminus 103) / 3 := by
  rw [w3o_X3_103, w3o_hminus103]
  norm_num

/-- b = 3, p = 151: X = 4·(2·2 − h₋(151))/3, h₋(151) = 7 (из суммы Дирихле). -/
theorem w3o_formula3_151 :
    (∑ i ∈ Finset.range 50, (w3o_d3_151 i : ℤ) * w3o_sgn i)
      = (4 : ℤ) * (2 * 2 - WitnessHminus.wh_hminus 151) / 3 := by
  rw [w3o_X3_151, w3o_hminus151]
  norm_num

end

end WitnessK3Other
