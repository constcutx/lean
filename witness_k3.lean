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
# witness_k3.lean — численные свидетели k=3 (полные 3-рептенды, p ≡ 7 (mod 12), b = 10)

3-reptend: ord_10(p) = (p−1)/3, т.е. T = (p−1)/3 — длина периода дроби 1/p
(для p ≡ 7 (mod 12) имеем T ≡ 2 (mod 4), и знакопеременная сумма X_{T/2}
определена). Знакопеременная сумма цифр ПЕРИОДА
  X = Σ_{i<T} d_i·(−1)^i   (d_i — цифры 1/p после запятой)
связана с обобщённым числом Бернулли B₁,ψ₆ (ψ₆ — характер порядка 6 по mod p,
DFT-3, k=3) и классовым числом h₋(p) (сумма Дирихле, WitnessHminus.wh_hminus):
  X = (b+1)·(2·Re B₁,ψ₆ − h₋(p))/3,   т.е. при b = 10:  X = 11·(2·ReB − h₋)/3,
где Re B₁,ψ₆ = (3·X/11 + h₋)/2 (целое: 3·X + 11·h₋ делится на 22).

Свидетели (периоды проверены python-ом делением в столбик, num·p = 10^T − 1;
X, h₋ = −S(p)/p и ReB посчитаны python-ом ДО записи файла):
  p = 103: T =  34, X = −11, h₋ =  5, S_Dir = −515, ReB₁,ψ₆ =  1
  p = 127: T =  42, X = −33, h₋ =  5, S_Dir = −635, ReB₁,ψ₆ = −2
  p = 139: T =  46, X =  11, h₋ =  3, S_Dir = −417, ReB₁,ψ₆ =  3

(Все три p ≡ 7 (mod 12): 103 = 12·8+7, 127 = 12·10+7, 139 = 12·11+7;
ord_10(p) = (p−1)/3 проверено python-ом через порядок 10 по модулю p:
ord_10(103) = 34, ord_10(127) = 42, ord_10(139) = 46.)

Цифры периодов (повтор периода):
  1/103 = 0.(0097087378640776699029126213592233)                T =  34
  1/127 = 0.(007874015748031496062992125984251968503937)        T =  42
  1/139 = 0.(0071942446043165467625899280575539568345323741)    T =  46

Структура (namespace WitnessK3, префикс wk3_):
  • wk3_sgn — знак (−1)^i;  wk3_d103/d127/d139 — match-цифры периодов;
  • wk3_X103/X127/X139 — свидетели знакопеременных сумм (decide);
  • wk3_dirichletSum<p> — суммы Дирихле S(p) = Σ_{a<p} (a/p)·a (norm_num);
  • wk3_hminus<p> — значения h₋(p) = −S(p)/p (через WitnessHminus.wh_hminus);
  • wk3_ReB<p> — X = 11·(2·ReB − h₋)/3 с ЧИСЛАМИ r = ReB₁,ψ₆(p), h = h₋(p);
  • wk3_formula<p> — то же через WitnessHminus.wh_hminus p (h₋ из суммы Дирихле).

Все вычисления — decide (знакопеременные суммы цифр) и norm_num (суммы
Дирихле/значения h₋, как в witness_hminus2). БЕЗ sorry.
-/

namespace WitnessK3

noncomputable section

-- ============================================================
-- определения (самодостаточные копии, префикс wk3_)
-- ============================================================

/-- Знак: sgn i = (−1)^i -/
def wk3_sgn (i : ℕ) : ℤ := (-1 : ℤ) ^ i

-- ============================================================
-- простоты p = 103, 127, 139 (для численных вычислений legendreSym
-- в WitnessHminus.wh_dirichletSum / wh_hminus)
-- ============================================================

instance instPrime103 : Fact (Nat.Prime 103) := ⟨by norm_num⟩

instance instPrime127 : Fact (Nat.Prime 127) := ⟨by norm_num⟩

instance instPrime139 : Fact (Nat.Prime 139) := ⟨by norm_num⟩

-- ============================================================
-- цифры периодов 1/p (повтор периода; выписаны по делению в столбик,
-- проверены python-ом: num·p = 10^T − 1)
-- ============================================================

/-- Цифры периода 1/103 = 0.(0097087378640776699029126213592233) (T = 34 = (p−1)/3) -/
def wk3_d103 : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 9
  | 3 => 7
  | 4 => 0
  | 5 => 8
  | 6 => 7
  | 7 => 3
  | 8 => 7
  | 9 => 8
  | 10 => 6
  | 11 => 4
  | 12 => 0
  | 13 => 7
  | 14 => 7
  | 15 => 6
  | 16 => 6
  | 17 => 9
  | 18 => 9
  | 19 => 0
  | 20 => 2
  | 21 => 9
  | 22 => 1
  | 23 => 2
  | 24 => 6
  | 25 => 2
  | 26 => 1
  | 27 => 3
  | 28 => 5
  | 29 => 9
  | 30 => 2
  | 31 => 2
  | 32 => 3
  | 33 => 3
  | _ => 0

/-- Цифры периода 1/127 = 0.(007874015748031496062992125984251968503937) (T = 42 = (p−1)/3) -/
def wk3_d127 : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 7
  | 3 => 8
  | 4 => 7
  | 5 => 4
  | 6 => 0
  | 7 => 1
  | 8 => 5
  | 9 => 7
  | 10 => 4
  | 11 => 8
  | 12 => 0
  | 13 => 3
  | 14 => 1
  | 15 => 4
  | 16 => 9
  | 17 => 6
  | 18 => 0
  | 19 => 6
  | 20 => 2
  | 21 => 9
  | 22 => 9
  | 23 => 2
  | 24 => 1
  | 25 => 2
  | 26 => 5
  | 27 => 9
  | 28 => 8
  | 29 => 4
  | 30 => 2
  | 31 => 5
  | 32 => 1
  | 33 => 9
  | 34 => 6
  | 35 => 8
  | 36 => 5
  | 37 => 0
  | 38 => 3
  | 39 => 9
  | 40 => 3
  | 41 => 7
  | _ => 0

/-- Цифры периода 1/139 = 0.(0071942446043165467625899280575539568345323741) (T = 46 = (p−1)/3) -/
def wk3_d139 : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 7
  | 3 => 1
  | 4 => 9
  | 5 => 4
  | 6 => 2
  | 7 => 4
  | 8 => 4
  | 9 => 6
  | 10 => 0
  | 11 => 4
  | 12 => 3
  | 13 => 1
  | 14 => 6
  | 15 => 5
  | 16 => 4
  | 17 => 6
  | 18 => 7
  | 19 => 6
  | 20 => 2
  | 21 => 5
  | 22 => 8
  | 23 => 9
  | 24 => 9
  | 25 => 2
  | 26 => 8
  | 27 => 0
  | 28 => 5
  | 29 => 7
  | 30 => 5
  | 31 => 5
  | 32 => 3
  | 33 => 9
  | 34 => 5
  | 35 => 6
  | 36 => 8
  | 37 => 3
  | 38 => 4
  | 39 => 5
  | 40 => 3
  | 41 => 2
  | 42 => 3
  | 43 => 7
  | 44 => 4
  | 45 => 1
  | _ => 0

-- ============================================================
-- знакопеременные суммы цифр периода (X = Σ_{i<T} d_i·(−1)^i)
-- ============================================================

/-- p = 103: T = 34: X = −11 (численно проверено python-ом). -/
theorem wk3_X103 : (∑ i ∈ Finset.range 34, (wk3_d103 i : ℤ) * wk3_sgn i) = -11 := by
  decide

/-- p = 127: T = 42: X = −33 (численно проверено python-ом). -/
theorem wk3_X127 : (∑ i ∈ Finset.range 42, (wk3_d127 i : ℤ) * wk3_sgn i) = -33 := by
  decide

/-- p = 139: T = 46: X = 11 (численно проверено python-ом). -/
theorem wk3_X139 : (∑ i ∈ Finset.range 46, (wk3_d139 i : ℤ) * wk3_sgn i) = 11 := by
  decide

-- ============================================================
-- суммы Дирихле: S(103) = −515, S(127) = −635, S(139) = −417
-- (через WitnessHminus.wh_dirichletSum; norm_num считает legendreSym p a
-- для числовых p, a — как в witness_hminus2)
-- ============================================================

theorem wk3_dirichletSum103 : WitnessHminus.wh_dirichletSum 103 = -515 := by
  norm_num [WitnessHminus.wh_dirichletSum, Finset.sum_range_succ]

theorem wk3_dirichletSum127 : WitnessHminus.wh_dirichletSum 127 = -635 := by
  norm_num [WitnessHminus.wh_dirichletSum, Finset.sum_range_succ]

theorem wk3_dirichletSum139 : WitnessHminus.wh_dirichletSum 139 = -417 := by
  norm_num [WitnessHminus.wh_dirichletSum, Finset.sum_range_succ]

-- ============================================================
-- h₋(p): h₋(103) = 5, h₋(127) = 5, h₋(139) = 3  (h₋(p) = −S_Dir(p)/p)
-- ============================================================

theorem wk3_hminus103 : WitnessHminus.wh_hminus 103 = 5 := by
  unfold WitnessHminus.wh_hminus
  rw [wk3_dirichletSum103]
  norm_num

theorem wk3_hminus127 : WitnessHminus.wh_hminus 127 = 5 := by
  unfold WitnessHminus.wh_hminus
  rw [wk3_dirichletSum127]
  norm_num

theorem wk3_hminus139 : WitnessHminus.wh_hminus 139 = 3 := by
  unfold WitnessHminus.wh_hminus
  rw [wk3_dirichletSum139]
  norm_num

-- ============================================================
-- ФОРМУЛА: X = (b+1)·(2·ReB − h₋)/3 при b = 10, т.е. X = 11·(2·ReB − h₋)/3
-- Численная запись: ReB₁,ψ₆(p) и h₋(p) подставлены числами (python):
--   p = 103: r = 1,  h = 5: 11·(2·1 − 5)/3   = 11·(−3)/3 = −11
--   p = 127: r = −2, h = 5: 11·(2·(−2) − 5)/3 = 11·(−9)/3 = −33
--   p = 139: r = 3,  h = 3: 11·(2·3 − 3)/3   = 11·3/3   =  11
-- ============================================================

/-- p = 103: X = 11·(2·ReB₁,ψ₆(103) − h₋(103))/3 = 11·(2·1 − 5)/3 = −11. -/
theorem wk3_ReB103 :
    (∑ i ∈ Finset.range 34, (wk3_d103 i : ℤ) * wk3_sgn i) = (11 : ℤ) * (2 * 1 - 5) / 3 := by
  rw [wk3_X103]
  norm_num

/-- p = 127: X = 11·(2·ReB₁,ψ₆(127) − h₋(127))/3 = 11·(2·(−2) − 5)/3 = −33. -/
theorem wk3_ReB127 :
    (∑ i ∈ Finset.range 42, (wk3_d127 i : ℤ) * wk3_sgn i) = (11 : ℤ) * (2 * (-2) - 5) / 3 := by
  rw [wk3_X127]
  norm_num

/-- p = 139: X = 11·(2·ReB₁,ψ₆(139) − h₋(139))/3 = 11·(2·3 − 3)/3 = 11. -/
theorem wk3_ReB139 :
    (∑ i ∈ Finset.range 46, (wk3_d139 i : ℤ) * wk3_sgn i) = (11 : ℤ) * (2 * 3 - 3) / 3 := by
  rw [wk3_X139]
  norm_num

-- ============================================================
-- та же формула с h₋ из суммы Дирихле (WitnessHminus.wh_hminus p)
-- ============================================================

/-- p = 103: X = 11·(2·1 − h₋(103))/3, h₋(103) = 5 (из суммы Дирихле). -/
theorem wk3_formula103 :
    (∑ i ∈ Finset.range 34, (wk3_d103 i : ℤ) * wk3_sgn i)
      = (11 : ℤ) * (2 * 1 - WitnessHminus.wh_hminus 103) / 3 := by
  rw [wk3_X103, wk3_hminus103]
  norm_num

/-- p = 127: X = 11·(2·(−2) − h₋(127))/3, h₋(127) = 5 (из суммы Дирихле). -/
theorem wk3_formula127 :
    (∑ i ∈ Finset.range 42, (wk3_d127 i : ℤ) * wk3_sgn i)
      = (11 : ℤ) * (2 * (-2) - WitnessHminus.wh_hminus 127) / 3 := by
  rw [wk3_X127, wk3_hminus127]
  norm_num

/-- p = 139: X = 11·(2·3 − h₋(139))/3, h₋(139) = 3 (из суммы Дирихле). -/
theorem wk3_formula139 :
    (∑ i ∈ Finset.range 46, (wk3_d139 i : ℤ) * wk3_sgn i)
      = (11 : ℤ) * (2 * 3 - WitnessHminus.wh_hminus 139) / 3 := by
  rw [wk3_X139, wk3_hminus139]
  norm_num

end

end WitnessK3
