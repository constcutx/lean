import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# witness_hminus.lean — численные свидетели h₋-версии
X_{T/2} = −(b+1)·h₋(p)  (b = 10; p = 7, 19, 23)

h₋(p) := −(1/p)·Σ_{a=0}^{p−1} (a/p)·a — сумма Дирихле (формула Дирихле:
h₋(p) = h(−p) — число классов мнимого квадратичного поля ℚ(√−p)).

Свидетели: для каждого p знакопеременная сумма цифр периода 1/p
X_{T/2} = Σ_{i<T} d_i·(−1)^i равна −(10+1)·h₋(p), т.е.
  p =  7: 1−4+2−8+5−7      = −11 = −11·1
  p = 19: 0−5+2−6+…+2−1    = −11 = −11·1
  p = 23: 0−4+3−4+…+1−3    = −33 = −11·3

Периоды проверены python'ом (деление в столбик: num·p = 10^T − 1):
  1/7  = 0.(142857)                 T =  6
  1/19 = 0.(052631578947368421)     T = 18
  1/23 = 0.(0434782608695652173913) T = 22

Все вычисления — norm_num: значение символа Лежандра norm_num считает
через norm_num-расширение (сведение к символу Якоби + квадратичный
закон взаимности), простоту p=7/19/23 — через NormNum.Prime.
-/

namespace WitnessHminus

noncomputable section

-- ============================================================
-- определения (самодостаточные копии, префикс wh_)
-- ============================================================

/-- Знак: sgn i = (−1)^i -/
def wh_sgn (i : ℕ) : ℤ := (-1 : ℤ) ^ i

/-- Сумма Дирихле: S(p) = Σ_{a=0}^{p−1} (a/p)·a (слагаемое a=0 равно нулю). -/
def wh_dirichletSum (p : ℕ) [Fact p.Prime] : ℤ :=
  ∑ a ∈ Finset.range p, legendreSym p (a : ℤ) * (a : ℤ)

/-- h₋(p) := −S(p)/p (в ℤ-записи; для p ≡ 3 (mod 4) это h(−p)). -/
def wh_hminus (p : ℕ) [Fact p.Prime] : ℤ := -wh_dirichletSum p / (p : ℤ)

-- ============================================================
-- простоты p = 7, 19, 23 (для численных вычислений legendreSym)
-- ============================================================

instance instPrime7 : Fact (Nat.Prime 7) := ⟨by norm_num⟩
instance instPrime19 : Fact (Nat.Prime 19) := ⟨by norm_num⟩
instance instPrime23 : Fact (Nat.Prime 23) := ⟨by norm_num⟩

-- ============================================================
-- цифры периодов 1/p (выписаны по делению в столбик)
-- ============================================================

/-- Цифры периода 1/7 = 0.(142857) (повтор периода) -/
def wh_d7 : ℕ → ℕ
  | 0 => 1
  | 1 => 4
  | 2 => 2
  | 3 => 8
  | 4 => 5
  | 5 => 7
  | _ => 0

/-- Цифры периода 1/19 = 0.(052631578947368421) (повтор периода) -/
def wh_d19 : ℕ → ℕ
  | 0 => 0
  | 1 => 5
  | 2 => 2
  | 3 => 6
  | 4 => 3
  | 5 => 1
  | 6 => 5
  | 7 => 7
  | 8 => 8
  | 9 => 9
  | 10 => 4
  | 11 => 7
  | 12 => 3
  | 13 => 6
  | 14 => 8
  | 15 => 4
  | 16 => 2
  | 17 => 1
  | _ => 0

/-- Цифры периода 1/23 = 0.(0434782608695652173913) (повтор периода) -/
def wh_d23 : ℕ → ℕ
  | 0 => 0
  | 1 => 4
  | 2 => 3
  | 3 => 4
  | 4 => 7
  | 5 => 8
  | 6 => 2
  | 7 => 6
  | 8 => 0
  | 9 => 8
  | 10 => 6
  | 11 => 9
  | 12 => 5
  | 13 => 6
  | 14 => 5
  | 15 => 2
  | 16 => 1
  | 17 => 7
  | 18 => 3
  | 19 => 9
  | 20 => 1
  | 21 => 3
  | _ => 0

-- ============================================================
-- знакопеременные суммы цифр периода (X_{T/2} = Σ_{i<T} d_i·(−1)^i)
-- ============================================================

theorem wh_sum7 : (∑ i ∈ Finset.range 6, (wh_d7 i : ℤ) * wh_sgn i) = -11 := by
  norm_num [Finset.sum_range_succ, wh_d7, wh_sgn]

theorem wh_sum19 : (∑ i ∈ Finset.range 18, (wh_d19 i : ℤ) * wh_sgn i) = -11 := by
  norm_num [Finset.sum_range_succ, wh_d19, wh_sgn]

theorem wh_sum23 : (∑ i ∈ Finset.range 22, (wh_d23 i : ℤ) * wh_sgn i) = -33 := by
  norm_num [Finset.sum_range_succ, wh_d23, wh_sgn]

-- ============================================================
-- суммы Дирихле: S(7) = −7, S(19) = −19, S(23) = −69
-- (norm_num считает legendreSym p a для числовых p, a)
-- ============================================================

theorem wh_dirichletSum7 : wh_dirichletSum 7 = -7 := by
  norm_num [wh_dirichletSum, Finset.sum_range_succ]

theorem wh_dirichletSum19 : wh_dirichletSum 19 = -19 := by
  norm_num [wh_dirichletSum, Finset.sum_range_succ]

theorem wh_dirichletSum23 : wh_dirichletSum 23 = -69 := by
  norm_num [wh_dirichletSum, Finset.sum_range_succ]

-- ============================================================
-- h₋(p): h₋(7) = 1, h₋(19) = 1, h₋(23) = 3
-- ============================================================

theorem wh_hminus7 : wh_hminus 7 = 1 := by
  unfold wh_hminus
  rw [wh_dirichletSum7]
  norm_num

theorem wh_hminus19 : wh_hminus 19 = 1 := by
  unfold wh_hminus
  rw [wh_dirichletSum19]
  norm_num

theorem wh_hminus23 : wh_hminus 23 = 3 := by
  unfold wh_hminus
  rw [wh_dirichletSum23]
  norm_num

-- ============================================================
-- ФИНАЛ: X_{T/2} = −(b+1)·h₋(p) при b = 10
-- ============================================================

theorem wh_main7 :
    (∑ i ∈ Finset.range 6, (wh_d7 i : ℤ) * wh_sgn i) = -((10 + 1 : ℕ) : ℤ) * wh_hminus 7 := by
  rw [wh_sum7, wh_hminus7]
  norm_num

theorem wh_main19 :
    (∑ i ∈ Finset.range 18, (wh_d19 i : ℤ) * wh_sgn i) = -((10 + 1 : ℕ) : ℤ) * wh_hminus 19 := by
  rw [wh_sum19, wh_hminus19]
  norm_num

theorem wh_main23 :
    (∑ i ∈ Finset.range 22, (wh_d23 i : ℤ) * wh_sgn i) = -((10 + 1 : ℕ) : ℤ) * wh_hminus 23 := by
  rw [wh_sum23, wh_hminus23]
  norm_num

end

end WitnessHminus
