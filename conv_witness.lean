import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# conv_witness.lean — ЧИСЛЕННЫЕ СВИДЕТЕЛИ свёртки S4 (conv_plan.md §1 S4, NL12)
    p·E(p,b) = (b+1)·S(p),   b = 10, p = 7, 19, 23

где (та же E, что в conv_s4.lean / s4_E, и та же S, что s4_S / wh_dirichletSum):
```
E = Σ_{x∈Icc 1 (p−1)} χ(x)·⌊b·x/p⌋,   χ(x) = legendreSym p (x:ℤ) = (x/p)
S = Σ_{x∈Icc 1 (p−1)} χ(x)·x           (ср. dirichletSum в x_alt_hminus.lean:
                                        там та же сумма по Finset.range p;
                                        слагаемое x = 0 равно нулю — мост ниже)
```
Это эмпирическая проверка направления S4 «в числах» (ядро будущей общей
теоремы conv_s4.lean / s4_main): при b = 10 символ Лежандра χ(b) = −1 для
всех трёх p, и p·E = (b+1)·S = 11·S.

Значения посчитаны python'ом ДО написания (символ Лежандра перебором
квадратичных вычетов, деление ⌊b·x/p⌋ — целочисленное):
```
p =  7: S = −7,  E = Σ χ(x)·⌊10x/7⌋  = −11;   7·(−11)  = 11·(−7)
p = 19: S = −19, E = Σ χ(x)·⌊10x/19⌋ = −11;  19·(−11)  = 11·(−19)
p = 23: S = −69, E = Σ χ(x)·⌊10x/23⌋ = −33;  23·(−33)  = 11·(−69)
```

Все вычисления — norm_num: значение символа Лежандра norm_num считает через
norm_num-расширение (сведение к символу Якоби + квадратичный закон
взаимности), простоту p = 7/19/23 — через NormNum.Prime (образец:
witness_hminus.lean, там те же суммы по range p, rc = 0).
-/

noncomputable section

open scoped BigOperators

namespace ConvWitness

-- ============================================================
-- определения (самодостаточные копии, префикс cw_)
-- ============================================================

/-- E(p,b) = Σ_{x=0}^{p−1} χ(x)·⌊b·x/p⌋ — свёртка (сумма Эйзенштейна).
Сумма по Finset.range p (как wh_dirichletSum в witness_hminus.lean);
слагаемое x = 0 равно нулю: χ(0)·⌊0/p⌋ = 0. Та же E, что s3_E/s4_E в
conv_s3.lean/conv_s4.lean, где она записана по Icc 1 (p−1) — см. cw_E_eq_Icc. -/
def cw_E (p b : ℕ) [Fact p.Prime] : ℤ :=
  ∑ x ∈ Finset.range p, legendreSym p (x : ℤ) * (((b * x) / p : ℕ) : ℤ)

/-- S(p) = Σ_{x=0}^{p−1} χ(x)·x — сумма Дирихле (в ℤ; слагаемое x=0 равно нулю).
Та же, что wh_dirichletSum / s4_S. -/
def cw_S (p : ℕ) [Fact p.Prime] : ℤ :=
  ∑ x ∈ Finset.range p, legendreSym p (x : ℤ) * (x : ℤ)

-- ============================================================
-- простоты p = 7, 19, 23 (для численных вычислений legendreSym)
-- ============================================================

instance instPrime7 : Fact (Nat.Prime 7) := ⟨by norm_num⟩
instance instPrime19 : Fact (Nat.Prime 19) := ⟨by norm_num⟩
instance instPrime23 : Fact (Nat.Prime 23) := ⟨by norm_num⟩

-- ============================================================
-- мосты range p ↔ Icc 1 (p−1) (для сверки с conv_s3/s4 E,S по Icc)
-- ============================================================

/-- (копия cb0_sum_Icc_eq_range / s4_sum_Icc_eq_range)
Мост Icc 1 (p−1) ↔ range p при F 0 = 0: сумма по {1,…,p−1} равна сумме по {0,…,p−1}. -/
theorem cw_sum_Icc_eq_range (p : ℕ) (hp : 1 ≤ p) (F : ℕ → ℤ) (h0 : F 0 = 0) :
    (∑ r ∈ Finset.Icc 1 (p - 1), F r) = ∑ r ∈ Finset.range p, F r := by
  have hset : (Finset.range p : Finset ℕ) = insert 0 (Finset.Icc 1 (p - 1)) := by
    ext r
    constructor
    · intro hmem
      have hrp : r < p := (Finset.mem_range.mp hmem)
      by_cases hr : r = 0
      · subst r
        simp
      · simp [hr]
        constructor
        · have hpos : 0 < r := Nat.pos_of_ne_zero hr
          omega
        · omega
    · intro hmem
      rw [Finset.mem_range]
      rcases (Finset.mem_insert.mp hmem) with h0mem | hicc
      · subst r
        omega
      · rw [Finset.mem_Icc] at hicc
        omega
  rw [hset]
  rw [Finset.sum_insert (by simp)]
  rw [h0]
  simp

/-- cw_E — та же сумма по Icc 1 (p−1), что s3_E / s4_E (conv_s3/conv_s4). -/
theorem cw_E_eq_Icc (p b : ℕ) [Fact p.Prime] :
    cw_E p b =
      ∑ x ∈ Finset.Icc 1 (p - 1),
        legendreSym p (x : ℤ) * (((b * x) / p : ℕ) : ℤ) := by
  unfold cw_E
  have hF0 : (fun x : ℕ => legendreSym p (x : ℤ) * (((b * x) / p : ℕ) : ℤ)) 0 = 0 := by
    simp
  exact (cw_sum_Icc_eq_range p (Nat.Prime.one_le (Fact.out : p.Prime))
    (fun x : ℕ => legendreSym p (x : ℤ) * (((b * x) / p : ℕ) : ℤ)) hF0).symm

/-- cw_S — та же сумма по Icc 1 (p−1), что s4_S (conv_s4). -/
theorem cw_S_eq_Icc (p : ℕ) [Fact p.Prime] :
    cw_S p = ∑ x ∈ Finset.Icc 1 (p - 1), legendreSym p (x : ℤ) * (x : ℤ) := by
  unfold cw_S
  have hF0 : (fun x : ℕ => legendreSym p (x : ℤ) * (x : ℤ)) 0 = 0 := by
    simp
  exact (cw_sum_Icc_eq_range p (Nat.Prime.one_le (Fact.out : p.Prime))
    (fun x : ℕ => legendreSym p (x : ℤ) * (x : ℤ)) hF0).symm

-- ============================================================
-- ЗНАЧЕНИЯ (посчитаны python'ом ДО написания; norm_num считает
-- legendreSym p a и Nat-деление ⌊b·x/p⌋ для числовых p, b, x)
-- ============================================================

/-- E(7,10) = −11: Σ_{x=0}^{6} χ(x)·⌊10·x/7⌋ = 1 + 2 − 4 + 5 − 7 − 8 = −11. -/
theorem cw_E7 : cw_E 7 10 = -11 := by
  norm_num [cw_E, Finset.sum_range_succ]

/-- S(7) = −7: Σ χ(x)·x = 1 + 2 − 3 + 4 − 5 − 6 = −7 (как wh_dirichletSum7). -/
theorem cw_S7 : cw_S 7 = -7 := by
  norm_num [cw_S, Finset.sum_range_succ]

/-- E(19,10) = −11 (19·(−11) = 11·(−19) = −209). -/
theorem cw_E19 : cw_E 19 10 = -11 := by
  norm_num [cw_E, Finset.sum_range_succ]

/-- S(19) = −19 (как wh_dirichletSum19). -/
theorem cw_S19 : cw_S 19 = -19 := by
  norm_num [cw_S, Finset.sum_range_succ]

/-- E(23,10) = −33 (23·(−33) = 11·(−69) = −759). -/
theorem cw_E23 : cw_E 23 10 = -33 := by
  norm_num [cw_E, Finset.sum_range_succ]

/-- S(23) = −69 (как wh_dirichletSum23). -/
theorem cw_S23 : cw_S 23 = -69 := by
  norm_num [cw_S, Finset.sum_range_succ]

-- ============================================================
-- ГЛАВНОЕ: (p:ℤ)·E(p,10) = (10+1:ℤ)·S(p) — численные свидетели S4 (NL12)
-- ============================================================

/-- Свидетель S4 для p = 7: 7·(−11) = 11·(−7). -/
theorem cw_main7 :
    (7 : ℤ) * cw_E 7 10 = ((10 + 1 : ℕ) : ℤ) * cw_S 7 := by
  rw [cw_E7, cw_S7]
  norm_num

/-- Свидетель S4 для p = 19: 19·(−11) = 11·(−19). -/
theorem cw_main19 :
    (19 : ℤ) * cw_E 19 10 = ((10 + 1 : ℕ) : ℤ) * cw_S 19 := by
  rw [cw_E19, cw_S19]
  norm_num

/-- Свидетель S4 для p = 23: 23·(−33) = 11·(−69). -/
theorem cw_main23 :
    (23 : ℤ) * cw_E 23 10 = ((10 + 1 : ℕ) : ℤ) * cw_S 23 := by
  rw [cw_E23, cw_S23]
  norm_num

end ConvWitness
