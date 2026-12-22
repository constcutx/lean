import lfunction_bridge
import dirichlet_formula

/-!
# ed_final_bridge.lean — 🏆 E-D ФИНАЛЬНЫЙ МОСТ: L(1, χ_p) = l1DirichletValue (machine-checked)
(namespace `EDFinal`; 0 sorry/axiom/admit/unsafe; rc = 0)

ФИНАЛЬНЫЙ МОСТ W-E5: связывает МАШИННО-ПРОВЕРЕННУЮ сумму ряда Дирихле
(`DirichletFormula.dirichlet_l1_formula` / `DirichletL1Final.dirichlet_l1_formula`:
ряд Σ_{k≥0} χ_p(k+1)/(k+1) сходится и его сумма = `GlueL1.l1DirichletValue p (chi_p p)`
= −(π/(p·√p))·Σ_{a mod p} χ_p(a)·a) с АНАЛИТИЧЕСКИМ значением L-функции:

  `ed_final_L1 p hp : DirichletCharacter.LFunction (AnalyticL.chi_p p) 1 =
      GlueL1.l1DirichletValue p (AnalyticL.chi_p p)`   (p ≡ 3 mod 4, χ = χ_p нетривиален)

## Математическая цепочка (три шага)
(1) **L = ряд при Re s > 1**: mathlib `DirichletCharacter.LFunction_eq_LSeries`
    (L(χ,s) = LSeries (χ·) s при 1 < re s) + почленное отождествление
    LSeries.term ↔ χ(n)·n^{−s} ⟹ `LFunctionBridge.lfunction_eq_dsum`:
    L(χ_p,(s:ℂ)) = D(s) := Σ'ₙ χ(n)·n^{−s} для 1 < s.
(2) **Абель-предел (аналитическая сторона)**: χ_p ≠ 1 (p ≡ 3 mod 4)
    ⟹ `DirichletCharacter.differentiableAt_LFunction` в 1 ⟹ непрерывность вдоль
    s → 1⁺ ⟹ `LFunctionBridge.lfunction_limit_dsum`:
    lim_{s→1⁺} D(s) = L(χ_p, 1).
(3) **Абель-теорема (сторона ряда)** — `LFunctionBridge.abel_goal_chi_p` (ε/3-сборка):
    частичные суммы χ ограничены (`HL1.bounded_partial_chi`), Абелева оценка хвоста
    суммированием по частям (`abel_sum_bound`, равномерна по s ≥ 1), непрерывность
    конечных частичных сумм в s = 1, сшивка dpart(1)-частичных с l1-частичными
    (`dpart_one_succ_eq_l1partial`) и сходимость l1-частичных к условной сумме L1
    (`tendsto_l1partial`) ⟹ lim_{s→1⁺} D(s) = L1, где
    `HasSum (fun k ↦ l1Term p χ k) L1 (SummationFilter.conditional ℕ)`.
(2)+(3) ⟹ **`LFunctionBridge.lfunctionBridge_of_abelGoal`**: L(χ_p,1) = L1
    (единственность предела) — это `DirichletL1Final.lfunctionBridge p`.
(4) **Значение ряда** — `DirichletFormula.dirichlet_l1_formula` (Фурье-склейка:
    h_fourier из fourier_series + знак гауссовой суммы h_tau из теоремы Гаусса 1801):
    та же условная сумма = `GlueL1.l1DirichletValue p (chi_p p)`.
    Сумма ряда единственна (`HasSum.unique`) ⟹ **`ed_final_L1`** (этот файл).

Численный контроль: p = 7: `ed_final_7` — L(1,χ₇) = π/√7 ≈ 1.18741
(подстановка `ed_final_L1` + `DirichletFormula.dirichlet_7`: l1DirichletValue 7 = π/√7).

Сборка (cwd = ath/lean):
  env LEAN_PATH=/home/cc/src/wmw/ath/lean /home/cc/.elan/bin/lake env lean -R . ed_final_bridge.lean
(нужны .olean: lfunction_bridge, dirichlet_formula и их замыкания).
-/

noncomputable section

open scoped BigOperators Real Topology
open Complex

namespace EDFinal

-- =====================================================================
-- §0. #check-ПРОТОКОЛ: фундамент моста (все имена компилируются; тексты типов
--      зафиксированы в выводе компиляции)
-- =====================================================================

-- --- mathlib: L-функция Дирихле = наивный ряд при Re s > 1, дифференцируемость ---
#check DirichletCharacter.LFunction_eq_LSeries
#check DirichletCharacter.differentiableAt_LFunction
#check DirichletCharacter.differentiable_LFunction
-- --- Абель-предел и Абель-теорема (lfunction_bridge.lean, namespace LFunctionBridge) ---
#check LFunctionBridge.lfunction_eq_dsum
#check LFunctionBridge.lfunction_limit_dsum
#check LFunctionBridge.abel_goal_chi_p
#check LFunctionBridge.lfunctionBridge_of_abelGoal
#check LFunctionBridge.glueGoal_chi_p_closed
-- --- ряд-форма формулы Дирихле (dirichlet_l1_final.lean / dirichlet_formula.lean) ---
#check DirichletL1Final.lfunctionBridge
#check DirichletL1Final.dirichlet_l1_formula
#check DirichletFormula.dirichlet_l1_formula
#check DirichletFormula.dirichlet_7
-- --- условная сходимость ряда L(1,χ_p) (hl1_convergence.lean) ---
#check HL1.hL1_hasSum_chi_p

-- =====================================================================
-- §1. 🏆 ГЛАВНАЯ ТЕОРЕМА: L(1, χ_p) = l1DirichletValue (значение ряда Дирихле)
-- =====================================================================

/-- **🏆 E-D ФИНАЛЬНЫЙ МОСТ**: значение аналитического продолжения
`DirichletCharacter.LFunction (chi_p p) 1` равно `GlueL1.l1DirichletValue p (chi_p p)`
= −(π/(p·√p))·Σ_{a mod p} χ_p(a)·a — для ЛЮБОГО простого p ≡ 3 (mod 4).

Доказательство — композиция machine-checked кирпичей:
* L(χ_p,1) = L1 (условная сумма ряда Σ_{k≥0} χ_p(k+1)/(k+1)): `lfunctionBridge`
  из Абель-теоремы (`LFunctionBridge.abel_goal_chi_p`, ε/3 + суммирование по частям)
  и непрерывности L в 1 (`differentiableAt_LFunction`);
* L1 = l1DirichletValue: `DirichletL1Final.dirichlet_l1_formula` (Фурье-склейка +
  знак гауссовой суммы τ(χ_p) = i·√p, теорема Гаусса 1801);
* сумма ряда единственна (`HasSum.unique`). -/
theorem ed_final_L1 (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) :
    DirichletCharacter.LFunction (AnalyticL.chi_p p) 1 =
      GlueL1.l1DirichletValue p (AnalyticL.chi_p p) := by
  -- (а) Абель-теорема + непрерывность L в 1 ⟹ L(χ_p, 1) = L1 (условная сумма ряда):
  have hbr : DirichletL1Final.lfunctionBridge p :=
    LFunctionBridge.lfunctionBridge_of_abelGoal p hp (LFunctionBridge.abel_goal_chi_p p hp)
  rcases hbr with ⟨L1, hsumL1, hLF1⟩
  -- (б) та же условная сумма = l1DirichletValue (формула Дирихле, ряд-форма):
  rcases DirichletL1Final.dirichlet_l1_formula p hp with ⟨L2, hsumL2, hval2⟩
  -- (в) сумма ряда единственна: L1 = L2:
  have hL12 : L1 = L2 := HasSum.unique hsumL1 hsumL2
  calc
    DirichletCharacter.LFunction (AnalyticL.chi_p p) (1 : ℂ) = L1 := hLF1
    _ = L2 := hL12
    _ = GlueL1.l1DirichletValue p (AnalyticL.chi_p p) := hval2

-- =====================================================================
-- §2. ЧИСЛЕННАЯ ВИТРИНА p = 7: L(1, χ₇) = π/√7 ≈ 1.18741
-- =====================================================================

/-- p = 7: L(1, χ₇) = π/√7 (ed_final_L1 + DirichletFormula.dirichlet_7:
l1DirichletValue 7 (chi_p 7) = π/√7 — S(χ₇) = −7). -/
theorem ed_final_7 :
    DirichletCharacter.LFunction (AnalyticL.chi_p 7) 1 =
      ((Real.pi : ℂ) / (Real.sqrt (7 : ℝ) : ℂ)) := by
  rw [ed_final_L1 7 (by norm_num : 7 % 4 = 3)]
  exact DirichletFormula.dirichlet_7

end EDFinal
