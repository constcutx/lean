import dirichlet_formula
import ed_final_bridge
import analytic_ed7_11_19
import Mathlib.Tactic.NormNum.LegendreSymbol

/-! Сборка (проект ath/lean; cwd = ath/lean; нужны .olean: dirichlet_formula,
ed_final_bridge, analytic_ed7_11_19 и их замыкания — все в ath/lean/.lake/build/lib/lean):
```
cd /home/cc/src/wmw/ath/lean
LEAN_PATH=/home/cc/src/wmw/ath/lean /home/cc/.elan/bin/lake env lean -R . dirichlet_vis11.lean
```
-/

/-!
# dirichlet_vis11.lean — ВИТРИНА p = 11: формула Дирихле L(1,χ₁₁) = π/√11
(namespace `DirichletVis11`; 0 sorry/axiom/admit/unsafe; rc = 0)

Численная витрина машино-проверенной формулы Дирихле (`DirichletFormula`,
`dirichlet_formula.lean`) для p = 11 — ПОЛНЫЙ ПОРТ образца p = 7
(`DirichletFormula.dirichlet_7`/`ssum_7`/`dirichlet_7_hasSum`, §5 dirichlet_formula.lean),
СВЯЗАННЫЙ с уже-доказанным БЕЗУСЛОВНЫМ значением для K11
(`AnalyticEDPsmall.ed11_specialValue_unconditional`: L(1,χ₁₁) = π/√11 —
residue-маршрут через коэффициентное тождество K11, analytic_ed7_11_19.lean).

Содержание (теоремы: имя : тип):

* `prime11 : Fact (Nat.Prime 11)` — инстанс (образец `DirichletFormula.prime7`);
* `dirichletSum_11 : XAltHminus.dirichletSum 11 = -11` — norm_num-Лежандр
  (то же, что `GlueProbe.dirichletSum_11` в glue_goal_probe.lean: S(11) = −11);
* `ssum_11 : GlueL1.Ssum 11 (AnalyticL.chi_p 11) = -11` — мост
  `DirichletFormula.ssum_eq_dirichletSum` (Ssum ↔ ℤ-сумма Дирихле) + norm_num;
* `dirichlet_11 : GlueL1.l1DirichletValue 11 (AnalyticL.chi_p 11) = π/√11`
  — значение формулы Дирихле: −π·S/(p·√p) при S = −11 даёт π/√11
  (полевая алгебра; образец `DirichletFormula.dirichlet_7`);
* 🎯 **СВЯЗКА с ed11** (два пути согласованы):
  * путь (а) — машинный: `dirichlet_11_matches_ed11` :
    `DirichletCharacter.LFunction (AnalyticL.chi_p 11) 1 = π/√11` (ℂ-форма) —
    rw-цепочка `EDFinal.ed_final_L1 11` (L(1,χ_p) = l1DirichletValue, ed_final_bridge)
    + `dirichlet_11` (образец `EDFinal.ed_final_7`);
  * путь (б) — безусловный residue: `AnalyticEDPsmall.ed11_specialValue_unconditional`
    (L(1,χ₁₁) = π/√11 в ℝ-форме `((Real.pi / Real.sqrt 11) : ℂ)`);
  * формы записи π/√11 связаны мостом `ed11_form_equivalence` (`Complex.ofReal_div`);
    `ed11_pathb_specialValue` — то же утверждение, что (а), доказанное путём (б);
  * `ed11_consistency` : значение формулы Дирихле (l1DirichletValue 11 (chi_p 11))
    = значение AnalyticEDPsmall (правая часть ed11_specialValue_unconditional):
    согласованность двух путей через `dirichlet_11` + `ed11_form_equivalence`;
* `dirichlet_11_hasSum : ∃ L1, HasSum (fun k ↦ l1Term 11 (chi_p 11) k) L1
  (SummationFilter.conditional ℕ) ∧ L1 = π/√11` — витрина в форме ряда
  (условная сходимость — автоматически из `dirichlet_l1_formula`; образец
  `DirichletFormula.dirichlet_7_hasSum`).

Численный контроль: S(11) = Σ_{a=1}^{10} (a/11)·a = −11, значения (a/11),
a = 1..10: 1,−1,1,1,1,−1,−1,−1,1,−1 (python-сверка); π/√11 ≈ 0.9472 = L(1,χ₁₁).
-/

noncomputable section

open scoped BigOperators Real
open Complex

namespace DirichletVis11

-- =====================================================================
-- §0. Инстанс простоты и численный свидетель суммы Дирихле
-- =====================================================================

/-- p = 11 простое (инстанс для `AnalyticL.chi_p 11`/`GlueL1`-вычислений; образец
`DirichletFormula.prime7`; в чужих namespace есть свои prime11 — здесь свой). -/
instance prime11 : Fact (Nat.Prime 11) := ⟨by decide⟩

/-- p = 11: S(11) = Σ_{a=0}^{10} (a/11)·a = −11 (norm_num по символу Лежандра;
значения (a/11), a = 1..10: 1,−1,1,1,1,−1,−1,−1,1,−1; ср.
`GlueProbe.dirichletSum_11` glue_goal_probe.lean и
`AnalyticEDPsmall.ed11_dirichletSum` analytic_ed7_11_19.lean). -/
theorem dirichletSum_11 : XAltHminus.dirichletSum 11 = -11 := by
  norm_num [XAltHminus.dirichletSum, Finset.sum_range_succ]

-- =====================================================================
-- §1. p = 11: S(χ₁₁) = Σ_{a mod 11} χ₁₁(a)·a = −11 и L-значение формулы
--      Дирихле = π/√11 (полный порт DirichletFormula §5 с 7 на 11)
-- =====================================================================

/-- p = 11: Σ_{a mod 11} χ₁₁(a)·a = −11 (мост `ssum_eq_dirichletSum` +
`dirichletSum_11`; образец `DirichletFormula.ssum_7`). -/
theorem ssum_11 : GlueL1.Ssum 11 (AnalyticL.chi_p 11) = (-11 : ℂ) := by
  rw [DirichletFormula.ssum_eq_dirichletSum 11]
  norm_num [dirichletSum_11]

/-- p = 11: значение формулы Дирихле = π/√11 (в ℂ-форме `(π : ℂ)/(√11 : ℂ)`):
−π·S/(11·√11) при S = −11 даёт 11π/(11·√11) = π/√11 (полевая алгебра;
образец `DirichletFormula.dirichlet_7`). -/
theorem dirichlet_11 : GlueL1.l1DirichletValue 11 (AnalyticL.chi_p 11) =
    ((Real.pi : ℂ) / (Real.sqrt (11 : ℝ) : ℂ)) := by
  unfold GlueL1.l1DirichletValue
  rw [ssum_11]
  have hs : (Real.sqrt (11 : ℝ) : ℂ) ≠ 0 := by
    intro h
    exact (Real.sqrt_pos.mpr (by norm_num : 0 < (11 : ℝ))).ne' (Complex.ofReal_injective h)
  have h11 : (11 : ℂ) ≠ 0 := by norm_num
  field_simp [hs, h11]
  ring_nf

-- =====================================================================
-- §2. 🎯 СВЯЗКА с ed11: L(1, χ₁₁) = π/√11 — два пути и их согласованность
-- =====================================================================

/-- Мост форм записи π/√11: ℂ-деление `(π : ℂ)/(√11 : ℂ)` равно ℝ-делению-касту
`((π/√11 : ℝ) : ℂ)` (`Complex.ofReal_div`). Нужен, т.к. машинная витрина
(`dirichlet_7`-стиль, ed_final_bridge) пишет π/√11 в ℂ-форме, а
`AnalyticEDPsmall.ed11_specialValue_unconditional` — в ℝ-форме. -/
theorem ed11_form_equivalence :
    ((Real.pi : ℂ) / (Real.sqrt (11 : ℝ) : ℂ)) =
      ((Real.pi / Real.sqrt (11 : ℝ)) : ℂ) := by
  simp

/-- **Путь (а), машинный**: L(1, χ₁₁) = π/√11 (ℂ-форма) — rw-цепочка
`EDFinal.ed_final_L1 11` (E-D финальный мост: L(χ_p,1) = l1DirichletValue p (chi_p p),
ed_final_bridge.lean) + `dirichlet_11` (значение формулы Дирихле = π/√11).
Образец: `EDFinal.ed_final_7`. -/
theorem dirichlet_11_matches_ed11 :
    DirichletCharacter.LFunction (AnalyticL.chi_p 11) 1 =
      ((Real.pi : ℂ) / (Real.sqrt (11 : ℝ) : ℂ)) := by
  rw [EDFinal.ed_final_L1 11 (by norm_num : 11 % 4 = 3)]
  exact dirichlet_11

/-- **Путь (б), безусловный residue**: то же утверждение `dirichlet_11_matches_ed11`,
доказанное напрямую из `AnalyticEDPsmall.ed11_specialValue_unconditional`
(L(1,χ₁₁) = π/√11 через коэффициентное тождество K11 + specialValue_K11_one_of_factorization)
и моста форм `ed11_form_equivalence` (ℝ-форма → ℂ-форма). -/
theorem ed11_pathb_specialValue :
    DirichletCharacter.LFunction (AnalyticL.chi_p 11) 1 =
      ((Real.pi : ℂ) / (Real.sqrt (11 : ℝ) : ℂ)) := by
  calc
    DirichletCharacter.LFunction (AnalyticL.chi_p 11) 1
        = ((Real.pi / Real.sqrt (11 : ℝ)) : ℂ) :=
          AnalyticEDPsmall.ed11_specialValue_unconditional
    _ = ((Real.pi : ℂ) / (Real.sqrt (11 : ℝ) : ℂ)) := ed11_form_equivalence.symm

/-- **Согласованность путей (а) и (б)**: значение формулы Дирихле
(`GlueL1.l1DirichletValue 11 (chi_p 11)` — сумма ряда Σ χ₁₁(k+1)/(k+1), путь (а),
`dirichlet_l1_formula` + `dirichlet_11`) РАВНО значению AnalyticEDPsmall
(правая часть `ed11_specialValue_unconditional`: L(1,χ₁₁) = π/√11, путь (б)).
Формы записи π/√11 различны (ℂ-деление vs ℝ-деление-каст), поэтому склейка —
через численный мост `ed11_form_equivalence` (`Complex.ofReal_div`). -/
theorem ed11_consistency :
    GlueL1.l1DirichletValue 11 (AnalyticL.chi_p 11) =
      ((Real.pi / Real.sqrt (11 : ℝ)) : ℂ) := by
  calc
    GlueL1.l1DirichletValue 11 (AnalyticL.chi_p 11)
        = ((Real.pi : ℂ) / (Real.sqrt (11 : ℝ) : ℂ)) := dirichlet_11
    _ = ((Real.pi / Real.sqrt (11 : ℝ)) : ℂ) := ed11_form_equivalence

-- =====================================================================
-- §3. Витрина в форме ряда: Σ_{k≥0} χ₁₁(k+1)/(k+1) сходится (условно) к π/√11
-- =====================================================================

/-- p = 11, витрина в форме ряда: ряд `Σ_{k≥0} χ₁₁(k+1)/(k+1)` сходится
(условно — классические частичные суммы, `SummationFilter.conditional ℕ`) и его
сумма равна π/√11 (подстановка `dirichlet_11` в `dirichlet_l1_formula` при p = 11;
сходимость — автоматически, `HL1.hL1_hasSum_chi_p` внутри формулы; образец
`DirichletFormula.dirichlet_7_hasSum`). -/
theorem dirichlet_11_hasSum :
    ∃ L1 : ℂ, HasSum (fun k : ℕ => GlueL1.l1Term 11 (AnalyticL.chi_p 11) k) L1
        (SummationFilter.conditional ℕ) ∧
      L1 = ((Real.pi : ℂ) / (Real.sqrt (11 : ℝ) : ℂ)) := by
  rcases DirichletFormula.dirichlet_l1_formula 11 (by norm_num : 11 % 4 = 3) with
    ⟨L1, hsum, hval⟩
  refine ⟨L1, hsum, ?_⟩
  rw [hval]
  exact dirichlet_11

-- =====================================================================
-- §4. #check-протокол (сигнатуры, на которых стоит сборка)
-- =====================================================================

#check DirichletFormula.ssum_eq_dirichletSum
#check DirichletFormula.dirichlet_l1_formula
#check DirichletFormula.dirichlet_7
#check EDFinal.ed_final_L1
#check EDFinal.ed_final_7
#check AnalyticEDPsmall.ed11_specialValue_unconditional
#check DirichletVis11.ssum_11
#check DirichletVis11.dirichlet_11
#check DirichletVis11.dirichlet_11_matches_ed11
#check DirichletVis11.ed11_pathb_specialValue
#check DirichletVis11.ed11_consistency
#check DirichletVis11.dirichlet_11_hasSum

end DirichletVis11
