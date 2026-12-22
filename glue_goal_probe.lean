import x_alt_hminus
import analytic_L
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Tactic.NormNum.LegendreSymbol -- norm_num-вычисления легендр-символов (как в witness_hminus)
import witness_p7 -- свидетели classNumber: WitnessP7.K7, WitnessP7.witness7_classNumber_one (olean есть)
import witness_p19 -- свидетели classNumber: WitnessP19.K19, WitnessP19.witness19_classNumber_one
import p23_final_assemble -- A2: WitnessP23.classNumber_K23_eq_three (classNumber K23 = 3); тянет witness_p23 (K23)
import witness_more -- свидетели classNumber: WitnessMore.K11/K43/K67 + witness11/43/67_classNumber_one

/-! Сборка (проект ath/lean; нужны .olean'ы E-блока в ath/lean, уже собраны):
```
cd /home/cc/src/wmw/ath/lean
LEAN_PATH=/home/cc/src/wmw/ath/lean /home/cc/.elan/bin/lake env lean -R . glue_goal_probe.lean
```
-/

/-!
# glue_goal_probe.lean — W-E5: формула Дирихле в конечной форме (namespace `GlueProbe`)

L(1, χ_p) = −(π/(p√p))·Σ_{a=1}^{p−1} (a/p)·a = π·h₋(p)/√p,  p ≡ 3 (mod 4),  p простое,
где h₋(p) = −(1/p)·Σ_{a=1}^{p−1} (a/p)·a — арифметическая «сумма Дирихле» (= h(−p)).

## Статус формулировок в репозитории (с чем сводится этот probe; всё проверено чтением источников)

* `AnalyticL.glueGoal p` (analytic_L.lean, §3; namespace `AnalyticL`) — **E-D-ядро**:
      hminusDirichlet p (chi_p p) = (√p/π)·L(χ_p, 1)
  где `AnalyticL.hminusDirichlet p χ = -((p:ℂ)⁻¹ * ∑ a : ZMod p, χ a * (a.val : ℂ))` (χ-форма
  нашей h₋) и `AnalyticL.chi_p p = quadraticChar (ZMod p) ⋄ Int.castRingHom ℂ` (Лежандр (·/p));
  нечётность при p % 4 = 3: `AnalyticL.chi_p_neg_one`/`chi_p_odd`.
* `AnalyticMerge.glueFull p` (analytic_merge.lean, §4) — то же на нашей ℤ-форме
  (XAltHminus.hminus p : ℂ) = (√p/π)·L(χ_p, 1); эквивалентность с glueGoal — теорема
  `AnalyticMerge.glueFull_of_glueGoal` через мост `AnalyticMerge.hminus_complex_eq` (§3).
  Мост продублирован здесь (generic, p ≥ 5) как `bridge_hminus_complex` — analytic_merge.olean
  в ath/lean отсутствует (нет олеанов x_alt_convolve/x_alt_master), поэтому он пере-доказан
  из `XAltHminus.a1_hminus_int` (x_alt_hminus.lean, импортируется).
* `AnalyticMerge.glue_final p b n K` / `AnalyticL.glueGoalFinal p K` — полные Prop-цели E-D
  (X(n/P) = −(n/p)(b+1)·classNumber K / h₋ = classNumber K при discr K = −p); «последняя миля»
  `AnalyticMerge.master_classNumber_analytic` уже доказана относительно glueGoal+specialValueGoal.

## Что делает этот файл (0 sorry/axiom/admit/unsafe, rc = 0)

1. Фиксация формулировок-целей W-E5 (`glue_goal_form`, `glue_goal_form_int`, финальные формы)
   — Prop-def'ы без доказательств (тела проверены Lean'ом), с явной сверкой с AnalyticL/именами.
2. Численные свидетели h₋ для p = 7, 11, 19, 23 (norm_num по `XAltHminus.dirichletSum`,
   в духе `AnalyticED11.ed11_dirichletSum`; остальные p ≡ 3 mod 4 из python-отчёта
   ath/docs/glue_goal_notes.md: 43, 67, 83, 107, 139, 163).
3. Доказанные «мосты формулировок»: ZMod-сумма χ_p·x = каст dirichletSum (generic),
   `dirichletSum = -p·h₋` из a1_hminus_int, `bridge_hminus_complex` (мост ℤ↔ℂ, p ≥ 5),
   `glue_goal_form_int_of_glueGoal`.
4. Витрины p = 7: hminusDirichlet(χ₇) = 1 (вычислимо), glueGoal 7 из special-значения
   L(χ₇,1) = π/√7 (гипотеза-форма E-C), и мини-мастер: glueGoal 7 + specialValueGoal 7 K
   + discr K = −7 ⟹ h₋(7) = classNumber K.
5. #check-протокол (нижняя секция): аналитический аппарат mathlib @5aedf732, релевантный
   пути (б) — L-функции/ФУ, HurwitzZeta-значения, digamma.

## Путь (а) vs путь (б) для glueGoal (см. ath/docs/glue_goal_notes.md)

* Путь (а) — E-C residue-маршрут: L(1,χ_p) = π·h(K)/√p (символьный classNumber K;
  analytic_special/analytic_ed11/analytic_glue23); НЕ даёт конечную сумму h₋ сам по себе.
* Путь (б) — конечная формула Дирихле (этот probe): требует ряда Фурье χ / digamma-значений
  в a/p / HurwitzZeta при s = 1 — в mathlib @5aedf732 отсутствует (см. #check и notes);
  вывод: glueGoal (E-D-ядро) — RESEARCH-цель; свидетели p = 7/11/19/23 закрываются численно
  (h₋ = 1,1,1,3 здесь; classNumber — witness_p7 / witness_more / p23_final_assemble).
-/

noncomputable section

open scoped BigOperators Real
open Complex

namespace GlueProbe

-- =====================================================================
-- §0. Простые-инстансы для конкретных p (в mathlib нет готовых)
-- =====================================================================

instance prime7 : Fact (Nat.Prime 7) := ⟨by decide⟩
instance prime11 : Fact (Nat.Prime 11) := ⟨by decide⟩
instance prime19 : Fact (Nat.Prime 19) := ⟨by decide⟩
instance prime23 : Fact (Nat.Prime 23) := ⟨by decide⟩

-- =====================================================================
-- §1. ФИКСАЦИЯ ЦЕЛЕЙ W-E5 (Prop-def'ы; тела проверены Lean'ом; доказательства —
--      внешние зоны E-C/E-D, см. шапку). hp4 (p % 4 = 3) математически необходим
--      для нечётности χ_p (`AnalyticL.chi_p_neg_one`); в def не входит, т.к.
--      AnalyticL.glueGoal p уже содержит всю χ-арифметику.
-- =====================================================================

/-- **W-E5 (χ-форма, E-D-ядро)**: hminusDirichlet p (chi_p p) = (√p/π)·L(χ_p, 1)
(это ровно `AnalyticL.glueGoal p`; hminusDirichlet = −(1/p)·Σ_{a mod p} χ_p(a)·a).
Формула Дирихле в конечной форме. -/
def glue_goal_form (p : ℕ) [Fact p.Prime] : Prop :=
  AnalyticL.glueGoal p

/-- Тождество формулировок: glue_goal_form = AnalyticL.glueGoal (rfl). -/
theorem glue_goal_form_eq (p : ℕ) [Fact p.Prime] : glue_goal_form p = AnalyticL.glueGoal p := rfl

/-- **W-E5 (ℤ-форма h₋)**: (h₋(p) : ℂ) = (√p/π)·L(χ_p, 1) — ровно
`AnalyticMerge.glueFull p` (h₋ = XAltHminus.hminus; при p ≥ 5 эквивалентно glue_goal_form
мостом `bridge_hminus_complex` — см. `glue_goal_form_int_of_glueGoal`). -/
def glue_goal_form_int (p : ℕ) [Fact p.Prime] : Prop :=
  (XAltHminus.hminus p : ℂ) =
    (Real.sqrt (p : ℝ) : ℂ) / (Real.pi : ℂ) *
      DirichletCharacter.LFunction (AnalyticL.chi_p p) 1

/-- **E-D финал (χ-форма)**: hminusDirichlet p (chi_p p) = classNumber K при discr K = −p
(ровно `AnalyticL.glueGoalFinal p K`). -/
def glue_goal_form_final (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [NumberField K] : Prop :=
  AnalyticL.glueGoalFinal p K

/-- **E-D финал (ℤ-форма)**: (h₋(p) : ℂ) = (classNumber K : ℂ) при discr K = −p
(ровно `AnalyticMerge.glueFullFinal p K`; зеркало glue_goal_form_final через мост §3). -/
def glue_goal_form_final_int (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [NumberField K] : Prop :=
  NumberField.discr K = -((p : ℤ)) →
    (XAltHminus.hminus p : ℂ) = (NumberField.classNumber K : ℂ)

-- =====================================================================
-- §2. Численные свидетели (norm_num): S(p) = Σ_{a=0}^{p−1} (a/p)·a и h₋(p) = −S(p)/p
--      для p = 7, 11, 19, 23 (p ≡ 3 mod 4; образец — AnalyticED11.ed11_dirichletSum).
--      python-контроль всех 10 p (7,11,19,23,43,67,83,107,139,163): S = −p·h₋,
--      h₋ = 1,1,1,3,1,1,3,3,3,1 — сверено с classnos_ref.csv (ath/lean).
-- =====================================================================

/-- p = 7: S(7) = Σ (a/7)·a = −7 (значения (a/7), a=1..6: 1,1,−1,1,−1,−1). -/
theorem dirichletSum_7 : XAltHminus.dirichletSum 7 = -7 := by
  norm_num [XAltHminus.dirichletSum, Finset.sum_range_succ]

/-- p = 11: S(11) = −11 (ср. AnalyticED11.ed11_dirichletSum). -/
theorem dirichletSum_11 : XAltHminus.dirichletSum 11 = -11 := by
  norm_num [XAltHminus.dirichletSum, Finset.sum_range_succ]

/-- p = 19: S(19) = −19. -/
theorem dirichletSum_19 : XAltHminus.dirichletSum 19 = -19 := by
  norm_num [XAltHminus.dirichletSum, Finset.sum_range_succ]

/-- p = 23: S(23) = −69 (h₋(23) = 3). -/
theorem dirichletSum_23 : XAltHminus.dirichletSum 23 = -69 := by
  norm_num [XAltHminus.dirichletSum, Finset.sum_range_succ]

/-- h₋(7) = −S(7)/7 = 1 (ср. WitnessHminus.wh_hminus7 / wh_main7). -/
theorem hminus_7 : XAltHminus.hminus 7 = 1 := by
  unfold XAltHminus.hminus
  rw [dirichletSum_7]
  norm_num

/-- h₋(11) = 1 (ср. AnalyticED11.ed11_hminus11). -/
theorem hminus_11 : XAltHminus.hminus 11 = 1 := by
  unfold XAltHminus.hminus
  rw [dirichletSum_11]
  norm_num

/-- h₋(19) = 1 (ср. WitnessHminus.wh_hminus19). -/
theorem hminus_19 : XAltHminus.hminus 19 = 1 := by
  unfold XAltHminus.hminus
  rw [dirichletSum_19]
  norm_num

/-- h₋(23) = 3 (ср. WitnessHminus.wh_hminus23). -/
theorem hminus_23 : XAltHminus.hminus 23 = 3 := by
  unfold XAltHminus.hminus
  rw [dirichletSum_23]
  norm_num

-- =====================================================================
-- §3. Мосты формулировок (доказаны; generic по p)
-- =====================================================================

/-- Целостность в форме умножения: при p ≥ 5  dirichletSum p = −(p : ℤ)·h₋(p)
(переформулировка `XAltHminus.a1_hminus_int`; в analytic_merge это `XAltConvolve.xac_hminus`). -/
theorem dirichletSum_eq_neg_mul_hminus (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) :
    XAltHminus.dirichletSum p = -(p : ℤ) * XAltHminus.hminus p := by
  rcases XAltHminus.a1_hminus_int p hp5 with ⟨h, hhm, hS⟩
  rw [hhm]
  exact hS

/-- Целостность: p ∣ S(p) при p ≥ 5 (generic-версия `XAltHminus.a1_divisibility`). -/
theorem p_dvd_dirichletSum (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) :
    (p : ℤ) ∣ XAltHminus.dirichletSum p :=
  XAltHminus.a1_divisibility p hp5

/-- Каст суммы Дирихле в ℂ равен сумме по ZMod p значений χ_p:
(копия `AnalyticMerge.cast_dirichletSum_eq_chi_sum` — analytic_merge.olean недоступен). -/
theorem cast_dirichletSum_eq_chi_sum (p : ℕ) [Fact p.Prime] :
    (XAltHminus.dirichletSum p : ℂ) =
      ∑ x : ZMod p, AnalyticL.chi_p p x * (x.val : ℂ) := by
  classical
  calc
    (XAltHminus.dirichletSum p : ℂ)
        = ∑ a ∈ Finset.range p, ((legendreSym p (a : ℤ) : ℤ) : ℂ) * ((a : ℤ) : ℂ) := by
          unfold XAltHminus.dirichletSum
          simp
    _ = ∑ a ∈ Finset.range p, AnalyticL.chi_p p (a : ZMod p) * ((a : ZMod p).val : ℂ) := by
          apply Finset.sum_congr rfl
          intro a ha
          have hap : a < p := Finset.mem_range.mp ha
          have hval : (a : ZMod p).val = a := ZMod.val_natCast_of_lt hap
          simp [legendreSym, hval, Int.cast_natCast]
    _ = ∑ x : ZMod p, AnalyticL.chi_p p x * (x.val : ℂ) := by
          exact XAltHminus.a1_sum_range_zmod (p := p)
            (G := fun x : ZMod p => AnalyticL.chi_p p x * (x.val : ℂ))

/-- Обратное направление (нужно для вычисления hminusDirichlet). -/
theorem chi_sum_eq_cast_dirichletSum (p : ℕ) [Fact p.Prime] :
    (∑ x : ZMod p, AnalyticL.chi_p p x * (x.val : ℂ)) = (XAltHminus.dirichletSum p : ℂ) :=
  (cast_dirichletSum_eq_chi_sum p).symm

/-- **МОСТ ℤ ↔ ℂ (W-E5-арифметика, generic)**: (h₋(p) : ℂ) = hminusDirichlet p (χ_p)
при p ≥ 5 (копия `AnalyticMerge.hminus_complex_eq`, источник — a1_hminus_int вместо xac_hminus). -/
theorem bridge_hminus_complex (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) :
    (XAltHminus.hminus p : ℂ) = AnalyticL.hminusDirichlet p (AnalyticL.chi_p p) := by
  have hpC : (p : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.Prime.ne_zero (Fact.out : p.Prime))
  have hS : (XAltHminus.dirichletSum p : ℂ) = -(p : ℂ) * (XAltHminus.hminus p : ℂ) := by
    rw [dirichletSum_eq_neg_mul_hminus p hp5]
    simp
  unfold AnalyticL.hminusDirichlet
  rw [chi_sum_eq_cast_dirichletSum p]
  rw [hS]
  field_simp [hpC]

/-- glueGoal (χ-форма) ⟹ glue_goal_form_int (ℤ-форма h₋) при p ≥ 5 (мост §3). -/
theorem glue_goal_form_int_of_glueGoal (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p)
    (hglue : AnalyticL.glueGoal p) : glue_goal_form_int p := by
  unfold glue_goal_form_int
  calc
    (XAltHminus.hminus p : ℂ) = AnalyticL.hminusDirichlet p (AnalyticL.chi_p p) :=
      bridge_hminus_complex p hp5
    _ = (Real.sqrt (p : ℝ) : ℂ) / (Real.pi : ℂ) *
          DirichletCharacter.LFunction (AnalyticL.chi_p p) 1 := hglue

/-- Вычислимое χ-значение: hminusDirichlet 7 (χ₇) = −(1/7)·Σ_{a mod 7} χ₇(a)·a = 1
(мост bridge_hminus_complex + численные dirichletSum_7/hminus_7). -/
theorem hminusDirichlet_7 : AnalyticL.hminusDirichlet 7 (AnalyticL.chi_p 7) = 1 := by
  calc
    AnalyticL.hminusDirichlet 7 (AnalyticL.chi_p 7) = (XAltHminus.hminus 7 : ℂ) :=
      (bridge_hminus_complex 7 (by norm_num : 5 ≤ 7)).symm
    _ = 1 := by simp [hminus_7]

-- =====================================================================
-- §4. Витрины p = 7: E-D-цель из special-значения (E-C-гипотеза) — «мини-мастер»
-- =====================================================================

/-- Витрина: если L(χ₇, 1) = π/√7 (это E-C `AnalyticL.specialValueGoal 7 K` при
classNumber K = 1, т.е. численно для K7), то glue_goal_form 7: проверка согласованности
констант: (√7/π)·(π/√7) = 1 = hminusDirichlet 7 (χ₇). -/
theorem glue_goal_form_7_of_specialValue
    (hL : DirichletCharacter.LFunction (AnalyticL.chi_p 7) 1 =
      ((Real.pi : ℂ) / (Real.sqrt (7 : ℝ) : ℂ))) : glue_goal_form 7 := by
  unfold glue_goal_form AnalyticL.glueGoal
  norm_num -- (7 : ℕ)-касты в (p : ℝ)-подстановке → OfNat-форма, единая с hL/hR
  have hsqrt : (Real.sqrt (7 : ℝ) : ℂ) ≠ 0 := by
    intro h
    exact (Real.sqrt_pos.2 (by norm_num : 0 < (7 : ℝ))).ne' (Complex.ofReal_injective h)
  have hpi : (Real.pi : ℂ) ≠ 0 := by
    intro h
    exact Real.pi_ne_zero (Complex.ofReal_injective h)
  have hR : (Real.sqrt (7 : ℝ) : ℂ) / (Real.pi : ℂ) *
        DirichletCharacter.LFunction (AnalyticL.chi_p 7) 1 = 1 := by
    rw [hL]
    field_simp [hsqrt, hpi]
  rw [hminusDirichlet_7, hR]

/-- **Мини-мастер p = 7 (аналог `AnalyticMerge.master_classNumber_analytic`/ED11)**: при
E-D-ядре hglue (glueGoal 7) и E-C-спецзначении hspec (specialValueGoal 7 K, discr K = −7)
получаем h₋(7) = classNumber K в ℂ. Путь: glueGoal → glue_goal_form_int (мост §3) →
подстановка L(χ₇,1) = π·h(K)/√7 → полевая алгебра ((√7/π)·(π·h/√7) = h; √7 ≠ 0, π ≠ 0). -/
theorem hminus7_eq_classNumber_of_specialValue (K : Type) [Field K] [NumberField K]
    (hdiscr : NumberField.discr K = -((7 : ℤ))) (hglue : AnalyticL.glueGoal 7)
    (hspec : AnalyticL.specialValueGoal 7 K) :
    (XAltHminus.hminus 7 : ℂ) = (NumberField.classNumber K : ℂ) := by
  have hfull : glue_goal_form_int 7 := glue_goal_form_int_of_glueGoal 7 (by norm_num : 5 ≤ 7) hglue
  have hL : DirichletCharacter.LFunction (AnalyticL.chi_p 7) 1 =
      ((Real.pi : ℂ) * (NumberField.classNumber K : ℂ)) / (Real.sqrt (7 : ℝ) : ℂ) :=
    hspec hdiscr
  have hsqrt : (Real.sqrt (7 : ℝ) : ℂ) ≠ 0 := by
    intro h
    exact (Real.sqrt_pos.2 (by norm_num : 0 < (7 : ℝ))).ne' (Complex.ofReal_injective h)
  have hpi : (Real.pi : ℂ) ≠ 0 := by
    intro h
    exact Real.pi_ne_zero (Complex.ofReal_injective h)
  calc
    (XAltHminus.hminus 7 : ℂ)
        = (Real.sqrt (7 : ℝ) : ℂ) / (Real.pi : ℂ) *
            DirichletCharacter.LFunction (AnalyticL.chi_p 7) 1 := hfull
    _ = (Real.sqrt (7 : ℝ) : ℂ) / (Real.pi : ℂ) *
          (((Real.pi : ℂ) * (NumberField.classNumber K : ℂ)) /
            (Real.sqrt (7 : ℝ) : ℂ)) := by rw [hL]
    _ = (NumberField.classNumber K : ℂ) := by
          field_simp [hsqrt, hpi]

/-- Численный итог витрины p = 7 при известных значениях: glueGoal 7 + L(χ₇,1) = π/√7
влекут финальную форму (classNumber-гипотеза вынесена отдельно; h₋(7) = 1 численно уже
доказан в `hminus_7`, classNumber K7 = 1 — WitnessP7.witness7_classNumber_one). -/
theorem glue_goal_form_final_int_7_of_specialValue (K : Type) [Field K] [NumberField K]
    (hdiscr : NumberField.discr K = -((7 : ℤ))) (hglue : AnalyticL.glueGoal 7)
    (hspec : AnalyticL.specialValueGoal 7 K) : glue_goal_form_final_int 7 K := by
  intro _hdiscr
  exact hminus7_eq_classNumber_of_specialValue K hdiscr hglue hspec

-- =====================================================================
-- §5. #check-ПРОТОКОЛ: аналитический аппарат mathlib @5aedf732 для пути (б)
--      (конечная формула Дирихле). Все имена компилируются в этом снапшоте.
-- =====================================================================

-- --- цели репозитория (def-имена фиксации; см. также analytic_merge §4, analytic_L §3) ---
#check AnalyticL.glueGoal
#check AnalyticL.glueGoalFinal
#check AnalyticL.specialValueGoal
#check AnalyticL.hminusDirichlet
#check AnalyticL.chi_p
#check AnalyticL.chi_p_neg_one
#check AnalyticL.chi_p_odd
#check XAltHminus.hminus
#check XAltHminus.dirichletSum
#check XAltHminus.a1_hminus_int
-- (имена-ориентиры ℤ-формы: AnalyticMerge.glueFull / master_classNumber_analytic / glue_final —
--  analytic_merge.lean §4–§5; модуль AnalyticMerge сюда не импортирован (нет olean'ов
--  x_alt_convolve/x_alt_master), поэтому #check на них не делаем; эквивалент glueFull —
--  def glue_goal_form_int выше)

-- --- L-функции Дирихле: аналитическое продолжение, ФУ (есть!) ---
#check DirichletCharacter.LFunction
#check DirichletCharacter.completedLFunction
#check DirichletCharacter.gammaFactor
#check DirichletCharacter.rootNumber
#check DirichletCharacter.IsPrimitive.completedLFunction_one_sub
#check DirichletCharacter.differentiableAt_LFunction
#check riemannZeta_two
#check riemannZeta_two_mul_nat
#check riemannZeta_neg_nat_eq_bernoulli
#check bernoulli

-- --- HurwitzZeta-значения (HurwitzZetaValues.lean): НЕ покрывают s = 1 (см. TODO файла) ---
#check HurwitzZeta.hurwitzZeta_neg_nat
#check HurwitzZeta.cosZeta_two_mul_nat
#check HurwitzZeta.sinZeta_two_mul_nat_add_one
#check Polynomial.bernoulli

-- --- digamma (Mathlib.Analysis.SpecialFunctions.Gamma.Digamma): есть база (отражение,
-- --- рекуррентность); НЕТ значений в рациональных точках (TODO: Gauss integral rep.) ---
#check Complex.digamma
#check Complex.digamma_one_sub
#check Complex.digamma_apply_add_nat
#check Complex.digamma_nat_add_one

-- =====================================================================
-- §6. Численные витрины p = 43, 67 + glue_summary (ИТОГ: h₋ = classNumber)
--      python3.10-контроль (ср. ath/docs/glue_goal_notes.md, classnos_ref.csv):
--        S(43) = Σ_{a=1}^{42} (a/43)·a = −43 ⟹ h₋(43) = −S/43 = 1,
--        S(67) = Σ_{a=1}^{66} (a/67)·a = −67 ⟹ h₋(67) = −S/67 = 1.
--      Механика — как для 7/11/19/23 (§2): norm_num-перебор слагаемых суммы
--      Дирихле (Mathlib.Tactic.NormNum.LegendreSymbol). specialValue-для-43/67
--      НЕ строится (residue K43/K67 не в analytic_special: только K7/K11/K23);
--      мастер-численный для 43/67 уже есть в x_alt_master_cn.lean (master_cn43/
--      master_cn67) — НЕ дублируется. Здесь: hminusDirichlet-вычисления (мост §3)
--      и витрина-таблица h₋(p) = classNumber K_p.
-- =====================================================================

instance prime43 : Fact (Nat.Prime 43) := ⟨by decide⟩
instance prime67 : Fact (Nat.Prime 67) := ⟨by decide⟩

/-- p = 43: S(43) = Σ (a/43)·a = −43. python: значения (a/43), a = 1..42 дают
сумму −43 ⟹ h₋(43) = 1 (43 ≡ 3 mod 4, ср. hminus_7/11/19/23 в §2). -/
theorem dirichletSum_43 : XAltHminus.dirichletSum 43 = -43 := by
  norm_num [XAltHminus.dirichletSum, Finset.sum_range_succ]

/-- p = 67: S(67) = Σ (a/67)·a = −67. -/
theorem dirichletSum_67 : XAltHminus.dirichletSum 67 = -67 := by
  norm_num [XAltHminus.dirichletSum, Finset.sum_range_succ]

/-- h₋(43) = −S(43)/43 = 1. -/
theorem hminus_43 : XAltHminus.hminus 43 = 1 := by
  unfold XAltHminus.hminus
  rw [dirichletSum_43]
  norm_num

/-- h₋(67) = −S(67)/67 = 1. -/
theorem hminus_67 : XAltHminus.hminus 67 = 1 := by
  unfold XAltHminus.hminus
  rw [dirichletSum_67]
  norm_num

/-- Вычислимое χ-значение: hminusDirichlet 43 (χ₄₃) = −(1/43)·Σ_{a mod 43} χ₄₃(a)·a = 1
(hminusDirichlet — конечная сумма по ZMod 43; мост bridge_hminus_complex (χ-сумма =
каст dirichletSum, §3) + численные dirichletSum_43/hminus_43). -/
theorem hminusDirichlet_43 : AnalyticL.hminusDirichlet 43 (AnalyticL.chi_p 43) = 1 := by
  calc
    AnalyticL.hminusDirichlet 43 (AnalyticL.chi_p 43) = (XAltHminus.hminus 43 : ℂ) :=
      (bridge_hminus_complex 43 (by norm_num : 5 ≤ 43)).symm
    _ = 1 := by simp [hminus_43]

/-- Вычислимое χ-значение: hminusDirichlet 67 (χ₆₇) = −(1/67)·Σ_{a mod 67} χ₆₇(a)·a = 1. -/
theorem hminusDirichlet_67 : AnalyticL.hminusDirichlet 67 (AnalyticL.chi_p 67) = 1 := by
  calc
    AnalyticL.hminusDirichlet 67 (AnalyticL.chi_p 67) = (XAltHminus.hminus 67 : ℂ) :=
      (bridge_hminus_complex 67 (by norm_num : 5 ≤ 67)).symm
    _ = 1 := by simp [hminus_67]

-- ------------------------------------------------------------------
-- Итоговая витрина (4): h₋(p) = classNumber K_p (ℤ-каст) для p = 7,11,19,23,43,67.
-- h₋-сторона — численные суммы Дирихле этого файла (1,1,1,3,1,1); classNumber-сторона —
-- безусловные свидетели: WitnessP7 (p = 7), WitnessP19 (p = 19), WitnessP23 (p = 23, A2),
-- WitnessMore.K11/K43/K67 (p = 11, 43, 67). K_p = ℚ[X]/(X²−X+c), c = (1+p)/4.
-- ------------------------------------------------------------------

/-- h₋(7) = classNumber K7 (K7 = ℚ[X]/(X²−X+2); WitnessP7). -/
theorem hminus7_eq_classNumber :
    XAltHminus.hminus 7 = (NumberField.classNumber (WitnessP7.K7) : ℤ) := by
  rw [hminus_7, WitnessP7.witness7_classNumber_one]
  norm_num

/-- h₋(11) = classNumber K11 (K11 = ℚ[X]/(X²−X+3); WitnessMore.K11). -/
theorem hminus11_eq_classNumber :
    XAltHminus.hminus 11 = (NumberField.classNumber (WitnessMore.K11.K11) : ℤ) := by
  rw [hminus_11, WitnessMore.K11.witness11_classNumber_one]
  norm_num

/-- h₋(19) = classNumber K19 (K19 = ℚ[X]/(X²−X+5); WitnessP19). -/
theorem hminus19_eq_classNumber :
    XAltHminus.hminus 19 = (NumberField.classNumber (WitnessP19.K19) : ℤ) := by
  rw [hminus_19, WitnessP19.witness19_classNumber_one]
  norm_num

/-- h₋(23) = classNumber K23 (K23 = ℚ[X]/(X²−X+6); classNumber K23 = 3 — A2,
WitnessP23.classNumber_K23_eq_three). -/
theorem hminus23_eq_classNumber :
    XAltHminus.hminus 23 = (NumberField.classNumber (WitnessP23.K23) : ℤ) := by
  rw [hminus_23, WitnessP23.classNumber_K23_eq_three]
  norm_num

/-- h₋(43) = classNumber K43 (K43 = ℚ[X]/(X²−X+11); WitnessMore.K43). -/
theorem hminus43_eq_classNumber :
    XAltHminus.hminus 43 = (NumberField.classNumber (WitnessMore.K43.K43) : ℤ) := by
  rw [hminus_43, WitnessMore.K43.witness43_classNumber_one]
  norm_num

/-- h₋(67) = classNumber K67 (K67 = ℚ[X]/(X²−X+17); WitnessMore.K67). -/
theorem hminus67_eq_classNumber :
    XAltHminus.hminus 67 = (NumberField.classNumber (WitnessMore.K67.K67) : ℤ) := by
  rw [hminus_67, WitnessMore.K67.witness67_classNumber_one]
  norm_num

/-- **glue_summary (ИТОГ-витрина)**: таблица h₋(p) = classNumber K_p для
p = 7, 11, 19, 23, 43, 67 — значения (1,1,1,3,1,1) = (1,1,1,3,1,1) (как ℤ-равенства).
Согласуется с мастер-теоремами x_alt_master_cn.lean: X(n/p) = −(n/p)·(b+1)·classNumber K_p
(master_cn7/11/19/23/43/67) и с класс-числами ℚ(√−p) (WitnessP7/P19/P23/WitnessMore). -/
theorem glue_summary :
    XAltHminus.hminus 7 = (NumberField.classNumber (WitnessP7.K7) : ℤ) ∧
    XAltHminus.hminus 11 = (NumberField.classNumber (WitnessMore.K11.K11) : ℤ) ∧
    XAltHminus.hminus 19 = (NumberField.classNumber (WitnessP19.K19) : ℤ) ∧
    XAltHminus.hminus 23 = (NumberField.classNumber (WitnessP23.K23) : ℤ) ∧
    XAltHminus.hminus 43 = (NumberField.classNumber (WitnessMore.K43.K43) : ℤ) ∧
    XAltHminus.hminus 67 = (NumberField.classNumber (WitnessMore.K67.K67) : ℤ) := by
  constructor
  · exact hminus7_eq_classNumber
  constructor
  · exact hminus11_eq_classNumber
  constructor
  · exact hminus19_eq_classNumber
  constructor
  · exact hminus23_eq_classNumber
  constructor
  · exact hminus43_eq_classNumber
  · exact hminus67_eq_classNumber

end GlueProbe
