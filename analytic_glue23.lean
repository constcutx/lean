import analytic_special
import analytic_merge
import x_alt_hminus
import x_alt_master_cn
import p23_final_assemble

/-!
# analytic_glue23.lean — E-D-СШИВКА для p = 23 (namespace `AnalyticGlue23`)

h₋(23) = (√23/π)·L(1, χ₂₃) = classNumber K23 = 3 — АНАЛИТИЧЕСКИ, modulo
ζ-факторизации hfac (как E-C в analytic_special.lean; p = 23, K23 = ℚ(√−23)).

## Ингредиенты (все rc=0, 0 sorry/axiom; чужие файлы НЕ тронуты)

* **E-C (analytic_special.lean, §11)**: при гипотезе факторизации
    `hfac : ∀ s : ℂ, 1 < s.re → NumberField.dedekindZeta K23 s =
            riemannZeta s * DirichletCharacter.LFunction (AnalyticL.chi_p 23) s`
  (`AnalyticSpecial.specialValue_K23_of_factorization`) значение
    L(1, χ₂₃) = π·h(K23)/√23,
  а с A2 (`WitnessP23.classNumber_K23_eq_three : classNumber K23 = 3`,
  p23_final_assemble.lean):
    L(1, χ₂₃) = π·3/√23   (`specialValue_K23_three` ниже);
* **численно (x_alt_master_cn.lean, §2c)**: h₋(23) = 3
  (`XAltMasterCN.hminus23_eq_three`, мост к `WitnessHminus.wh_hminus23`);
* **полевая алгебра** (§1): (√23/π)·(π·3/√23) = 3 в ℝ и в ℂ
  (`field23_real`, `field23_complex`; √23 ≠ 0, π ≠ 0).

## Итог (E-D modulo hfac; ср. AnalyticMerge.glueFull/glueFullFinal/glueGoal для p = 23)

* `glue23     (hfac) : (hminus 23 : ℂ) = (√23 : ℂ)/(π : ℂ) · L(1, χ₂₃)`
  — «hres» h₋(23) = (√23/π)·L(1,χ₂₃) (форма AnalyticMerge.glueFull / AnalyticL.glueGoal
  для p = 23; доказывается: обе части равны 3 — L(1,χ₂₃) = 3π/√23 из E-C+A2,
  h₋(23) = 3 численно);
* `glue23_three (hfac) : (hminus 23 : ℂ) = 3` — (4): h₋(23) = 3 аналитически;
* `glue23_cn    (hfac) : (hminus 23 : ℤ) = (classNumber K23 : ℤ)`
  — (5): полная E-D-сшивка для p = 23 modulo hfac (через (4)-ℂ-форму и
  `Int.cast_injective` + classNumber_K23_eq_three); ср. `AnalyticMerge.glueFullFinal`;
* `glueFull23 (hfac) : AnalyticMerge.glueFull 23` и
  `glueGoal23  (hfac) : AnalyticL.glueGoal 23` — переформулировки glue23 в
  готовых формах каркаса analytic_merge/analytic_L (для p = 23).

Правило имён: ПОЛНЫЕ имена (без open чужих namespace). 0 sorry/axiom/admit/unsafe.
-/

noncomputable section

open Complex
open scoped Real

namespace AnalyticGlue23

-- =====================================================================
-- §1. ПОЛЕВАЯ АЛГЕБРА: (√23/π)·(π·3/√23) = 3 (в ℝ и в ℂ; √23 ≠ 0, π ≠ 0)
-- =====================================================================

/-- (√23/π)·(π·3/√23) = 3 в ℝ (`field_simp` с √23 ≠ 0, π ≠ 0). -/
theorem field23_real :
    Real.sqrt (23 : ℝ) / Real.pi * (Real.pi * (3 : ℝ) / Real.sqrt (23 : ℝ)) = (3 : ℝ) := by
  field_simp [(Real.sqrt_pos_of_pos (show (0 : ℝ) < (23 : ℝ) by norm_num)).ne', Real.pi_ne_zero]

/-- (√23/π)·(π·3/√23) = 3 в ℂ (касты ℝ→ℂ `Complex.ofReal`; `norm_num` сводит
к полевому тождеству над атомами ↑√23, ↑π). -/
theorem field23_complex :
    (Real.sqrt (23 : ℝ) : ℂ) / (Real.pi : ℂ) *
      (((Real.pi * (3 : ℝ)) / Real.sqrt (23 : ℝ)) : ℂ) = (3 : ℂ) := by
  norm_num

-- =====================================================================
-- §2. СПЕЦЗНАЧЕНИЕ: L(1, χ₂₃) = π·3/√23 при hfac (E-C + A2: h(K23) = 3)
-- =====================================================================

/-- L(1, χ₂₃) = π·3/√23 при гипотезе факторизации hfac (подстановка
`classNumber_K23_eq_three` (h(K23) = 3, A2) в `specialValue_K23_of_factorization`
(E-C): L(1,χ₂₃) = π·h(K23)/√23). -/
theorem specialValue_K23_three
    (hfac : ∀ s : ℂ, 1 < s.re → NumberField.dedekindZeta (WitnessP23.K23) s =
      riemannZeta s * DirichletCharacter.LFunction (AnalyticL.chi_p 23) s) :
    DirichletCharacter.LFunction (AnalyticL.chi_p 23) 1 =
      (((Real.pi * (3 : ℝ)) / Real.sqrt (23 : ℝ)) : ℂ) := by
  calc
    DirichletCharacter.LFunction (AnalyticL.chi_p 23) 1 =
        (((Real.pi * (NumberField.classNumber (WitnessP23.K23) : ℝ)) /
            Real.sqrt (23 : ℝ)) : ℂ) :=
      AnalyticSpecial.specialValue_K23_of_factorization hfac
    _ = (((Real.pi * (3 : ℝ)) / Real.sqrt (23 : ℝ)) : ℂ) := by
      norm_num [WitnessP23.classNumber_K23_eq_three]

-- =====================================================================
-- §3. E-D «hres» для p = 23: h₋(23) = (√23/π)·L(1, χ₂₃)  [modulo hfac]
-- =====================================================================

/-- **E-D-сшивка (hres-форма)** для p = 23: h₋(23) = (√23/π)·L(1, χ₂₃)
(тип — ровно тело `AnalyticMerge.glueFull 23` / `AnalyticL.glueGoal 23`-эквивалент
на XAltHminus-форме). Доказательство: обе части равны 3 — h₋(23) = 3 численно
(`hminus23_eq_three`), L(1,χ₂₃) = π·3/√23 из E-C+A2 (`specialValue_K23_three`),
и (√23/π)·(π·3/√23) = 3 (`field23_complex`). -/
theorem glue23
    (hfac : ∀ s : ℂ, 1 < s.re → NumberField.dedekindZeta (WitnessP23.K23) s =
      riemannZeta s * DirichletCharacter.LFunction (AnalyticL.chi_p 23) s) :
    (XAltHminus.hminus 23 : ℂ) =
      (Real.sqrt (23 : ℝ) : ℂ) / (Real.pi : ℂ) *
        DirichletCharacter.LFunction (AnalyticL.chi_p 23) 1 := by
  calc
    (XAltHminus.hminus 23 : ℂ) = (3 : ℂ) := by
      norm_num [XAltMasterCN.hminus23_eq_three]
    _ = (Real.sqrt (23 : ℝ) : ℂ) / (Real.pi : ℂ) *
          DirichletCharacter.LFunction (AnalyticL.chi_p 23) 1 := by
      rw [specialValue_K23_three hfac]
      norm_num

/-- glue23 в готовой форме каркаса `AnalyticMerge.glueFull` (p = 23). -/
theorem glueFull23
    (hfac : ∀ s : ℂ, 1 < s.re → NumberField.dedekindZeta (WitnessP23.K23) s =
      riemannZeta s * DirichletCharacter.LFunction (AnalyticL.chi_p 23) s) :
    AnalyticMerge.glueFull 23 := by
  unfold AnalyticMerge.glueFull
  exact glue23 hfac

/-- glue23 в χ-форме `AnalyticL.glueGoal` (p = 23): мост §3 analytic_merge
(`hminus_complex_eq`, h₋ ↔ hminusDirichlet при p ≥ 5) + glue23. -/
theorem glueGoal23
    (hfac : ∀ s : ℂ, 1 < s.re → NumberField.dedekindZeta (WitnessP23.K23) s =
      riemannZeta s * DirichletCharacter.LFunction (AnalyticL.chi_p 23) s) :
    AnalyticL.glueGoal 23 := by
  unfold AnalyticL.glueGoal
  calc
    AnalyticL.hminusDirichlet 23 (AnalyticL.chi_p 23) = (XAltHminus.hminus 23 : ℂ) := by
      exact (AnalyticMerge.hminus_complex_eq 23 (by norm_num : 5 ≤ 23)).symm
    _ = (Real.sqrt (23 : ℝ) : ℂ) / (Real.pi : ℂ) *
          DirichletCharacter.LFunction (AnalyticL.chi_p 23) 1 := glue23 hfac

-- =====================================================================
-- §4. ИТОГИ с числом классов: h₋(23) = 3 = classNumber K23 (modulo hfac)
-- =====================================================================

/-- h₋(23) = 3 в ℂ (аналитически: glue23 + specialValue + (√23/π)·(π·3/√23) = 3). -/
theorem glue23_three
    (hfac : ∀ s : ℂ, 1 < s.re → NumberField.dedekindZeta (WitnessP23.K23) s =
      riemannZeta s * DirichletCharacter.LFunction (AnalyticL.chi_p 23) s) :
    (XAltHminus.hminus 23 : ℂ) = (3 : ℂ) := by
  calc
    (XAltHminus.hminus 23 : ℂ) =
        (Real.sqrt (23 : ℝ) : ℂ) / (Real.pi : ℂ) *
          DirichletCharacter.LFunction (AnalyticL.chi_p 23) 1 := glue23 hfac
    _ = (3 : ℂ) := by
      rw [specialValue_K23_three hfac]
      norm_num

/-- **ПОЛНАЯ E-D-СШИВКА для p = 23 (modulo hfac)**: h₋(23) = classNumber K23.
Путь: (4)-ℂ-форма `glue23_three` (h₋(23) = 3 в ℂ) + `classNumber_K23_eq_three`
(h(K23) = 3, A2) ⟹ равенство кастов в ℂ, инъективность `Int.cast` ℤ → ℂ
(`Int.cast_injective`) ⟹ равенство в ℤ. Зеркало `AnalyticMerge.glueFullFinal`/
`master_classNumber_analytic` для p = 23 (ср. E-D-каркас analytic_merge.lean §5). -/
theorem glue23_cn
    (hfac : ∀ s : ℂ, 1 < s.re → NumberField.dedekindZeta (WitnessP23.K23) s =
      riemannZeta s * DirichletCharacter.LFunction (AnalyticL.chi_p 23) s) :
    (XAltHminus.hminus 23 : ℤ) = (NumberField.classNumber (WitnessP23.K23) : ℤ) := by
  -- (4)-ℂ-форма: h₋(23) = 3 в ℂ (E-D modulo hfac)
  have h4 : (XAltHminus.hminus 23 : ℂ) = (3 : ℂ) := glue23_three hfac
  -- инъективность каста ℤ → ℂ: h₋(23) = 3 в ℤ
  have hz : XAltHminus.hminus 23 = (3 : ℤ) := by
    exact Int.cast_injective (α := ℂ) h4
  -- A2: classNumber K23 = 3 (как ℕ), откуда (classNumber K23 : ℤ) = 3
  calc
    (XAltHminus.hminus 23 : ℤ) = (3 : ℤ) := by
      norm_num [hz]
    _ = (NumberField.classNumber (WitnessP23.K23) : ℤ) := by
      norm_num [WitnessP23.classNumber_K23_eq_three]

/-- E-D-сшивка в ℂ-класс-числовой форме (зеркало `AnalyticMerge.glueFullFinal 23
(WitnessP23.K23) hdiscr` без discr-гипотезы): h₋(23) = classNumber K23 в ℂ
(modulo hfac). -/
theorem glue23_cn_complex
    (hfac : ∀ s : ℂ, 1 < s.re → NumberField.dedekindZeta (WitnessP23.K23) s =
      riemannZeta s * DirichletCharacter.LFunction (AnalyticL.chi_p 23) s) :
    (XAltHminus.hminus 23 : ℂ) = (NumberField.classNumber (WitnessP23.K23) : ℂ) := by
  calc
    (XAltHminus.hminus 23 : ℂ) = (3 : ℂ) := glue23_three hfac
    _ = (NumberField.classNumber (WitnessP23.K23) : ℂ) := by
      norm_num [WitnessP23.classNumber_K23_eq_three]

end AnalyticGlue23
