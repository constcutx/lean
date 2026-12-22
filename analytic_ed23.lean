import coeff_identity23_final
import analytic_merge
import analytic_special
import x_alt_hminus
import Mathlib.Tactic.NormNum.LegendreSymbol

/-! Сборка (проект ath/lean; нужны olean'ы E-блока в ath/lean / .lake/build/lib/lean):
```
LEAN_PATH=/home/cc/src/wmw/ath/lean lake env lean -R . analytic_ed23.lean
```
-/

set_option linter.unnecessarySeqFocus false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false

/-!
# analytic_ed23.lean — E-D СШИВКА для p = 23 (namespace `AnalyticED23`)

ПОЛНАЯ АНАЛИТИЧЕСКАЯ цепочка для p = 23 с БЕЗУСЛОВНЫМ специальным значением
(в отличие от p = 11 в analytic_ed11.lean, где ζ-факторизация осталась
гипотезой hfac): коэффициентное тождество для K23 ДОКАЗАНО
(`CoeffIdentity23Final.coeffIdentityK23_proved`, W-D2, coeff_identity23_final.lean),
поэтому ζ_K23(s) = ζ(s)·L(s,χ₂₃) на Re s > 1 и L(1,χ₂₃) = 3π/√23
(`CoeffIdentity23Final.specialValue_K23_unconditional`) — БЕЗУСЛОВНЫЕ теоремы.

    ШАГ 1  ζ_K23(s) = ζ(s)·L(s,χ₂₃)  на Re s > 1 — БЕЗУСЛОВНО (`ed23_zeta_factor`)
    ШАГ 2  residue ζ_K23 = π·h(K23)/√23 — БЕЗУСЛОВНО (`ed23_residue`,
           analytic_special §10: torsionOrder=2, regulator=1, r1=0, r2=1,
           discr=−23 — всё доказано для K23 = WitnessP23.K23);
           умножение пределов ⟹ L(1,χ₂₃) = π·h(K23)/√23 — БЕЗУСЛОВНО
           (`ed23_specialValue_h`; analytic_special §11) и, при h(K23) = 3 (A2:
           `WitnessP23.classNumber_K23_eq_three`), L(1,χ₂₃) = 3π/√23 —
           БЕЗУСЛОВНО (`ed23_specialValue` = `specialValue_K23_unconditional`)
    ШАГ 3  h₋(23) = (√23/π)·L(1,χ₂₃) — формула Дирихле (`AnalyticL.glueGoal 23`,
           W-E5). Аналитическое ядро W-E5 (конечная сумма Дирихле ↔ L(1,χ))
           остаётся RESEARCH-целью; для p = 23 здесь даны ДВА пути:
           (а) СТРУКТУРНЫЙ (зеркало ed11): при гипотезе `hglue : glueGoal 23`
               мост `ed23_hminus_complex_eq` (БЕЗУСЛОВНО) + подстановка
               безусловного specialValue (ШАГ 2) ⟹ h₋(23) = classNumber K23
               в ℂ и ℤ (`ed23_hminus_eq_classNumber_c/_z`) + Prop-формы
               (`ed23_glueFullFinal`, `ed23_glueGoalFinal`);
           (б) ЧИСЛЕННОЕ ЗАМЫКАНИЕ (p = 23 специфично): h₋(23) = 3 прямым
               вычислением суммы Дирихле (`ed23_hminus23` — ср. GlueProbe/
               master_cn23), L(1,χ₂₃) = 3π/√23 безусловно (ШАГ 2) ⟹
               `ed23_hminusDirichlet` (hminusDirichlet 23 (χ₂₃) = 3),
               `ed23_glueGoal : AnalyticL.glueGoal 23` БЕЗУСЛОВНО (закрытие
               W-E5 в численной форме для p = 23), `ed23_glueFull`,
               `ed23_hminus_eq_classNumber_num_c/_z` и финалы
               `ed23_glueFullFinal_num`/`ed23_glueGoalFinal_num` БЕЗУСЛОВНО.
    ШАГ 4  МАСТЕР: xam_master (p = 23, b = 5 или b = 10 — первообразные корни
           mod 23!) + мост h₋(23) = classNumber K23
           ⟹ X_{T/2}(n/23) = −(n/23)·(b+1)·classNumber K23
           (`master_ed23_5`, `master_ed23_10` при hglue; `master_ed23_5_num`,
           `master_ed23_10_num` — БЕЗУСЛОВНО; `glue_final_ed23_5/_10` и
           `_num` — полные теоремы в Prop-форме каркаса).

## ⚠️ Параметр b для p = 23 (в отличие от p = 11!)

Для p = 11 база b = 10 НЕ годится (10 ≡ −1 mod 11 имеет порядок 2). Для
p = 23 и b = 10, и b = 5 — ПЕРВООБРАЗНЫЕ КОРНИ по модулю 23 (полный период
дроби 1/23 длины 22):
    5^22 = 1, 5^11 = 22 = −1, 5^2 = 2 ≠ 1  ⟹ orderOf (5 : ZMod 23) = 22;
   10^22 = 1, 10^11 = 22 = −1, 10^2 = 8 ≠ 1 ⟹ orderOf (10 : ZMod 23) = 22.
Численные витрины (сверено python-ом ДО Lean): X(1/23) = −(b+1)·h₋(23) =
−(b+1)·3, т.е. для b = 5: X = −18, для b = 7: X = −24, для b = 10: X = −33
(см. `ed23_x1_5`/`ed23_x1_10` в §3).

Правило имён: только ПОЛНЫЕ имена (без open чужих namespace).
0 sorry/axiom/admit/unsafe; rc = 0.
-/

noncomputable section

open Complex
open scoped Real

namespace AnalyticED23

-- =====================================================================
-- §0. Арифметика h₋(23) (прямое вычисление по определению; БЕЗ свидетелей;
--      в §2 даёт численное замыкание W-E5 для p = 23)
-- =====================================================================

/-- Σ_{a=0}^{22} (a/23)·a = −69: прямое вычисление суммы Дирихле
(значения `legendreSym 23 (a : ℤ)` для a = 0..22 считает norm_num;
ср. `GlueProbe.dirichletSum_23` и `master_cn23`). -/
theorem ed23_dirichletSum : XAltHminus.dirichletSum 23 = -69 := by
  norm_num [XAltHminus.dirichletSum, Finset.sum_range_succ]

/-- h₋(23) = −(dirichletSum 23)/23 = 3: прямое вычисление по определению
(ср. `GlueProbe.hminus_23`, `XAltMasterCN.wh_hminus23`). -/
theorem ed23_hminus23 : XAltHminus.hminus 23 = 3 := by
  unfold XAltHminus.hminus
  rw [ed23_dirichletSum]
  norm_num

-- =====================================================================
-- §1. ШАГ 1 + ШАГ 2 (БЕЗУСЛОВНО: коэффициентное тождество W-D2 доказано,
--      coeff_identity23_final.lean — в отличие от p = 11, где это hfac)
-- =====================================================================

/-- ШАГ 1, БЕЗУСЛОВНО (W-D3 для K23): ζ_K23(s) = ζ(s)·L(s,χ₂₃) при Re s > 1.
Сборка: `CoeffIdentity23Final.coeffIdentityK23_proved` (W-D2, coeff_identity23_final)
→ `AnalyticCoeff23.zetaK23_factor_of_coeffIdentity`. -/
theorem ed23_zeta_factor {s : ℂ} (hs : 1 < s.re) :
    NumberField.dedekindZeta (WitnessP23.K23) s =
      riemannZeta s * DirichletCharacter.LFunction (AnalyticL.chi_p 23) s :=
  CoeffIdentity23Final.zetaK23_unconditional hs

/-- ШАГ 1 в hfac-форме (сигнатура analytic_special §11), БЕЗУСЛОВНО. -/
theorem ed23_hfac :
    ∀ s : ℂ, 1 < s.re →
      NumberField.dedekindZeta (WitnessP23.K23) s =
        riemannZeta s * DirichletCharacter.LFunction (AnalyticL.chi_p 23) s := fun s hs =>
  CoeffIdentity23Final.zetaK23_unconditional hs

/-- ШАГ 2(а), БЕЗУСЛОВНО (E-C(1)/W-E1 для K23): residue ζ_K23 =
π·classNumber(K23)/√23 (подстановка r1=0, r2=1, reg=1, torsion=2, discr=−23
в `dedekindZeta_residue_def`; torsionOrder_K23/regulator_K23 — analytic_special
§8–§9; discr_K23 — WitnessP23). -/
theorem ed23_residue :
    NumberField.dedekindZeta_residue (WitnessP23.K23) =
      (Real.pi * (NumberField.classNumber (WitnessP23.K23) : ℝ)) / Real.sqrt (23 : ℝ) :=
  AnalyticSpecial.dedekindZeta_residue_K23

/-- residue ζ_K23 = 3π/√23 — БЕЗУСЛОВНО (при h(K23) = 3 из A2:
`WitnessP23.classNumber_K23_eq_three`; analytic_special §10). -/
theorem ed23_residue_three :
    NumberField.dedekindZeta_residue (WitnessP23.K23) = 3 * Real.pi / Real.sqrt (23 : ℝ) :=
  AnalyticSpecial.dedekindZeta_residue_K23_three

/-- ШАГ 2(б), E-C(2)/W-E2, БЕЗУСЛОВНО: L(1, χ₂₃) = π·classNumber(K23)/√23.
Доказательство (analytic_special §11): умножение пределов при s → 1⁺ —
(s−1)·ζ_K23(s) → residue и (s−1)·ζ(s)·L(s,χ₂₃) → 1·L(1,χ₂₃) (χ₂₃ ≠ 1);
левая часть равна правой по безусловной факторизации ШАГ 1 (`ed23_zeta_factor`),
residue посчитан в `ed23_residue`. -/
theorem ed23_specialValue_h :
    DirichletCharacter.LFunction (AnalyticL.chi_p 23) 1 =
      (((Real.pi * (NumberField.classNumber (WitnessP23.K23) : ℝ)) /
        Real.sqrt (23 : ℝ)) : ℂ) :=
  AnalyticSpecial.specialValue_K23_of_factorization
    (fun s hs => CoeffIdentity23Final.zetaK23_unconditional hs)

/-- **ШАГ 2(в), ГЛАВНОЕ НОВОЕ, БЕЗУСЛОВНО**: L(1, χ₂₃) = 3π/√23
(при h(K23) = 3 из A2; прямая ссылка на
`CoeffIdentity23Final.specialValue_K23_unconditional`). Именно это специальное
значение в analytic_ed11 оставалось под гипотезой факторизации hfac. -/
theorem ed23_specialValue :
    DirichletCharacter.LFunction (AnalyticL.chi_p 23) 1 =
      ((3 * Real.pi / Real.sqrt (23 : ℝ)) : ℂ) :=
  CoeffIdentity23Final.specialValue_K23_unconditional

/-- ШАГ 2 в форме каркаса `AnalyticL.specialValueGoal 23 K23`, БЕЗУСЛОВНО
(discr-гипотеза внутри def закрывается `WitnessP23.discr_K23`). -/
theorem ed23_specialValueGoal :
    AnalyticL.specialValueGoal 23 (WitnessP23.K23) := by
  intro _hdiscr
  simpa [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast] using
    (ed23_specialValue_h)

-- =====================================================================
-- §2. ШАГ 3 (E-D): мосты и h₋(23) = classNumber K23
-- =====================================================================

/-- Мост ℤ↔ℂ (БЕЗУСЛОВНО, AnalyticMerge §3): (h₋(23) : ℂ) =
hminusDirichlet 23 χ₂₃ = −(1/23)·Σ_{a mod 23} χ₂₃(a)·a (p ≥ 5). -/
theorem ed23_hminus_complex_eq :
    (XAltHminus.hminus 23 : ℂ) = AnalyticL.hminusDirichlet 23 (AnalyticL.chi_p 23) :=
  AnalyticMerge.hminus_complex_eq 23 (by norm_num : 5 ≤ 23)

/-- Обратный мост форм «hres»: glueFull (h₋-форма) ⟹ glueGoal (χ-форма
`AnalyticL.glueGoal 23`; нужен для `master_classNumber_analytic`). -/
theorem glueGoal_of_glueFull_ed23 (hfull : AnalyticMerge.glueFull 23) :
    AnalyticL.glueGoal 23 := by
  unfold AnalyticL.glueGoal
  calc
    AnalyticL.hminusDirichlet 23 (AnalyticL.chi_p 23) = (XAltHminus.hminus 23 : ℂ) :=
      (AnalyticMerge.hminus_complex_eq 23 (by norm_num : 5 ≤ 23)).symm
    _ = (Real.sqrt (23 : ℝ) : ℂ) / (Real.pi : ℂ) *
          DirichletCharacter.LFunction (AnalyticL.chi_p 23) 1 := hfull

/-- Вычислимое χ-значение: hminusDirichlet 23 (χ₂₃) = 3 (мост
`ed23_hminus_complex_eq` + численный `ed23_hminus23`). -/
theorem ed23_hminusDirichlet :
    AnalyticL.hminusDirichlet 23 (AnalyticL.chi_p 23) = 3 := by
  calc
    AnalyticL.hminusDirichlet 23 (AnalyticL.chi_p 23) = (XAltHminus.hminus 23 : ℂ) :=
      (AnalyticMerge.hminus_complex_eq 23 (by norm_num : 5 ≤ 23)).symm
    _ = 3 := by
      rw [ed23_hminus23]
      norm_num

/-- **ЗАМЫКАНИЕ W-E5 (χ-форма) для p = 23, БЕЗУСЛОВНО**:
`AnalyticL.glueGoal 23`, т.е. hminusDirichlet 23 (χ₂₃) = (√23/π)·L(1,χ₂₃).
Путь: hminusDirichlet 23 (χ₂₃) = 3 (`ed23_hminusDirichlet`, численно:
h₋(23) = 3 прямым вычислением) и L(1,χ₂₃) = 3π/√23 (`ed23_specialValue`,
безусловно), а (√23/π)·(3π/√23) = 3 (полевая алгебра; √23 ≠ 0, π ≠ 0).
Аналитическое ядро формулы Дирихле (конечная сумма ↔ L(1,χ)) в общем виде
остаётся открытым, но ДЛЯ p = 23 цель W-E5 закрыта (численно по h₋(23)). -/
theorem ed23_glueGoal : AnalyticL.glueGoal 23 := by
  unfold AnalyticL.glueGoal
  rw [ed23_hminusDirichlet]
  have hsqrt : (Real.sqrt (23 : ℝ) : ℂ) ≠ 0 := by
    intro h
    exact (Real.sqrt_pos.2 (by norm_num : 0 < (23 : ℝ))).ne' (Complex.ofReal_injective h)
  have hpi : (Real.pi : ℂ) ≠ 0 := by
    intro h
    exact Real.pi_ne_zero (Complex.ofReal_injective h)
  have hR : (Real.sqrt (23 : ℝ) : ℂ) / (Real.pi : ℂ) *
        DirichletCharacter.LFunction (AnalyticL.chi_p 23) 1 = 3 := by
    rw [ed23_specialValue]
    field_simp [hsqrt, hpi]
  exact hR.symm

/-- ЗАМЫКАНИЕ W-E5 (ℤ-форма h₋) для p = 23, БЕЗУСЛОВНО: glueFull 23
(h₋(23) : ℂ) = (√23/π)·L(1,χ₂₃) (из `ed23_glueGoal` мостом §2). -/
theorem ed23_glueFull : AnalyticMerge.glueFull 23 :=
  AnalyticMerge.glueFull_of_glueGoal 23 (by norm_num : 5 ≤ 23) ed23_glueGoal

/-- **ШАГ 3 (E-D, ℂ-форма; СТРУКТУРНЫЙ ВАРИАНТ при гипотезе W-E5)**: при
`hglue : AnalyticL.glueGoal 23` (формула Дирихле в χ-форме; аналитическое
ядро W-E5 — RESEARCH-цель, для p = 23 численно закрыта в `ed23_glueGoal`)
имеем h₋(23) = classNumber K23 в ℂ — БЕЗУСЛОВНО по specialValue (в отличие
от ed11 здесь НЕ нужна гипотеза факторизации hfac: ШАГ 1 безусловен).
Путь: hglue → glueFull (мост §2) → подстановка L(1,χ₂₃) = π·h/√23
(`ed23_specialValueGoal` + `discr_K23`) → полевая алгебра (√23/π)·(π·h/√23) = h. -/
theorem ed23_hminus_eq_classNumber_c (hglue : AnalyticL.glueGoal 23) :
    (XAltHminus.hminus 23 : ℂ) = (NumberField.classNumber (WitnessP23.K23) : ℂ) := by
  have hpR : 0 < (23 : ℝ) := by norm_num
  have hsqrt : (Real.sqrt (23 : ℝ) : ℂ) ≠ 0 := by
    intro h
    exact (Real.sqrt_pos.2 hpR).ne' (Complex.ofReal_injective h)
  have hpi : (Real.pi : ℂ) ≠ 0 := by
    intro h
    exact Real.pi_ne_zero (Complex.ofReal_injective h)
  have hfull : AnalyticMerge.glueFull 23 :=
    AnalyticMerge.glueFull_of_glueGoal 23 (by norm_num : 5 ≤ 23) hglue
  have hspec : AnalyticL.specialValueGoal 23 (WitnessP23.K23) := ed23_specialValueGoal
  have hdiscr : NumberField.discr (WitnessP23.K23) = -((23 : ℤ)) :=
    WitnessP23.discr_K23
  have hL : DirichletCharacter.LFunction (AnalyticL.chi_p 23) 1 =
      ((Real.pi : ℂ) * (NumberField.classNumber (WitnessP23.K23) : ℂ)) /
        (Real.sqrt (23 : ℝ) : ℂ) := hspec hdiscr
  calc
    (XAltHminus.hminus 23 : ℂ)
        = (Real.sqrt (23 : ℝ) : ℂ) / (Real.pi : ℂ) *
            DirichletCharacter.LFunction (AnalyticL.chi_p 23) 1 := hfull
    _ = (Real.sqrt (23 : ℝ) : ℂ) / (Real.pi : ℂ) *
          (((Real.pi : ℂ) * (NumberField.classNumber (WitnessP23.K23) : ℂ)) /
            (Real.sqrt (23 : ℝ) : ℂ)) := by rw [hL]
    _ = (NumberField.classNumber (WitnessP23.K23) : ℂ) := by
          field_simp [hsqrt, hpi]

/-- **ШАГ 3 (ℤ-форма; структурный вариант при hglue)**: h₋(23) = classNumber K23
в ℤ (каст ℂ→ℤ инъективен: `Int.cast_injective`). -/
theorem ed23_hminus_eq_classNumber_z (hglue : AnalyticL.glueGoal 23) :
    XAltHminus.hminus 23 = (NumberField.classNumber (WitnessP23.K23) : ℤ) := by
  apply (Int.cast_injective (α := ℂ))
  push_cast
  exact ed23_hminus_eq_classNumber_c hglue

/-- **ШАГ 3 (ℂ-форма), БЕЗУСЛОВНО** (численное замыкание p = 23):
h₋(23) = 3 (прямое вычисление, `ed23_hminus23`) = classNumber K23
(`WitnessP23.classNumber_K23_eq_three`, A2). -/
theorem ed23_hminus_eq_classNumber_num_c :
    (XAltHminus.hminus 23 : ℂ) = (NumberField.classNumber (WitnessP23.K23) : ℂ) := by
  rw [ed23_hminus23]
  norm_num [WitnessP23.classNumber_K23_eq_three]

/-- **ШАГ 3 (ℤ-форма), БЕЗУСЛОВНО**: h₋(23) = classNumber K23 (каст из ℂ-формы). -/
theorem ed23_hminus_eq_classNumber_num_z :
    XAltHminus.hminus 23 = (NumberField.classNumber (WitnessP23.K23) : ℤ) := by
  exact_mod_cast ed23_hminus_eq_classNumber_num_c

/-- E-D финал в Prop-форме `AnalyticMerge.glueFullFinal 23 K23` (при hglue;
discr-гипотеза внутри def закрывается `WitnessP23.discr_K23`). -/
theorem ed23_glueFullFinal (hglue : AnalyticL.glueGoal 23) :
    AnalyticMerge.glueFullFinal 23 (WitnessP23.K23) := by
  intro _hdiscr
  exact ed23_hminus_eq_classNumber_c hglue

/-- E-D финал в χ-форме `AnalyticL.glueGoalFinal 23 K23` (при hglue;
hminusDirichlet ↔ h₋ — мост §2). -/
theorem ed23_glueGoalFinal (hglue : AnalyticL.glueGoal 23) :
    AnalyticL.glueGoalFinal 23 (WitnessP23.K23) := by
  intro _hdiscr
  calc
    AnalyticL.hminusDirichlet 23 (AnalyticL.chi_p 23) = (XAltHminus.hminus 23 : ℂ) :=
      (AnalyticMerge.hminus_complex_eq 23 (by norm_num : 5 ≤ 23)).symm
    _ = (NumberField.classNumber (WitnessP23.K23) : ℂ) :=
          ed23_hminus_eq_classNumber_c hglue

/-- E-D финал `AnalyticMerge.glueFullFinal 23 K23`, БЕЗУСЛОВНО (численно:
h₋(23) = 3 = classNumber K23). -/
theorem ed23_glueFullFinal_num : AnalyticMerge.glueFullFinal 23 (WitnessP23.K23) := by
  intro _hdiscr
  exact ed23_hminus_eq_classNumber_num_c

/-- E-D финал `AnalyticL.glueGoalFinal 23 K23`, БЕЗУСЛОВНО (χ-форма;
мост §2 + численное h₋(23) = 3 = classNumber K23). -/
theorem ed23_glueGoalFinal_num : AnalyticL.glueGoalFinal 23 (WitnessP23.K23) := by
  intro _hdiscr
  calc
    AnalyticL.hminusDirichlet 23 (AnalyticL.chi_p 23) = (XAltHminus.hminus 23 : ℂ) :=
      (AnalyticMerge.hminus_complex_eq 23 (by norm_num : 5 ≤ 23)).symm
    _ = (NumberField.classNumber (WitnessP23.K23) : ℂ) :=
          ed23_hminus_eq_classNumber_num_c

-- =====================================================================
-- §3. ШАГ 4: МАСТЕР X_{T/2}(n/23) = −(n/23)·(b+1)·classNumber K23
--      (b = 5 и b = 10 — первообразные корни mod 23: ПОЛНЫЙ период!)
-- =====================================================================

/-- порядок элемента в ZMod p равен N, если b^N = 1 (N ≠ 0) и b^d ≠ 1 для всех
собственных делителей d | N, d < N (копия AnalyticED11.orderOf_zmod_eq_of_pow;
нужна, чтобы не импортировать тяжёлую witness-цепочку x_alt_master_cn). -/
lemma orderOf_zmod_eq_of_pow {p b N : ℕ} (hN : N ≠ 0)
    (hpow : (b : ZMod p) ^ N = 1)
    (hne : ∀ d : ℕ, d ∣ N → d < N → (b : ZMod p) ^ d ≠ 1) :
    orderOf (b : ZMod p) = N := by
  have hdvd : orderOf (b : ZMod p) ∣ N :=
    (orderOf_dvd_iff_pow_eq_one (x := (b : ZMod p))).mpr hpow
  apply le_antisymm
  · exact Nat.le_of_dvd (Nat.pos_of_ne_zero hN) hdvd
  · by_contra hlt
    have hord_ne : orderOf (b : ZMod p) ≠ N := by
      intro heq
      exact hlt (le_of_eq heq.symm)
    have hlt' : orderOf (b : ZMod p) < N :=
      lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_ne_zero hN) hdvd) hord_ne
    exact (hne (orderOf (b : ZMod p)) hdvd hlt') (pow_orderOf_eq_one (x := (b : ZMod p)))

/-- **5 — первообразный корень по модулю 23**: 5^22 = 1 и 5^d ≠ 1 для всех
собственных делителей d | 22 (d = 1, 2, 11) ⟹ orderOf (5 : ZMod 23) = 22 = p−1
(full-reptend база b = 5 для p = 23; 5¹¹ ≡ −1 (mod 23)). -/
lemma hord5_ed23 : orderOf (5 : ZMod 23) = 22 := by
  refine orderOf_zmod_eq_of_pow (p := 23) (b := 5) (N := 22) (by norm_num) ?_ ?_
  · decide
  · intro d hd hlt
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd (by norm_num)
    have hcases : d = 1 ∨ d = 2 ∨ d = 11 := by
      interval_cases d <;> norm_num at hd <;> decide
    rcases hcases with rfl | rfl | rfl
    · decide
    · decide
    · decide

/-- **10 — первообразный корень по модулю 23**: 10^22 = 1 и 10^d ≠ 1 для всех
собственных делителей d | 22 ⟹ orderOf (10 : ZMod 23) = 22 = p−1.
(В отличие от p = 11, где 10 ≡ −1 (mod 11) имел порядок 2, для p = 23
база b = 10 ДАЁТ полный период дроби 1/23: 10¹¹ ≡ −1 (mod 23).) -/
lemma hord10_ed23 : orderOf (10 : ZMod 23) = 22 := by
  refine orderOf_zmod_eq_of_pow (p := 23) (b := 10) (N := 22) (by norm_num) ?_ ?_
  · decide
  · intro d hd hlt
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd (by norm_num)
    have hcases : d = 1 ∨ d = 2 ∨ d = 11 := by
      interval_cases d <;> norm_num at hd <;> decide
    rcases hcases with rfl | rfl | rfl
    · decide
    · decide
    · decide

/-- **МАСТЕР (E-D, p = 23; общий b)** при гипотезе формулы Дирихле
`hglue : AnalyticL.glueGoal 23`: для 1 ≤ n < 23, полного периода b
(orderOf (b : ZMod 23) = 22, b ⊥ 23):
    X_{T/2}(n/23) = −(n/23)·(b+1)·classNumber K23
(в ℤ-записи; K23 = WitnessP23.K23 = ℚ(√−23)) — полный АНАЛИТИЧЕСКИЙ путь
БЕЗ численных h₋/classNumber инстансов и БЕЗ гипотезы ζ-факторизации
(ШАГ 2 безусловен). Сборка: xam_master (x_alt_master) + мост
h₋(23) = classNumber K23 в ℤ (`ed23_hminus_eq_classNumber_z`). -/
theorem master_ed23 (b : ℕ) (hcop : Nat.Coprime b 23)
    (hord : orderOf (b : ZMod 23) = 22) (hglue : AnalyticL.glueGoal 23)
    (n : ℕ) (hn1 : 1 ≤ n) (hnp : n < 23) :
    XAltNumerator.xn_X 23 b n =
      -(legendreSym 23 (n : ℤ)) * ((b : ℤ) + 1) *
        (NumberField.classNumber (WitnessP23.K23) : ℤ) := by
  have hX := XAltMaster.xam_master (p := 23) (b := b) (n := n)
    (hp7 := by norm_num) (hp4 := by norm_num) (hcop := hcop) (hord := hord) hn1 hnp
  have hbridge_z : XAltHminus.hminus 23 =
      (NumberField.classNumber (WitnessP23.K23) : ℤ) :=
    ed23_hminus_eq_classNumber_z hglue
  calc
    XAltNumerator.xn_X 23 b n
        = -(legendreSym 23 (n : ℤ)) * ((b : ℤ) + 1) * XAltHminus.hminus 23 := hX
    _ = -(legendreSym 23 (n : ℤ)) * ((b : ℤ) + 1) *
          (NumberField.classNumber (WitnessP23.K23) : ℤ) := by
          rw [hbridge_z]

/-- **МАСТЕР (p = 23; общий b), БЕЗУСЛОВНО** (численно: h₋(23) = 3 =
classNumber K23, `ed23_hminus_eq_classNumber_num_z`): для 1 ≤ n < 23 и
полного периода b: X_{T/2}(n/23) = −(n/23)·(b+1)·classNumber K23. -/
theorem master_ed23_num (b : ℕ) (hcop : Nat.Coprime b 23)
    (hord : orderOf (b : ZMod 23) = 22)
    (n : ℕ) (hn1 : 1 ≤ n) (hnp : n < 23) :
    XAltNumerator.xn_X 23 b n =
      -(legendreSym 23 (n : ℤ)) * ((b : ℤ) + 1) *
        (NumberField.classNumber (WitnessP23.K23) : ℤ) := by
  have hX := XAltMaster.xam_master (p := 23) (b := b) (n := n)
    (hp7 := by norm_num) (hp4 := by norm_num) (hcop := hcop) (hord := hord) hn1 hnp
  have hbridge_z : XAltHminus.hminus 23 =
      (NumberField.classNumber (WitnessP23.K23) : ℤ) :=
    ed23_hminus_eq_classNumber_num_z
  calc
    XAltNumerator.xn_X 23 b n
        = -(legendreSym 23 (n : ℤ)) * ((b : ℤ) + 1) * XAltHminus.hminus 23 := hX
    _ = -(legendreSym 23 (n : ℤ)) * ((b : ℤ) + 1) *
          (NumberField.classNumber (WitnessP23.K23) : ℤ) := by
          rw [hbridge_z]

/-- **МАСТЕР (p = 23, b = 5)** при hglue: X_{T/2}(n/23) = −(n/23)·6·classNumber K23
(коэффициент b+1 = 6; ср. численный инстанс master_cn23 (b = 5, X = −18)). -/
theorem master_ed23_5 (hglue : AnalyticL.glueGoal 23) (n : ℕ) (hn1 : 1 ≤ n) (hnp : n < 23) :
    XAltNumerator.xn_X 23 5 n =
      -(legendreSym 23 (n : ℤ)) * ((5 : ℤ) + 1) *
        (NumberField.classNumber (WitnessP23.K23) : ℤ) :=
  master_ed23 5 (by norm_num : Nat.Coprime 5 23) hord5_ed23 hglue n hn1 hnp

/-- **МАСТЕР (p = 23, b = 10)** при hglue: X_{T/2}(n/23) = −(n/23)·11·classNumber K23
(коэффициент b+1 = 11; b = 10 — полный период, в отличие от p = 11!). -/
theorem master_ed23_10 (hglue : AnalyticL.glueGoal 23) (n : ℕ) (hn1 : 1 ≤ n) (hnp : n < 23) :
    XAltNumerator.xn_X 23 10 n =
      -(legendreSym 23 (n : ℤ)) * ((10 : ℤ) + 1) *
        (NumberField.classNumber (WitnessP23.K23) : ℤ) :=
  master_ed23 10 (by norm_num : Nat.Coprime 10 23) hord10_ed23 hglue n hn1 hnp

/-- **МАСТЕР (p = 23, b = 5), БЕЗУСЛОВНО**: X_{T/2}(n/23) = −(n/23)·6·classNumber K23. -/
theorem master_ed23_5_num (n : ℕ) (hn1 : 1 ≤ n) (hnp : n < 23) :
    XAltNumerator.xn_X 23 5 n =
      -(legendreSym 23 (n : ℤ)) * ((5 : ℤ) + 1) *
        (NumberField.classNumber (WitnessP23.K23) : ℤ) :=
  master_ed23_num 5 (by norm_num : Nat.Coprime 5 23) hord5_ed23 n hn1 hnp

/-- **МАСТЕР (p = 23, b = 10), БЕЗУСЛОВНО**: X_{T/2}(n/23) = −(n/23)·11·classNumber K23. -/
theorem master_ed23_10_num (n : ℕ) (hn1 : 1 ≤ n) (hnp : n < 23) :
    XAltNumerator.xn_X 23 10 n =
      -(legendreSym 23 (n : ℤ)) * ((10 : ℤ) + 1) *
        (NumberField.classNumber (WitnessP23.K23) : ℤ) :=
  master_ed23_num 10 (by norm_num : Nat.Coprime 10 23) hord10_ed23 n hn1 hnp

/-- **ПОЛНАЯ теорема в Prop-форме каркаса** `AnalyticMerge.glue_final 23 b n K23`
при hglue (шаг 3 карты analytic_merge): все xam-условия p=23/b/n + discr K23 = −23 +
glueFull + specialValueGoal, влекущие X(n/23) = −(n/23)·(b+1)·classNumber K23.
Доказательство: intro всех гипотез → glueFull ⟹ glueGoal (мост §2) →
`AnalyticMerge.master_classNumber_analytic` (готовая сборка «последней мили»). -/
theorem glue_final_ed23 (b : ℕ) (hglue : AnalyticL.glueGoal 23)
    (n : ℕ) (hn1 : 1 ≤ n) (hnp : n < 23) :
    AnalyticMerge.glue_final 23 b n (WitnessP23.K23) := by
  intro hdiscr h7 h4 hcop hord hn1' hnp' hfull hspec
  have hglue' : AnalyticL.glueGoal 23 := glueGoal_of_glueFull_ed23 hfull
  exact AnalyticMerge.master_classNumber_analytic (p := 23) (b := b) (n := n)
    (K := WitnessP23.K23) h7 h4 hcop hord hn1' hnp' hdiscr hglue' hspec

/-- **ПОЛНАЯ теорема `AnalyticMerge.glue_final 23 b n K23`, БЕЗУСЛОВНО**:
численное замыкание p = 23 (h₋(23) = 3 = classNumber K23) закрывает шаги 2b/2c
каркаса для ЛЮБОГО b (гипотезы def'а, включая orderOf = 22 и glueFull,
остаются условиями def'а; заключение выводится из xam_master +
`ed23_hminus_eq_classNumber_num_c`). -/
theorem glue_final_ed23_num (b : ℕ) (n : ℕ) (hn1 : 1 ≤ n) (hnp : n < 23) :
    AnalyticMerge.glue_final 23 b n (WitnessP23.K23) := by
  intro hdiscr h7 h4 hcop hord hn1' hnp' hfull hspec
  have hxam : XAltNumerator.xn_X 23 b n =
      -(legendreSym 23 (n : ℤ)) * ((b : ℤ) + 1) * XAltHminus.hminus 23 :=
    XAltMaster.xam_master (p := 23) (b := b) (n := n) h7 h4 hcop hord hn1' hnp'
  exact AnalyticMerge.master_classNumber (p := 23) (b := b) (n := n)
    (K := WitnessP23.K23) hxam ed23_hminus_eq_classNumber_num_c

/-- Полная Prop-форма для b = 5 при hglue. -/
theorem glue_final_ed23_5 (hglue : AnalyticL.glueGoal 23)
    (n : ℕ) (hn1 : 1 ≤ n) (hnp : n < 23) :
    AnalyticMerge.glue_final 23 5 n (WitnessP23.K23) :=
  glue_final_ed23 5 hglue n hn1 hnp

/-- Полная Prop-форма для b = 10 при hglue. -/
theorem glue_final_ed23_10 (hglue : AnalyticL.glueGoal 23)
    (n : ℕ) (hn1 : 1 ≤ n) (hnp : n < 23) :
    AnalyticMerge.glue_final 23 10 n (WitnessP23.K23) :=
  glue_final_ed23 10 hglue n hn1 hnp

/-- Полная Prop-форма для b = 5, БЕЗУСЛОВНО. -/
theorem glue_final_ed23_5_num (n : ℕ) (hn1 : 1 ≤ n) (hnp : n < 23) :
    AnalyticMerge.glue_final 23 5 n (WitnessP23.K23) :=
  glue_final_ed23_num 5 n hn1 hnp

/-- Полная Prop-форма для b = 10, БЕЗУСЛОВНО. -/
theorem glue_final_ed23_10_num (n : ℕ) (hn1 : 1 ≤ n) (hnp : n < 23) :
    AnalyticMerge.glue_final 23 10 n (WitnessP23.K23) :=
  glue_final_ed23_num 10 n hn1 hnp

/-- Численная витрина (n = 1, b = 5): X_{T/2}(1/23) = −(5+1)·h₋(23) = −18
(сверено python-ом: знакопеременная сумма цифр полного 22-значного периода
дроби 1/23 в базе 5 равна −18). -/
theorem ed23_x1_5 : XAltNumerator.xn_X 23 5 1 = -18 := by
  have h := master_ed23_5_num 1 (by norm_num : 1 ≤ 1) (by norm_num : 1 < 23)
  rw [h]
  rw [WitnessP23.classNumber_K23_eq_three]
  norm_num

/-- Численная витрина (n = 1, b = 10): X_{T/2}(1/23) = −(10+1)·h₋(23) = −33
(сверено python-ом: знакопеременная сумма цифр полного 22-значного периода
дроби 1/23 в базе 10: 0.0434782608695652173913… равна −33). -/
theorem ed23_x1_10 : XAltNumerator.xn_X 23 10 1 = -33 := by
  have h := master_ed23_10_num 1 (by norm_num : 1 ≤ 1) (by norm_num : 1 < 23)
  rw [h]
  rw [WitnessP23.classNumber_K23_eq_three]
  norm_num

/-!
# ИТОГ: что собрано и что осталось

Собрано (rc=0, 0 sorry/axiom; namespace AnalyticED23):

* БЕЗУСЛОВНО (новое для p = 23 — ζ-факторизация доказана, coeff_identity23_final):
  ed23_zeta_factor (ζ_K23 = ζ·L на Re s > 1), ed23_residue / ed23_residue_three
  (residue ζ_K23 = π·h(K23)/√23 = 3π/√23), ed23_specialValue_h / ed23_specialValue
  (L(1,χ₂₃) = π·h(K23)/√23 = 3π/√23), ed23_specialValueGoal;
  ed23_dirichletSum (Σχ(a)·a = −69), ed23_hminus23 (h₋(23) = 3 — прямое
  вычисление); мост ed23_hminus_complex_eq; ed23_hminusDirichlet
  (hminusDirichlet 23 (χ₂₃) = 3); ed23_glueGoal / ed23_glueFull — ЧИСЛЕННОЕ
  ЗАМЫКАНИЕ W-E5 для p = 23 (формула Дирихле h₋ = (√23/π)·L(1,χ₂₃) в обеих
  формах каркаса, 3 = (√23/π)·(3π/√23));
  ed23_hminus_eq_classNumber_num_c/_z (h₋(23) = classNumber K23),
  ed23_glueFullFinal_num / ed23_glueGoalFinal_num;
  hord5_ed23 / hord10_ed23 (5 и 10 — первообразные корни mod 23, порядок 22);
  master_ed23_num / master_ed23_5_num / master_ed23_10_num
  (X(n/23) = −(n/23)·(b+1)·classNumber K23 БЕЗУСЛОВНО),
  glue_final_ed23_num / glue_final_ed23_5_num / glue_final_ed23_10_num
  (полная Prop-форма БЕЗУСЛОВНО);
  численные витрины ed23_x1_5 (X = −18), ed23_x1_10 (X = −33).
* modulo hglue : AnalyticL.glueGoal 23 (аналитическое ядро W-E5; для p = 23
  численно закрыто в ed23_glueGoal — см. выше): структурные зеркала ed11 —
  ed23_hminus_eq_classNumber_c/_z (h₋(23) = classNumber K23),
  ed23_glueFullFinal, ed23_glueGoalFinal, master_ed23 (общий b) +
  master_ed23_5 / master_ed23_10, glue_final_ed23 (общий b) +
  glue_final_ed23_5 / glue_final_ed23_10.

Осталось (внешние зоны):
  1. W-E5 в ОБЩЕМ виде (не численно): доказать `AnalyticL.glueGoal p` для
     произвольного p ≡ 3 (mod 4) (конечная сумма Дирихле ↔ L(1,χ_p);
     аналитическое ядро; для p = 23 численно закрыто — ed23_glueGoal,
     для p = 7, 11, 19 численные h₋-свидетели в GlueProbe).
  2. Численные витрины класса-числа для других p (classNumber K23 = 3 уже
     в p23_final_assemble.lean: WitnessP23.classNumber_K23_eq_three).
-/

end AnalyticED23
