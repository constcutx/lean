import coeff_identity_final
import coeff_identity7_final
import coeff_identity19_final
import analytic_special
import analytic_special7
import analytic_merge
import witness_p19
import x_alt_hminus
import Mathlib.Tactic.NormNum.LegendreSymbol
/-! Сборка (проект ath/lean; нужны olean'ы: coeff_identity_final, coeff_identity19_final,
analytic_special, analytic_special7, analytic_merge, witness_p19 — в ath/lean и
.lake/build/lib/lean):
```
LEAN_PATH=/home/cc/src/wmw/ath/lean lake env lean -R . analytic_ed7_11_19.lean
```
-/

set_option linter.unnecessarySeqFocus false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false

/-!
# analytic_ed7_11_19.lean — ЧИСЛЕННЫЕ ЗАМЫКАНИЯ glueGoal (W-E5) для p = 7, 11, 19
(namespace `AnalyticEDPsmall`; продолжение серии analytic_ed11/analytic_ed23)

Для каждого p ∈ {7, 11, 19} (все p ≡ 3 mod 4) собирается цепочка
«residue → L(1,χ_p) = π·h(K_p)/√p → численно h₋(p) = classNumber K_p» и
ЧИСЛЕННОЕ ЗАМЫКАНИЕ цели W-E5 `AnalyticL.glueGoal p`
(hminusDirichlet p (χ_p) = (√p/π)·L(1,χ_p)):

* **p = 11 — БЕЗУСЛОВНО** (УСИЛЕНИЕ analytic_ed11): коэффициентное тождество
  для K11 ДОКАЗАНО (`CoeffIdentityFinal.coeffIdentityK11_proved`, coeff_identity_final.lean)
  ⟹ ζ_K11(s) = ζ(s)·L(s,χ₁₁) на Re s > 1 (`ed11_zeta_factor`) ⟹
  L(1,χ₁₁) = π·h(K11)/√11 (`ed11_specialValue_h_unconditional`), численно при
  h(K11) = 1 (`AnalyticSpecial.classNumber_K11_eq_one`) L(1,χ₁₁) = π/√11
  (`ed11_specialValue_unconditional`) ⟹ `ed11_glueGoal_unconditional` /
  `ed11_glueGoal_closed : AnalyticL.glueGoal 11` (hminusDirichlet 11 χ₁₁ = 1 =
  (√11/π)·(π/√11)); мосты h₋(11) = classNumber K11 (численно)
  `ed11_hminus_eq_classNumber_num_c/_z`; Prop-формы `ed11_glueFullFinal_num`,
  `ed11_glueGoalFinal_num`; МАСТЕР p = 11, b = 2 (первообразный корень mod 11):
  X_{T/2}(n/11) = −(n/11)·3·classNumber K11 (`master_ed11_num`,
  `glue_final_ed11_num`; витрина `ed11_x1_2` = −3).

* **p = 7 — БЕЗУСЛОВНО** (УСИЛЕНИЕ: коэффициентное тождество для K7 ДОКАЗАНО —
  `CoeffIdentity7Final.coeffIdentityK7_proved`, coeff_identity7_final.lean):
  ζ_K7(s) = ζ(s)·L(s,χ₇) на Re s > 1 (`ed7_zeta_factor` = `ed7_hfac_unconditional`);
  residue ζ_K7 = π·h(K7)/√7 и h(K7) = 1 БЕЗУСЛОВНЫ (analytic_special7:
  `dedekindZeta_residue_K7`, `classNumber_K7_eq_one`); специальное значение
  L(1,χ₇) = π·h(K7)/√7 (`ed7_specialValue_h_unconditional`) и численно
  L(1,χ₇) = π/√7 (`ed7_specialValue_unconditional` =
  `CoeffIdentity7Final.specialValue_K7_unconditional`);
  ЧИСЛЕННОЕ ЗАМЫКАНИЕ glueGoal 7: hminusDirichlet 7 χ₇ = 1 = (√7/π)·(π/√7)
  (`ed7_glueGoal_unconditional` = `ed7_glueGoal_closed`, `ed7_glueFull_unconditional`);
  мосты h₋(7) = classNumber K7 БЕЗУСЛОВНО (численно),
  `ed7_glueFullFinal_num`/`ed7_glueGoalFinal_num`;
  МАСТЕР p = 7, b = 3: X_{T/2}(n/7) = −(n/7)·4·classNumber K7
  (`master_ed7_num`, `glue_final_ed7_num`; витрина `ed7_x1_3` = −4).
* **p = 19 — БЕЗУСЛОВНО** (УСИЛЕНИЕ: коэффициентное тождество для K19 ДОКАЗАНО —
  `CoeffIdentity19Final.coeffIdentityK19_proved`, coeff_identity19_final.lean —
  снимает hfac19): ζ_K19(s) = ζ(s)·L(s,χ₁₉) на Re s > 1 (`ed19_zeta_factor` =
  `ed19_hfac_unconditional`); residue ζ_K19 = π·h(K19)/√19 БЕЗУСЛОВНО
  (`dedekindZeta_residue_K19` из ed19_torsionOrder/ed19_regulator) и численно
  residue = π/√19 (`ed19_residue_value`, h(K19) = 1: `ed19_classNumber_eq_one`);
  специальное значение L(1,χ₁₉) = π·h(K19)/√19 (`ed19_specialValue_h_unconditional`)
  и численно L(1,χ₁₉) = π/√19 (`ed19_specialValue_unconditional`;
  то же утверждение в coeff_identity19_final — `specialValue_K19_unconditional`);
  ЧИСЛЕННОЕ ЗАМЫКАНИЕ glueGoal 19: hminusDirichlet 19 χ₁₉ = 1 = (√19/π)·(π/√19)
  (`ed19_glueGoal_unconditional` = `ed19_glueGoal_closed`, `ed19_glueFull_unconditional`);
  мосты h₋(19) = classNumber K19 БЕЗУСЛОВНО (численно),
  `ed19_glueFullFinal_num`/`ed19_glueGoalFinal_num`;
  МАСТЕР p = 19, b = 2: X_{T/2}(n/19) = −(n/19)·3·classNumber K19
  (`master_ed19_num`, `glue_final_ed19_num`; витрина `ed19_x1_2` = −3).
  Прежние hfac-версии (`ed19_*_of_factorization`) оставлены как legacy.

Аналитическое ядро W-E5 (конечная сумма Дирихле ↔ L(1,χ_p) в ОБЩЕМ виде)
остаётся RESEARCH-целью; ДЛЯ p = 7, 11, 19 цель закрыта ЧИСЛЕННО по
h₋(p) (прямое norm_num-вычисление суммы Дирихле: S(p) = −p·h₋(p), h₋ = 1,1,1)
и специальному значению L(1,χ_p) (для p = 11, 7, 19 безусловно — коэффициентные
тождества coeff_identity_final/coeff_identity7_final/coeff_identity19_final).
и специальному значению L(1,χ_p) (для p = 11, 7 безусловно — коэффициентные
тождества coeff_identity_final/coeff_identity7_final, для p = 19 при hfac19).

Правило имён: только ПОЛНЫЕ имена (без open чужих namespace).
0 sorry/axiom/admit/unsafe; rc = 0.
-/

noncomputable section

open Complex
open scoped Real NumberField Topology
open Filter

namespace AnalyticEDPsmall

/-- p = 19 простое (инстанс для `AnalyticL.chi_p 19`/`glueGoal 19`; в mathlib
и импортируемых файлах готового нет). -/
instance : Fact (Nat.Prime 19) := ⟨by norm_num⟩

-- =====================================================================
-- §0. Общий помощник: порядок элемента ZMod p равен N, если b^N = 1 и
--      b^d ≠ 1 для всех собственных делителей d | N (копия ed23/ed11).
-- =====================================================================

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

-- =====================================================================
-- §1. p = 11: БЕЗУСЛОВНАЯ цепочка (coeffIdentityK11_proved снимает hfac)
-- =====================================================================

/-- Σ_{a=0}^{10} (a/11)·a = −11 (norm_num; ср. AnalyticED11.ed11_dirichletSum). -/
theorem ed11_dirichletSum : XAltHminus.dirichletSum 11 = -11 := by
  norm_num [XAltHminus.dirichletSum, Finset.sum_range_succ]

/-- h₋(11) = −(dirichletSum 11)/11 = 1 (прямое вычисление). -/
theorem ed11_hminus11 : XAltHminus.hminus 11 = 1 := by
  unfold XAltHminus.hminus
  rw [ed11_dirichletSum]
  norm_num

/-- Мост ℤ↔ℂ: (h₋(11) : ℂ) = hminusDirichlet 11 χ₁₁ (БЕЗУСЛОВНО). -/
theorem ed11_hminus_complex_eq :
    (XAltHminus.hminus 11 : ℂ) = AnalyticL.hminusDirichlet 11 (AnalyticL.chi_p 11) :=
  AnalyticMerge.hminus_complex_eq 11 (by norm_num : 5 ≤ 11)

/-- Вычислимое χ-значение: hminusDirichlet 11 (χ₁₁) = 1. -/
theorem ed11_hminusDirichlet :
    AnalyticL.hminusDirichlet 11 (AnalyticL.chi_p 11) = 1 := by
  calc
    AnalyticL.hminusDirichlet 11 (AnalyticL.chi_p 11) = (XAltHminus.hminus 11 : ℂ) :=
      (ed11_hminus_complex_eq).symm
    _ = 1 := by
      rw [ed11_hminus11]
      norm_num

/-- h(K11) = 1 (мост AnalyticSpecial §14: WitnessMore witness11_classNumber_one). -/
theorem ed11_classNumber_eq_one : NumberField.classNumber (AnalyticGround.K11) = 1 :=
  AnalyticSpecial.classNumber_K11_eq_one

/-- ШАГ 1, БЕЗУСЛОВНО (W-D3 для K11): ζ_K11(s) = ζ(s)·L(s,χ₁₁) при Re s > 1.
Сборка: `CoeffIdentityFinal.coeffIdentityK11_proved` (W-D2, coeff_identity_final)
→ `AnalyticFactor.zetaK11_factor_of_coeffIdentity`. -/
theorem ed11_zeta_factor {s : ℂ} (hs : 1 < s.re) :
    NumberField.dedekindZeta (AnalyticGround.K11) s =
      riemannZeta s * DirichletCharacter.LFunction (AnalyticL.chi_p 11) s :=
  AnalyticFactor.zetaK11_factor_of_coeffIdentity CoeffIdentityFinal.coeffIdentityK11_proved hs

/-- ШАГ 1 в hfac-форме (сигнатура analytic_special §5), БЕЗУСЛОВНО. -/
theorem ed11_hfac_unconditional :
    ∀ s : ℂ, 1 < s.re →
      NumberField.dedekindZeta (AnalyticGround.K11) s =
        riemannZeta s * DirichletCharacter.LFunction (AnalyticL.chi_p 11) s := fun s hs =>
  ed11_zeta_factor hs

/-- ШАГ 2, БЕЗУСЛОВНО: L(1, χ₁₁) = π·classNumber(K11)/√11 (аналитическое ядро —
`AnalyticSpecial.specialValue_K11_of_factorization`; hfac безусловна). -/
theorem ed11_specialValue_h_unconditional :
    DirichletCharacter.LFunction (AnalyticL.chi_p 11) 1 =
      (((Real.pi * (NumberField.classNumber (AnalyticGround.K11) : ℝ)) /
        Real.sqrt (11 : ℝ)) : ℂ) :=
  AnalyticSpecial.specialValue_K11_of_factorization ed11_hfac_unconditional

/-- **ШАГ 2, численно, БЕЗУСЛОВНО**: L(1, χ₁₁) = π/√11 (при h(K11) = 1). -/
theorem ed11_specialValue_unconditional :
    DirichletCharacter.LFunction (AnalyticL.chi_p 11) 1 =
      ((Real.pi / Real.sqrt (11 : ℝ)) : ℂ) :=
  AnalyticSpecial.specialValue_K11_one_of_factorization ed11_hfac_unconditional

/-- ШАГ 2 в форме каркаса `AnalyticL.specialValueGoal 11 K11`, БЕЗУСЛОВНО. -/
theorem ed11_specialValueGoal_unconditional :
    AnalyticL.specialValueGoal 11 (AnalyticGround.K11) := by
  intro _hdiscr
  simpa [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast] using
    (ed11_specialValue_h_unconditional)

/-- **ЗАМЫКАНИЕ W-E5 для p = 11, БЕЗУСЛОВНО**:
`AnalyticL.glueGoal 11` = hminusDirichlet 11 (χ₁₁) = (√11/π)·L(1,χ₁₁).
Путь: hminusDirichlet 11 (χ₁₁) = 1 (`ed11_hminusDirichlet`, численно h₋(11) = 1)
и L(1,χ₁₁) = π/√11 (`ed11_specialValue_unconditional`, безусловно);
(√11/π)·(π/√11) = 1 (полевая алгебра). -/
theorem ed11_glueGoal_unconditional : AnalyticL.glueGoal 11 := by
  unfold AnalyticL.glueGoal
  rw [ed11_hminusDirichlet]
  have hsqrt : (Real.sqrt (11 : ℝ) : ℂ) ≠ 0 := by
    intro h
    exact (Real.sqrt_pos.2 (by norm_num : 0 < (11 : ℝ))).ne' (Complex.ofReal_injective h)
  have hpi : (Real.pi : ℂ) ≠ 0 := by
    intro h
    exact Real.pi_ne_zero (Complex.ofReal_injective h)
  have hR : (Real.sqrt (11 : ℝ) : ℂ) / (Real.pi : ℂ) *
        DirichletCharacter.LFunction (AnalyticL.chi_p 11) 1 = 1 := by
    rw [ed11_specialValue_unconditional]
    field_simp [hsqrt, hpi]
  exact hR.symm

/-- ЗАМЫКАНИЕ W-E5 для p = 11 (имя из постановки), БЕЗУСЛОВНО. -/
theorem ed11_glueGoal_closed : AnalyticL.glueGoal 11 :=
  ed11_glueGoal_unconditional

/-- ЗАМЫКАНИЕ W-E5 (ℤ-форма h₋): glueFull 11, БЕЗУСЛОВНО. -/
theorem ed11_glueFull_unconditional : AnalyticMerge.glueFull 11 :=
  AnalyticMerge.glueFull_of_glueGoal 11 (by norm_num : 5 ≤ 11) ed11_glueGoal_unconditional

/-- **ШАГ 3 (ℂ-форма), БЕЗУСЛОВНО** (численно): h₋(11) = 1 = classNumber K11. -/
theorem ed11_hminus_eq_classNumber_num_c :
    (XAltHminus.hminus 11 : ℂ) = (NumberField.classNumber (AnalyticGround.K11) : ℂ) := by
  rw [ed11_hminus11]
  norm_num [ed11_classNumber_eq_one]

/-- **ШАГ 3 (ℤ-форма), БЕЗУСЛОВНО**: h₋(11) = classNumber K11. -/
theorem ed11_hminus_eq_classNumber_num_z :
    XAltHminus.hminus 11 = (NumberField.classNumber (AnalyticGround.K11) : ℤ) := by
  exact_mod_cast ed11_hminus_eq_classNumber_num_c

/-- E-D финал `AnalyticMerge.glueFullFinal 11 K11`, БЕЗУСЛОВНО. -/
theorem ed11_glueFullFinal_num : AnalyticMerge.glueFullFinal 11 (AnalyticGround.K11) := by
  intro _hdiscr
  exact ed11_hminus_eq_classNumber_num_c

/-- E-D финал `AnalyticL.glueGoalFinal 11 K11`, БЕЗУСЛОВНО (χ-форма). -/
theorem ed11_glueGoalFinal_num : AnalyticL.glueGoalFinal 11 (AnalyticGround.K11) := by
  intro _hdiscr
  calc
    AnalyticL.hminusDirichlet 11 (AnalyticL.chi_p 11) = (XAltHminus.hminus 11 : ℂ) :=
      (ed11_hminus_complex_eq).symm
    _ = (NumberField.classNumber (AnalyticGround.K11) : ℂ) :=
          ed11_hminus_eq_classNumber_num_c

/-- **ШАГ 3 (ℂ-форма; СТРУКТУРНЫЙ ВАРИАНТ при hglue)**: при
`hglue : AnalyticL.glueGoal 11` имеем h₋(11) = classNumber K11 в ℂ
(specialValue безусловен — в отличие от analytic_ed11 гипотеза hfac НЕ нужна).
Путь: hglue → glueFull (мост) → подстановка L(1,χ₁₁) = π·h/√11
(`ed11_specialValueGoal_unconditional` + `AnalyticGround.discr_K11`) →
полевая алгебра (√11/π)·(π·h/√11) = h. -/
theorem ed11_hminus_eq_classNumber_c (hglue : AnalyticL.glueGoal 11) :
    (XAltHminus.hminus 11 : ℂ) = (NumberField.classNumber (AnalyticGround.K11) : ℂ) := by
  have hpR : 0 < (11 : ℝ) := by norm_num
  have hsqrt : (Real.sqrt (11 : ℝ) : ℂ) ≠ 0 := by
    intro h
    exact (Real.sqrt_pos.2 hpR).ne' (Complex.ofReal_injective h)
  have hpi : (Real.pi : ℂ) ≠ 0 := by
    intro h
    exact Real.pi_ne_zero (Complex.ofReal_injective h)
  have hfull : AnalyticMerge.glueFull 11 :=
    AnalyticMerge.glueFull_of_glueGoal 11 (by norm_num : 5 ≤ 11) hglue
  have hspec : AnalyticL.specialValueGoal 11 (AnalyticGround.K11) :=
    ed11_specialValueGoal_unconditional
  have hdiscr : NumberField.discr (AnalyticGround.K11) = -((11 : ℤ)) :=
    AnalyticGround.discr_K11
  have hL : DirichletCharacter.LFunction (AnalyticL.chi_p 11) 1 =
      ((Real.pi : ℂ) * (NumberField.classNumber (AnalyticGround.K11) : ℂ)) /
        (Real.sqrt (11 : ℝ) : ℂ) := hspec hdiscr
  calc
    (XAltHminus.hminus 11 : ℂ)
        = (Real.sqrt (11 : ℝ) : ℂ) / (Real.pi : ℂ) *
            DirichletCharacter.LFunction (AnalyticL.chi_p 11) 1 := hfull
    _ = (Real.sqrt (11 : ℝ) : ℂ) / (Real.pi : ℂ) *
          (((Real.pi : ℂ) * (NumberField.classNumber (AnalyticGround.K11) : ℂ)) /
            (Real.sqrt (11 : ℝ) : ℂ)) := by rw [hL]
    _ = (NumberField.classNumber (AnalyticGround.K11) : ℂ) := by
          field_simp [hsqrt, hpi]

/-- **ШАГ 3 (ℤ-форма; структурный вариант при hglue)**. -/
theorem ed11_hminus_eq_classNumber_z (hglue : AnalyticL.glueGoal 11) :
    XAltHminus.hminus 11 = (NumberField.classNumber (AnalyticGround.K11) : ℤ) := by
  apply (Int.cast_injective (α := ℂ))
  push_cast
  exact ed11_hminus_eq_classNumber_c hglue

/-- E-D финал `AnalyticMerge.glueFullFinal 11 K11` (при hglue). -/
theorem ed11_glueFullFinal (hglue : AnalyticL.glueGoal 11) :
    AnalyticMerge.glueFullFinal 11 (AnalyticGround.K11) := by
  intro _hdiscr
  exact ed11_hminus_eq_classNumber_c hglue

/-- E-D финал `AnalyticL.glueGoalFinal 11 K11` (при hglue; χ-форма). -/
theorem ed11_glueGoalFinal (hglue : AnalyticL.glueGoal 11) :
    AnalyticL.glueGoalFinal 11 (AnalyticGround.K11) := by
  intro _hdiscr
  calc
    AnalyticL.hminusDirichlet 11 (AnalyticL.chi_p 11) = (XAltHminus.hminus 11 : ℂ) :=
      (ed11_hminus_complex_eq).symm
    _ = (NumberField.classNumber (AnalyticGround.K11) : ℂ) :=
          ed11_hminus_eq_classNumber_c hglue

/-- **2 — первообразный корень по модулю 11**: orderOf (2 : ZMod 11) = 10 = p−1. -/
lemma hord2_ed11 : orderOf (2 : ZMod 11) = 10 := by
  refine orderOf_zmod_eq_of_pow (p := 11) (b := 2) (N := 10) (by norm_num) ?_ ?_
  · decide
  · intro d hd hlt
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd (by norm_num)
    have hcases : d = 1 ∨ d = 2 ∨ d = 5 := by
      interval_cases d <;> norm_num at hd <;> decide
    rcases hcases with rfl | rfl | rfl
    · decide
    · decide
    · decide

/-- **МАСТЕР (p = 11; общий b), БЕЗУСЛОВНО** (численно: h₋(11) = 1 =
classNumber K11): для 1 ≤ n < 11 и полного периода b
(orderOf (b : ZMod 11) = 10, b ⊥ 11): X_{T/2}(n/11) = −(n/11)·(b+1)·classNumber K11. -/
theorem master_ed11_num (b : ℕ) (hcop : Nat.Coprime b 11)
    (hord : orderOf (b : ZMod 11) = 10)
    (n : ℕ) (hn1 : 1 ≤ n) (hnp : n < 11) :
    XAltNumerator.xn_X 11 b n =
      -(legendreSym 11 (n : ℤ)) * ((b : ℤ) + 1) *
        (NumberField.classNumber (AnalyticGround.K11) : ℤ) := by
  have hX := XAltMaster.xam_master (p := 11) (b := b) (n := n)
    (hp7 := by norm_num) (hp4 := by norm_num) (hcop := hcop) (hord := hord) hn1 hnp
  have hbridge_z : XAltHminus.hminus 11 =
      (NumberField.classNumber (AnalyticGround.K11) : ℤ) :=
    ed11_hminus_eq_classNumber_num_z
  calc
    XAltNumerator.xn_X 11 b n
        = -(legendreSym 11 (n : ℤ)) * ((b : ℤ) + 1) * XAltHminus.hminus 11 := hX
    _ = -(legendreSym 11 (n : ℤ)) * ((b : ℤ) + 1) *
          (NumberField.classNumber (AnalyticGround.K11) : ℤ) := by
          rw [hbridge_z]

/-- **МАСТЕР (p = 11, b = 2), БЕЗУСЛОВНО**: X_{T/2}(n/11) = −(n/11)·3·classNumber K11. -/
theorem master_ed11_2_num (n : ℕ) (hn1 : 1 ≤ n) (hnp : n < 11) :
    XAltNumerator.xn_X 11 2 n =
      -(legendreSym 11 (n : ℤ)) * ((2 : ℤ) + 1) *
        (NumberField.classNumber (AnalyticGround.K11) : ℤ) :=
  master_ed11_num 2 (by norm_num : Nat.Coprime 2 11) hord2_ed11 n hn1 hnp

/-- **ПОЛНАЯ теорема `AnalyticMerge.glue_final 11 b n K11`, БЕЗУСЛОВНО**. -/
theorem glue_final_ed11_num (b : ℕ) (n : ℕ) (hn1 : 1 ≤ n) (hnp : n < 11) :
    AnalyticMerge.glue_final 11 b n (AnalyticGround.K11) := by
  intro hdiscr h7 h4 hcop hord hn1' hnp' hfull hspec
  have hxam : XAltNumerator.xn_X 11 b n =
      -(legendreSym 11 (n : ℤ)) * ((b : ℤ) + 1) * XAltHminus.hminus 11 :=
    XAltMaster.xam_master (p := 11) (b := b) (n := n) h7 h4 hcop hord hn1' hnp'
  exact AnalyticMerge.master_classNumber (p := 11) (b := b) (n := n)
    (K := AnalyticGround.K11) hxam ed11_hminus_eq_classNumber_num_c

/-- Полная Prop-форма для b = 2, БЕЗУСЛОВНО. -/
theorem glue_final_ed11_2_num (n : ℕ) (hn1 : 1 ≤ n) (hnp : n < 11) :
    AnalyticMerge.glue_final 11 2 n (AnalyticGround.K11) :=
  glue_final_ed11_num 2 n hn1 hnp

/-- Численная витрина (n = 1, b = 2): X_{T/2}(1/11) = −(2+1)·h₋(11) = −3
(сверено python-ом: знакопеременная сумма цифр полного 10-значного периода
дроби 1/11 в базе 2 равна −3). -/
theorem ed11_x1_2 : XAltNumerator.xn_X 11 2 1 = -3 := by
  have h := master_ed11_2_num 1 (by norm_num : 1 ≤ 1) (by norm_num : 1 < 11)
  rw [h]
  rw [ed11_classNumber_eq_one]
  norm_num

-- =====================================================================
-- §2. p = 7: БЕЗУСЛОВНАЯ цепочка (coeffIdentityK7_proved из coeff_identity7_final
--      снимает hfac7; residue/h(K7)=1 БЕЗУСЛОВНЫ из analytic_special7);
--      мосты h₋(7) = classNumber K7 численно БЕЗУСЛОВНО;
--      hfac-версии (*_of_factorization) оставлены ниже как legacy
-- =====================================================================

/-- Σ_{a=0}^{6} (a/7)·a = −7 (norm_num). -/
theorem ed7_dirichletSum : XAltHminus.dirichletSum 7 = -7 := by
  norm_num [XAltHminus.dirichletSum, Finset.sum_range_succ]

/-- h₋(7) = −(dirichletSum 7)/7 = 1 (прямое вычисление). -/
theorem ed7_hminus7 : XAltHminus.hminus 7 = 1 := by
  unfold XAltHminus.hminus
  rw [ed7_dirichletSum]
  norm_num

/-- Мост ℤ↔ℂ: (h₋(7) : ℂ) = hminusDirichlet 7 χ₇ (БЕЗУСЛОВНО). -/
theorem ed7_hminus_complex_eq :
    (XAltHminus.hminus 7 : ℂ) = AnalyticL.hminusDirichlet 7 (AnalyticL.chi_p 7) :=
  AnalyticMerge.hminus_complex_eq 7 (by norm_num : 5 ≤ 7)

/-- Вычислимое χ-значение: hminusDirichlet 7 (χ₇) = 1. -/
theorem ed7_hminusDirichlet :
    AnalyticL.hminusDirichlet 7 (AnalyticL.chi_p 7) = 1 := by
  calc
    AnalyticL.hminusDirichlet 7 (AnalyticL.chi_p 7) = (XAltHminus.hminus 7 : ℂ) :=
      (ed7_hminus_complex_eq).symm
    _ = 1 := by
      rw [ed7_hminus7]
      norm_num

/-- h(K7) = 1 (witness_p7: `witness7_classNumber_one`; AnalyticSpecial7 §7). -/
theorem ed7_classNumber_eq_one : NumberField.classNumber (AnalyticSpecial7.K7) = 1 :=
  AnalyticSpecial7.classNumber_K7_eq_one

/-- residue ζ_K7 = π·h(K7)/√7 — БЕЗУСЛОВНО (analytic_special7 §4). -/
theorem ed7_residue :
    NumberField.dedekindZeta_residue (AnalyticSpecial7.K7) =
      (Real.pi * (NumberField.classNumber (AnalyticSpecial7.K7) : ℝ)) / Real.sqrt (7 : ℝ) :=
  AnalyticSpecial7.dedekindZeta_residue_K7

/-- residue ζ_K7 = π/√7 — БЕЗУСЛОВНО (численная residue-витрина K7). -/
theorem ed7_residue_value :
    NumberField.dedekindZeta_residue (AnalyticSpecial7.K7) = Real.pi / Real.sqrt 7 :=
  AnalyticSpecial7.residue_value_K7

/-- **ШАГ 1, БЕЗУСЛОВНО (W-D3 для K7)**: ζ_K7(s) = ζ(s)·L(s,χ₇) при Re s > 1.
Сборка: `CoeffIdentity7Final.coeffIdentityK7_proved` (W-D2, coeff_identity7_final)
→ `CoeffIdentity7Final.zetaK7_unconditional`. -/
theorem ed7_zeta_factor {s : ℂ} (hs : 1 < s.re) :
    NumberField.dedekindZeta (AnalyticSpecial7.K7) s =
      riemannZeta s * DirichletCharacter.LFunction (AnalyticL.chi_p 7) s :=
  CoeffIdentity7Final.zetaK7_unconditional hs

/-- ШАГ 1 в hfac-форме (сигнатура analytic_special7 §5), БЕЗУСЛОВНО. -/
theorem ed7_hfac_unconditional :
    ∀ s : ℂ, 1 < s.re →
      NumberField.dedekindZeta (AnalyticSpecial7.K7) s =
        riemannZeta s * DirichletCharacter.LFunction (AnalyticL.chi_p 7) s := fun s hs =>
  ed7_zeta_factor hs

/-- ШАГ 2, БЕЗУСЛОВНО: L(1, χ₇) = π·classNumber(K7)/√7 (аналитическое ядро —
`AnalyticSpecial7.specialValue_K7_of_factorization`; hfac безусловна). -/
theorem ed7_specialValue_h_unconditional :
    DirichletCharacter.LFunction (AnalyticL.chi_p 7) 1 =
      (((Real.pi * (NumberField.classNumber (AnalyticSpecial7.K7) : ℝ)) /
        Real.sqrt (7 : ℝ)) : ℂ) :=
  AnalyticSpecial7.specialValue_K7_of_factorization ed7_hfac_unconditional

/-- **ШАГ 2, численно, БЕЗУСЛОВНО**: L(1, χ₇) = π/√7 (coeff_identity7_final:
`CoeffIdentity7Final.specialValue_K7_unconditional` — подстановка безусловной
факторизации ШАГ 1 и h(K7) = 1 из witness_p7). -/
theorem ed7_specialValue_unconditional :
    DirichletCharacter.LFunction (AnalyticL.chi_p 7) 1 =
      ((Real.pi / Real.sqrt (7 : ℝ)) : ℂ) :=
  CoeffIdentity7Final.specialValue_K7_unconditional

/-- ШАГ 2 в форме каркаса `AnalyticL.specialValueGoal 7 K7`, БЕЗУСЛОВНО. -/
theorem ed7_specialValueGoal_unconditional :
    AnalyticL.specialValueGoal 7 (AnalyticSpecial7.K7) := by
  intro _hdiscr
  simpa [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast] using
    (ed7_specialValue_h_unconditional)

/-- **ЗАМЫКАНИЕ W-E5 для p = 7, БЕЗУСЛОВНО**:
`AnalyticL.glueGoal 7` = hminusDirichlet 7 (χ₇) = (√7/π)·L(1,χ₇).
Путь: hminusDirichlet 7 (χ₇) = 1 (`ed7_hminusDirichlet`, численно h₋(7) = 1)
и L(1,χ₇) = π/√7 (`ed7_specialValue_unconditional`, безусловно: коэффициентное
тождество K7 — `CoeffIdentity7Final.specialValue_K7_unconditional`);
(√7/π)·(π/√7) = 1 (полевая алгебра). -/
theorem ed7_glueGoal_unconditional : AnalyticL.glueGoal 7 := by
  unfold AnalyticL.glueGoal
  rw [ed7_hminusDirichlet]
  have hsqrt : (Real.sqrt (7 : ℝ) : ℂ) ≠ 0 := by
    intro h
    exact (Real.sqrt_pos.2 (by norm_num : 0 < (7 : ℝ))).ne' (Complex.ofReal_injective h)
  have hpi : (Real.pi : ℂ) ≠ 0 := by
    intro h
    exact Real.pi_ne_zero (Complex.ofReal_injective h)
  have hR : (Real.sqrt (7 : ℝ) : ℂ) / (Real.pi : ℂ) *
        DirichletCharacter.LFunction (AnalyticL.chi_p 7) 1 = 1 := by
    rw [ed7_specialValue_unconditional]
    field_simp [hsqrt, hpi]
  exact hR.symm

/-- ЗАМЫКАНИЕ W-E5 для p = 7 (имя из постановки), БЕЗУСЛОВНО. -/
theorem ed7_glueGoal_closed : AnalyticL.glueGoal 7 :=
  ed7_glueGoal_unconditional

/-- ЗАМЫКАНИЕ W-E5 (ℤ-форма h₋): glueFull 7, БЕЗУСЛОВНО. -/
theorem ed7_glueFull_unconditional : AnalyticMerge.glueFull 7 :=
  AnalyticMerge.glueFull_of_glueGoal 7 (by norm_num : 5 ≤ 7) ed7_glueGoal_unconditional

/-- ШАГ 2 в форме каркаса `AnalyticL.specialValueGoal 7 K7` при hfac7 (legacy:
безусловная версия — `ed7_specialValueGoal_unconditional` выше). -/
theorem ed7_specialValueGoal_of_factorization
    (hfac : ∀ s : ℂ, 1 < s.re →
      NumberField.dedekindZeta (AnalyticSpecial7.K7) s =
        riemannZeta s * DirichletCharacter.LFunction (AnalyticL.chi_p 7) s) :
    AnalyticL.specialValueGoal 7 (AnalyticSpecial7.K7) := by
  intro _hdiscr
  simpa [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast] using
    (AnalyticSpecial7.specialValue_K7_of_factorization hfac)

/-- **ЗАМЫКАНИЕ W-E5 для p = 7 при hfac7**:
`AnalyticL.glueGoal 7` = hminusDirichlet 7 (χ₇) = (√7/π)·L(1,χ₇).
Путь: hminusDirichlet 7 (χ₇) = 1 (численно h₋(7) = 1) и, при факторизации
ζ_K7 = ζ·L(χ₇) (hfac), L(1,χ₇) = π/√7
(`AnalyticSpecial7.specialValue_K7_one_of_factorization` — ШАГ 2 численно);
(√7/π)·(π/√7) = 1. (legacy: безусловная версия — `ed7_glueGoal_unconditional`
выше; цель W-E5 для p = 7 закрыта БЕЗУСЛОВНО через коэффициентное тождество K7). -/
theorem ed7_glueGoal_of_factorization
    (hfac : ∀ s : ℂ, 1 < s.re →
      NumberField.dedekindZeta (AnalyticSpecial7.K7) s =
        riemannZeta s * DirichletCharacter.LFunction (AnalyticL.chi_p 7) s) :
    AnalyticL.glueGoal 7 := by
  unfold AnalyticL.glueGoal
  rw [ed7_hminusDirichlet]
  have hsqrt : (Real.sqrt (7 : ℝ) : ℂ) ≠ 0 := by
    intro h
    exact (Real.sqrt_pos.2 (by norm_num : 0 < (7 : ℝ))).ne' (Complex.ofReal_injective h)
  have hpi : (Real.pi : ℂ) ≠ 0 := by
    intro h
    exact Real.pi_ne_zero (Complex.ofReal_injective h)
  have hR : (Real.sqrt (7 : ℝ) : ℂ) / (Real.pi : ℂ) *
        DirichletCharacter.LFunction (AnalyticL.chi_p 7) 1 = 1 := by
    rw [AnalyticSpecial7.specialValue_K7_one_of_factorization hfac]
    field_simp [hsqrt, hpi]
  exact hR.symm

/-- ЗАМЫКАНИЕ W-E5 (ℤ-форма h₋): glueFull 7 при hfac7. -/
theorem ed7_glueFull_of_factorization
    (hfac : ∀ s : ℂ, 1 < s.re →
      NumberField.dedekindZeta (AnalyticSpecial7.K7) s =
        riemannZeta s * DirichletCharacter.LFunction (AnalyticL.chi_p 7) s) :
    AnalyticMerge.glueFull 7 :=
  AnalyticMerge.glueFull_of_glueGoal 7 (by norm_num : 5 ≤ 7)
    (ed7_glueGoal_of_factorization hfac)

/-- **ШАГ 3 (ℂ-форма), БЕЗУСЛОВНО** (численно): h₋(7) = 1 = classNumber K7. -/
theorem ed7_hminus_eq_classNumber_num_c :
    (XAltHminus.hminus 7 : ℂ) = (NumberField.classNumber (AnalyticSpecial7.K7) : ℂ) := by
  rw [ed7_hminus7]
  norm_num [ed7_classNumber_eq_one]

/-- **ШАГ 3 (ℤ-форма), БЕЗУСЛОВНО**: h₋(7) = classNumber K7. -/
theorem ed7_hminus_eq_classNumber_num_z :
    XAltHminus.hminus 7 = (NumberField.classNumber (AnalyticSpecial7.K7) : ℤ) := by
  exact_mod_cast ed7_hminus_eq_classNumber_num_c

/-- E-D финал `AnalyticMerge.glueFullFinal 7 K7`, БЕЗУСЛОВНО (численно). -/
theorem ed7_glueFullFinal_num : AnalyticMerge.glueFullFinal 7 (AnalyticSpecial7.K7) := by
  intro _hdiscr
  exact ed7_hminus_eq_classNumber_num_c

/-- E-D финал `AnalyticL.glueGoalFinal 7 K7`, БЕЗУСЛОВНО (χ-форма). -/
theorem ed7_glueGoalFinal_num : AnalyticL.glueGoalFinal 7 (AnalyticSpecial7.K7) := by
  intro _hdiscr
  calc
    AnalyticL.hminusDirichlet 7 (AnalyticL.chi_p 7) = (XAltHminus.hminus 7 : ℂ) :=
      (ed7_hminus_complex_eq).symm
    _ = (NumberField.classNumber (AnalyticSpecial7.K7) : ℂ) :=
          ed7_hminus_eq_classNumber_num_c

/-- **3 — первообразный корень по модулю 7**: orderOf (3 : ZMod 7) = 6 = p−1. -/
lemma hord3_ed7 : orderOf (3 : ZMod 7) = 6 := by
  refine orderOf_zmod_eq_of_pow (p := 7) (b := 3) (N := 6) (by norm_num) ?_ ?_
  · decide
  · intro d hd hlt
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd (by norm_num)
    have hcases : d = 1 ∨ d = 2 ∨ d = 3 := by
      interval_cases d <;> norm_num at hd <;> decide
    rcases hcases with rfl | rfl | rfl
    · decide
    · decide
    · decide

/-- **МАСТЕР (p = 7; общий b), БЕЗУСЛОВНО** (численно: h₋(7) = 1 =
classNumber K7): для 1 ≤ n < 7 и полного периода b: X_{T/2}(n/7) = −(n/7)·(b+1)·classNumber K7. -/
theorem master_ed7_num (b : ℕ) (hcop : Nat.Coprime b 7)
    (hord : orderOf (b : ZMod 7) = 6)
    (n : ℕ) (hn1 : 1 ≤ n) (hnp : n < 7) :
    XAltNumerator.xn_X 7 b n =
      -(legendreSym 7 (n : ℤ)) * ((b : ℤ) + 1) *
        (NumberField.classNumber (AnalyticSpecial7.K7) : ℤ) := by
  have hX := XAltMaster.xam_master (p := 7) (b := b) (n := n)
    (hp7 := by norm_num) (hp4 := by norm_num) (hcop := hcop) (hord := hord) hn1 hnp
  have hbridge_z : XAltHminus.hminus 7 =
      (NumberField.classNumber (AnalyticSpecial7.K7) : ℤ) :=
    ed7_hminus_eq_classNumber_num_z
  calc
    XAltNumerator.xn_X 7 b n
        = -(legendreSym 7 (n : ℤ)) * ((b : ℤ) + 1) * XAltHminus.hminus 7 := hX
    _ = -(legendreSym 7 (n : ℤ)) * ((b : ℤ) + 1) *
          (NumberField.classNumber (AnalyticSpecial7.K7) : ℤ) := by
          rw [hbridge_z]

/-- **МАСТЕР (p = 7, b = 3), БЕЗУСЛОВНО**: X_{T/2}(n/7) = −(n/7)·4·classNumber K7. -/
theorem master_ed7_3_num (n : ℕ) (hn1 : 1 ≤ n) (hnp : n < 7) :
    XAltNumerator.xn_X 7 3 n =
      -(legendreSym 7 (n : ℤ)) * ((3 : ℤ) + 1) *
        (NumberField.classNumber (AnalyticSpecial7.K7) : ℤ) :=
  master_ed7_num 3 (by norm_num : Nat.Coprime 3 7) hord3_ed7 n hn1 hnp

/-- **ПОЛНАЯ теорема `AnalyticMerge.glue_final 7 b n K7`, БЕЗУСЛОВНО**. -/
theorem glue_final_ed7_num (b : ℕ) (n : ℕ) (hn1 : 1 ≤ n) (hnp : n < 7) :
    AnalyticMerge.glue_final 7 b n (AnalyticSpecial7.K7) := by
  intro hdiscr h7 h4 hcop hord hn1' hnp' hfull hspec
  have hxam : XAltNumerator.xn_X 7 b n =
      -(legendreSym 7 (n : ℤ)) * ((b : ℤ) + 1) * XAltHminus.hminus 7 :=
    XAltMaster.xam_master (p := 7) (b := b) (n := n) h7 h4 hcop hord hn1' hnp'
  exact AnalyticMerge.master_classNumber (p := 7) (b := b) (n := n)
    (K := AnalyticSpecial7.K7) hxam ed7_hminus_eq_classNumber_num_c

/-- Полная Prop-форма для b = 3, БЕЗУСЛОВНО. -/
theorem glue_final_ed7_3_num (n : ℕ) (hn1 : 1 ≤ n) (hnp : n < 7) :
    AnalyticMerge.glue_final 7 3 n (AnalyticSpecial7.K7) :=
  glue_final_ed7_num 3 n hn1 hnp

/-- Численная витрина (n = 1, b = 3): X_{T/2}(1/7) = −(3+1)·h₋(7) = −4
(сверено python-ом: знакопеременная сумма цифр полного 6-значного периода
дроби 1/7 в базе 3: 0.010212… равна −4). -/
theorem ed7_x1_3 : XAltNumerator.xn_X 7 3 1 = -4 := by
  have h := master_ed7_3_num 1 (by norm_num : 1 ≤ 1) (by norm_num : 1 < 7)
  rw [h]
  rw [ed7_classNumber_eq_one]
  norm_num

-- =====================================================================
-- §3. p = 19: K19-АНАЛИТИЧЕСКАЯ ВИТРИНА (residue ζ_K19 БЕЗУСЛОВНО — НОВОЕ)
--      + специальное значение при hfac19 + glueGoal 19 численно при hfac19
-- =====================================================================

/-- K19 = ℚ(√−19) = WitnessP19.K19 = AdjoinRoot (X²−X+5) (witness_p19). -/
abbrev K19 : Type := WitnessP19.K19

/-- ω19 = (1+√−19)/2: корень X²−X+5 в K19 (witness_p19). -/
abbrev omega19 : K19 := WitnessP19.omega19

/-- ω² = ω − 5, где 5 как рациональная константа. -/
lemma ed19_omega_sq_map : omega19 ^ 2 = omega19 - algebraMap ℚ K19 (5 : ℚ) := by
  rw [WitnessP19.omega19_sq]
  rw [show (5 : K19) = algebraMap ℚ K19 (5 : ℚ) by norm_num]

/-- (u + v·ω)·ω = −5v + (u+v)·ω (координатное умножение на ω). -/
lemma ed19_mul_omega_eq (u v : ℚ) :
    (algebraMap ℚ K19 u + algebraMap ℚ K19 v * omega19) * omega19 =
      algebraMap ℚ K19 (-(5 * v)) + algebraMap ℚ K19 (u + v) * omega19 := by
  calc
    (algebraMap ℚ K19 u + algebraMap ℚ K19 v * omega19) * omega19
        = algebraMap ℚ K19 u * omega19 + algebraMap ℚ K19 v * (omega19 ^ 2) := by ring
    _ = algebraMap ℚ K19 u * omega19 + algebraMap ℚ K19 v *
        (omega19 - algebraMap ℚ K19 (5 : ℚ)) := by
        rw [ed19_omega_sq_map]
    _ = algebraMap ℚ K19 (-(5 * v)) + algebraMap ℚ K19 (u + v) * omega19 := by
        rw [mul_sub, ← map_mul, mul_comm v (5 : ℚ), map_neg, map_add, map_mul]
        ring

/-- координаты элемента z = u·1 + v·ω в ℚ-базисе (1, ω) (`WitnessP19.bQ`). -/
lemma ed19_repr_coord {z : K19} {u v : ℚ}
    (hz : z = u • (1 : K19) + v • omega19) :
    WitnessP19.bQ.repr z 0 = u ∧ WitnessP19.bQ.repr z 1 = v := by
  let c : Fin 2 →₀ ℚ := Finsupp.single 0 u + Finsupp.single 1 v
  have hrepr : WitnessP19.bQ.repr z = c := by
    calc
      WitnessP19.bQ.repr z = WitnessP19.bQ.repr (u • (1 : K19) + v • omega19) := by rw [hz]
      _ = u • WitnessP19.bQ.repr (1 : K19) + v • WitnessP19.bQ.repr omega19 := by
        rw [map_add]
        rw [map_smul]
        rw [map_smul]
      _ = u • Finsupp.single 0 (1 : ℚ) + v • Finsupp.single 1 (1 : ℚ) := by
        rw [show WitnessP19.bQ.repr (1 : K19) = Finsupp.single 0 (1 : ℚ) by
          rw [← WitnessP19.bQ_apply_zero]
          exact WitnessP19.bQ.repr_self 0]
        rw [show WitnessP19.bQ.repr omega19 = Finsupp.single 1 (1 : ℚ) by
          rw [show omega19 = WitnessP19.bQ 1 by exact (WitnessP19.bQ_apply_one).symm]
          exact WitnessP19.bQ.repr_self 1]
      _ = c := by
        rw [Finsupp.smul_single, Finsupp.smul_single]
        simp [c, smul_eq_mul]
  constructor
  · rw [hrepr]
    simp [c]
  · rw [hrepr]
    simp [c]

/-- z·ω в ℚ-базисе (1, ω): координаты (−5v, u+v), если z = u + v·ω. -/
lemma ed19_repr_mul_omega {z : K19} {u v : ℚ}
    (hz : z = u • (1 : K19) + v • omega19) :
    WitnessP19.bQ.repr (z * omega19) 0 = -(5 * v) ∧
    WitnessP19.bQ.repr (z * omega19) 1 = u + v := by
  rw [hz, WitnessP19.smul_coord_alg u v]
  rw [ed19_mul_omega_eq u v]
  rw [← WitnessP19.smul_coord_alg (-(5 * v)) (u + v)]
  exact ed19_repr_coord (u := -(5 * v)) (v := u + v) rfl

/-- Норма N(x) = a² + ab + 5b² для x = a + b·ω ∈ 𝓞 K19 (через матрицу
умножения в ℚ-базисе (1, ω): `Algebra.norm_eq_matrix_det`). -/
theorem ed19_norm_coord {x : (𝓞 K19)ˣ} {a b : ℤ}
    (hab : (x : K19) = algebraMap ℚ K19 (a : ℚ) + algebraMap ℚ K19 (b : ℚ) * omega19) :
    Algebra.norm ℚ (x : K19) = (a : ℚ) ^ 2 + (a : ℚ) * (b : ℚ) + 5 * (b : ℚ) ^ 2 := by
  rw [Algebra.norm_eq_matrix_det WitnessP19.bQ]
  have hM : Algebra.leftMulMatrix WitnessP19.bQ (x : K19) =
      !![(a : ℚ), -(5 * (b : ℚ)); (b : ℚ), (a : ℚ) + (b : ℚ)] := by
    have hsmul : (x : K19) = (a : ℚ) • (1 : K19) + (b : ℚ) • omega19 := by
      rw [← WitnessP19.smul_coord_alg (a : ℚ) (b : ℚ)] at hab
      simpa using hab
    ext i j <;> fin_cases i <;> fin_cases j
    · simp [Algebra.leftMulMatrix_eq_repr_mul, WitnessP19.bQ_apply_zero, mul_one,
        (ed19_repr_coord hsmul).1]
    · simp [Algebra.leftMulMatrix_eq_repr_mul, WitnessP19.bQ_apply_one, (ed19_repr_mul_omega hsmul).1]
    · simp [Algebra.leftMulMatrix_eq_repr_mul, WitnessP19.bQ_apply_zero, mul_one,
        (ed19_repr_coord hsmul).2]
    · simp [Algebra.leftMulMatrix_eq_repr_mul, WitnessP19.bQ_apply_one, (ed19_repr_mul_omega hsmul).2]
  rw [hM]
  simp [Matrix.det_fin_two]
  ring

/-- КАЖДАЯ единица кольца целых K19 равна ±1.
Доказательство: x = a + b·ω (a,b ∈ ℤ — ℤ-базис 𝓞 K19: `WitnessP19.integral_basis19`),
|N(x)| = 1 (`NumberField.Units.norm`), N(x) = a²+ab+5b² ≥ 0, откуда a²+ab+5b² = 1;
4·(a²+ab+5b²) = (2a+b)² + 19b² = 4 ⟹ b = 0, a = ±1 (порт K7/K23). -/
theorem ed19_unit_eq_one_or_neg_one (x : (𝓞 K19)ˣ) : x = 1 ∨ x = -1 := by
  classical
  rcases WitnessP19.integral_basis19 (x : 𝓞 K19) with ⟨a, b, hab⟩
  have hN : Algebra.norm ℚ (x : K19) =
      (a : ℚ) ^ 2 + (a : ℚ) * (b : ℚ) + 5 * (b : ℚ) ^ 2 :=
    ed19_norm_coord (x := x) (a := a) (b := b) hab
  have hnorm1 : |Algebra.norm ℚ (x : K19)| = 1 := by
    simpa using (NumberField.Units.norm (K := K19) x)
  have hquad : (a : ℚ) ^ 2 + (a : ℚ) * (b : ℚ) + 5 * (b : ℚ) ^ 2 = 1 := by
    have hnonneg : 0 ≤ (a : ℚ) ^ 2 + (a : ℚ) * (b : ℚ) + 5 * (b : ℚ) ^ 2 := by
      have h4 : 4 * ((a : ℚ) ^ 2 + (a : ℚ) * (b : ℚ) + 5 * (b : ℚ) ^ 2) =
          (2 * (a : ℚ) + (b : ℚ)) ^ 2 + 19 * (b : ℚ) ^ 2 := by ring
      nlinarith [sq_nonneg (2 * (a : ℚ) + (b : ℚ)), sq_nonneg (b : ℚ)]
    rw [hN] at hnorm1
    rw [abs_of_nonneg hnonneg] at hnorm1
    exact hnorm1
  have hb : b = 0 := by
    have h4 : (2 * (a : ℚ) + (b : ℚ)) ^ 2 + 19 * (b : ℚ) ^ 2 = 4 := by
      have h4' : 4 * ((a : ℚ) ^ 2 + (a : ℚ) * (b : ℚ) + 5 * (b : ℚ) ^ 2) =
          (2 * (a : ℚ) + (b : ℚ)) ^ 2 + 19 * (b : ℚ) ^ 2 := by ring
      rw [hquad] at h4'
      norm_num at h4'
      exact h4'.symm
    have hle : 19 * (b : ℚ) ^ 2 ≤ 4 := by
      nlinarith [sq_nonneg (2 * (a : ℚ) + (b : ℚ)), h4]
    by_contra hb0
    have hcases : (1 : ℤ) ≤ b ∨ b ≤ -1 := by omega
    rcases hcases with hbpos | hbneg
    · have hbq : (1 : ℚ) ≤ (b : ℚ) := by exact_mod_cast hbpos
      have hsq : (1 : ℚ) ≤ (b : ℚ) ^ 2 := by
        nlinarith [sq_nonneg ((b : ℚ) - 1)]
      nlinarith
    · have hbq : (b : ℚ) ≤ -1 := by exact_mod_cast hbneg
      have hsq : (1 : ℚ) ≤ (b : ℚ) ^ 2 := by
        nlinarith [sq_nonneg ((b : ℚ) + 1)]
      nlinarith
  subst b
  have ha2 : (a : ℚ) ^ 2 = 1 := by
    simpa using hquad
  have ha : a = 1 ∨ a = -1 := by
    rcases (sq_eq_one_iff.mp ha2) with h | h
    · exact Or.inl (by exact_mod_cast h)
    · exact Or.inr (by exact_mod_cast h)
  rcases ha with ha1 | ha2
  · left
    have hxK : (x : K19) = 1 := by
      rw [ha1] at hab
      simpa using hab
    exact Units.ext (Subtype.ext hxK)
  · right
    have hxK : (x : K19) = -1 := by
      rw [ha2] at hab
      simpa using hab
    exact Units.ext (Subtype.ext hxK)

/-- элементы torsion-подгруппы K19: только ±1 (следствие классификации единиц). -/
lemma ed19_torsion_eq_one_or_neg_one (x : NumberField.Units.torsion K19) :
    (x : (𝓞 K19)ˣ) = 1 ∨ (x : (𝓞 K19)ˣ) = -1 :=
  ed19_unit_eq_one_or_neg_one x.1

/-- torsionOrder K19 = 2: torsion-подгруппа = {±1} (порт K7/K23). -/
theorem ed19_torsionOrder : NumberField.Units.torsionOrder K19 = 2 := by
  classical
  letI : Fintype (NumberField.Units.torsion K19) := Fintype.ofFinite _
  rw [NumberField.Units.torsionOrder, Nat.card_eq_fintype_card]
  refine (Finset.card_eq_two.2
    ⟨1, ⟨-1, ?mem⟩, ?hne, Finset.ext (fun x ↦ ⟨fun _ ↦ ?memIn, fun _ ↦ Finset.mem_univ _⟩)⟩)
  · rw [NumberField.Units.torsion, CommGroup.mem_torsion, isOfFinOrder_iff_pow_eq_one]
    exact ⟨2, by norm_num, by ext <;> norm_num⟩
  · simp [← Subtype.coe_ne_coe]
  · rw [Finset.mem_insert, Finset.mem_singleton, ← Subtype.val_inj, ← Subtype.val_inj]
    exact ed19_torsion_eq_one_or_neg_one x

/-- у K19 ровно одно бесконечное место: card (InfinitePlace K19) = r1 + r2 = 1. -/
lemma ed19_card_infinitePlace : Fintype.card (NumberField.InfinitePlace K19) = 1 := by
  rw [NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces]
  rw [WitnessP19.nrRealPlaces_zero19, WitnessP19.nrComplexPlaces_one19]

/-- ранг группы единиц K19 равен 0 (все единицы — корни из 1). -/
lemma ed19_rank : NumberField.Units.rank K19 = 0 := by
  change Fintype.card (NumberField.InfinitePlace K19) - 1 = 0
  rw [ed19_card_infinitePlace]

/-- регулятор K19 = 1: матрица регулятора индексирована пустым типом,
детерминант пустой матрицы = 1 (порт K7/K23). -/
theorem ed19_regulator : NumberField.Units.regulator K19 = 1 := by
  classical
  have hcard : Fintype.card (NumberField.InfinitePlace K19) = 1 := ed19_card_infinitePlace
  let e0 : NumberField.InfinitePlace K19 ≃ Fin 1 := Fintype.equivFinOfCardEq hcard
  let w' : NumberField.InfinitePlace K19 := e0.symm 0
  have hw : ∀ w : NumberField.InfinitePlace K19, w = w' := by
    intro w
    apply e0.injective
    have hlt1 : (e0 w).val < 1 := (e0 w).isLt
    have hlt2 : (e0 w').val < 1 := (e0 w').isLt
    apply Fin.ext
    omega
  haveI : IsEmpty {w : NumberField.InfinitePlace K19 // w ≠ w'} := by
    refine ⟨fun x => ?_⟩
    exact x.2 (hw x.1)
  haveI : IsEmpty (Fin (NumberField.Units.rank K19)) := by
    rw [ed19_rank]
    exact ⟨fun i => (Nat.not_lt_zero i.val) i.isLt⟩
  let e : {w : NumberField.InfinitePlace K19 // w ≠ w'} ≃ Fin (NumberField.Units.rank K19) :=
    Equiv.equivOfIsEmpty _ _
  rw [NumberField.Units.regulator_eq_det (K := K19) w' e]
  simp

/-- h(K19) = 1 (witness_p19: `witness19_classNumber_one`, 𝓞 K19 — PID). -/
theorem ed19_classNumber_eq_one : NumberField.classNumber K19 = 1 :=
  WitnessP19.witness19_classNumber_one

/-- residue ζ_K19 = π·h(K19)/√19 при условии torsionOrder = 2, regulator = 1,
r1 = 0, r2 = 1, discr = −19 — подстановка в `dedekindZeta_residue_def`. -/
theorem dedekindZeta_residue_K19_of_torsion_reg
    (htor : NumberField.Units.torsionOrder K19 = 2)
    (hreg : NumberField.Units.regulator K19 = 1) :
    NumberField.dedekindZeta_residue K19 =
      (Real.pi * (NumberField.classNumber K19 : ℝ)) / Real.sqrt 19 := by
  rw [NumberField.dedekindZeta_residue_def]
  rw [WitnessP19.nrRealPlaces_zero19, WitnessP19.nrComplexPlaces_one19, hreg, htor,
    WitnessP19.discr_K19]
  norm_num
  field_simp [show (Real.sqrt (19 : ℝ)) ≠ 0 from (Real.sqrt_pos_of_pos (by norm_num)).ne']

/-- **residue ζ_K19 = π·h(K19)/√19 — БЕЗУСЛОВНО** (E-C(1)/W-E1 для K19;
torsionOrder и regulator доказаны выше). -/
theorem dedekindZeta_residue_K19 :
    NumberField.dedekindZeta_residue K19 =
      (Real.pi * (NumberField.classNumber K19 : ℝ)) / Real.sqrt 19 :=
  dedekindZeta_residue_K19_of_torsion_reg ed19_torsionOrder ed19_regulator

/-- **НОВАЯ residue-витрина K19**: residue ζ_K19 = π/√19 — подстановка
h(K19) = 1 в безусловную `dedekindZeta_residue_K19`. -/
theorem ed19_residue_value :
    NumberField.dedekindZeta_residue K19 = Real.pi / Real.sqrt 19 := by
  rw [dedekindZeta_residue_K19]
  rw [ed19_classNumber_eq_one]
  norm_num

/-- χ₁₉ нетривиален: χ₁₉(−1) = −1 ≠ 1 (нужно для дифференцируемости L в 1). -/
theorem ed19_chi_ne_one : AnalyticL.chi_p 19 ≠ 1 := by
  intro h
  have hneg := DFunLike.congr_fun h (-1 : ZMod 19)
  have hv : AnalyticL.chi_p 19 (-1 : ZMod 19) = -1 :=
    AnalyticL.chi_p_neg_one 19 (by norm_num)
  have htriv : (1 : DirichletCharacter ℂ 19) (-1 : ZMod 19) = 1 := by
    change (1 : MulChar (ZMod 19) ℂ) (-1 : ZMod 19) = 1
    exact MulChar.one_apply (x := (-1 : ZMod 19))
      (isUnit_neg_one : IsUnit (-1 : ZMod 19))
  rw [hv, htriv] at hneg
  norm_num at hneg

/-- L(1, χ₁₉): специальное значение через residue ζ_K19. Если на Re s > 1 выполнена
факторизация ζ_K19(s) = ζ(s)·L(s,χ₁₉) (цель W-D3, гипотеза `hfac`), то умножение
пределов в s → 1⁺ даёт L(1,χ₁₉) = residue ζ_K19 = π·h(K19)/√19 (порт K7/K23;
legacy: hfac-версия — безусловно в §19a: `ed19_specialValue_h_unconditional`). -/
theorem ed19_specialValue_of_factorization
    (hfac : ∀ s : ℂ, 1 < s.re → NumberField.dedekindZeta K19 s =
      riemannZeta s * DirichletCharacter.LFunction (AnalyticL.chi_p 19) s) :
    DirichletCharacter.LFunction (AnalyticL.chi_p 19) 1 =
      (((Real.pi * (NumberField.classNumber K19 : ℝ)) / Real.sqrt (19 : ℝ)) : ℂ) := by
  classical
  have hχ1 : AnalyticL.chi_p 19 ≠ 1 := ed19_chi_ne_one
  have hdiff : DifferentiableAt ℂ (DirichletCharacter.LFunction (AnalyticL.chi_p 19)) 1 :=
    DirichletCharacter.differentiableAt_LFunction (AnalyticL.chi_p 19) 1 (Or.inr hχ1)
  have hLnhds : Tendsto (DirichletCharacter.LFunction (AnalyticL.chi_p 19)) (𝓝 (1 : ℂ))
      (𝓝 (DirichletCharacter.LFunction (AnalyticL.chi_p 19) 1)) :=
    hdiff.continuousAt.tendsto
  have hLreal : Tendsto (fun s : ℝ =>
        DirichletCharacter.LFunction (AnalyticL.chi_p 19) (s : ℂ)) (𝓝[>] (1 : ℝ))
      (𝓝 (DirichletCharacter.LFunction (AnalyticL.chi_p 19) 1)) := by
    exact hLnhds.comp AnalyticSpecial.tendsto_ofReal_nhdsGT_one
  have hz := AnalyticSpecial.tendsto_sub_one_mul_riemannZeta_gt
  have hmul : Tendsto (fun s : ℝ =>
        (((s : ℂ) - 1) * riemannZeta (s : ℂ)) *
          DirichletCharacter.LFunction (AnalyticL.chi_p 19) (s : ℂ)) (𝓝[>] (1 : ℝ))
      (𝓝 (DirichletCharacter.LFunction (AnalyticL.chi_p 19) 1)) := by
    simpa using (hz.mul hLreal)
  have heq : ∀ᶠ s : ℝ in 𝓝[>] (1 : ℝ),
      ((s : ℂ) - 1) * NumberField.dedekindZeta K19 (s : ℂ) =
        ((s : ℂ) - 1) * riemannZeta (s : ℂ) *
          DirichletCharacter.LFunction (AnalyticL.chi_p 19) (s : ℂ) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hsre : 1 < (s : ℂ).re := by simpa using hs
    rw [hfac (s : ℂ) hsre]
    ring
  have hres : Tendsto (fun s : ℝ =>
        ((s : ℂ) - 1) * NumberField.dedekindZeta K19 (s : ℂ)) (𝓝[>] (1 : ℝ))
      (𝓝 ((NumberField.dedekindZeta_residue K19 : ℝ) : ℂ)) := by
    simpa using (NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT K19)
  have hres_eq : ((NumberField.dedekindZeta_residue K19 : ℝ) : ℂ) =
      DirichletCharacter.LFunction (AnalyticL.chi_p 19) 1 :=
    tendsto_nhds_unique (hres.congr' heq) hmul
  rw [dedekindZeta_residue_K19] at hres_eq
  rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast] at hres_eq
  exact hres_eq.symm

/-- **Численное специальное значение K19**: L(1,χ₁₉) = π/√19 при гипотезе
факторизации ζ_K19 = ζ·L(χ₁₉) (`hfac`) — подстановка h(K19) = 1
(legacy: безусловная версия — `ed19_specialValue_unconditional` в §19a ниже). -/
theorem ed19_specialValue_one_of_factorization
    (hfac : ∀ s : ℂ, 1 < s.re → NumberField.dedekindZeta K19 s =
      riemannZeta s * DirichletCharacter.LFunction (AnalyticL.chi_p 19) s) :
    DirichletCharacter.LFunction (AnalyticL.chi_p 19) 1 =
      ((Real.pi / Real.sqrt (19 : ℝ)) : ℂ) := by
  calc
    DirichletCharacter.LFunction (AnalyticL.chi_p 19) 1 =
        (((Real.pi * (NumberField.classNumber K19 : ℝ)) / Real.sqrt (19 : ℝ)) : ℂ) :=
      ed19_specialValue_of_factorization hfac
    _ = ((Real.pi / Real.sqrt (19 : ℝ)) : ℂ) := by
      have hc : (NumberField.classNumber K19 : ℝ) = (1 : ℝ) := by
        rw [ed19_classNumber_eq_one]
        norm_num
      simp [hc]

/-- ШАГ 2 в форме каркаса `AnalyticL.specialValueGoal 19 K19` при hfac19
(legacy: безусловная версия — `ed19_specialValueGoal_unconditional` в §19a ниже). -/
theorem ed19_specialValueGoal_of_factorization
    (hfac : ∀ s : ℂ, 1 < s.re → NumberField.dedekindZeta K19 s =
      riemannZeta s * DirichletCharacter.LFunction (AnalyticL.chi_p 19) s) :
    AnalyticL.specialValueGoal 19 K19 := by
  intro _hdiscr
  simpa [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast] using
    (ed19_specialValue_of_factorization hfac)

/-- Σ_{a=0}^{18} (a/19)·a = −19 (norm_num). -/
theorem ed19_dirichletSum : XAltHminus.dirichletSum 19 = -19 := by
  norm_num [XAltHminus.dirichletSum, Finset.sum_range_succ]

/-- h₋(19) = −(dirichletSum 19)/19 = 1 (прямое вычисление). -/
theorem ed19_hminus19 : XAltHminus.hminus 19 = 1 := by
  unfold XAltHminus.hminus
  rw [ed19_dirichletSum]
  norm_num

/-- Мост ℤ↔ℂ: (h₋(19) : ℂ) = hminusDirichlet 19 χ₁₉ (БЕЗУСЛОВНО). -/
theorem ed19_hminus_complex_eq :
    (XAltHminus.hminus 19 : ℂ) = AnalyticL.hminusDirichlet 19 (AnalyticL.chi_p 19) :=
  AnalyticMerge.hminus_complex_eq 19 (by norm_num : 5 ≤ 19)

/-- Вычислимое χ-значение: hminusDirichlet 19 (χ₁₉) = 1. -/
theorem ed19_hminusDirichlet :
    AnalyticL.hminusDirichlet 19 (AnalyticL.chi_p 19) = 1 := by
  calc
    AnalyticL.hminusDirichlet 19 (AnalyticL.chi_p 19) = (XAltHminus.hminus 19 : ℂ) :=
      (ed19_hminus_complex_eq).symm
    _ = 1 := by
      rw [ed19_hminus19]
      norm_num

/-- **ЗАМЫКАНИЕ W-E5 для p = 19 при hfac19**:
`AnalyticL.glueGoal 19` = hminusDirichlet 19 (χ₁₉) = (√19/π)·L(1,χ₁₉).
Путь: hminusDirichlet 19 (χ₁₉) = 1 (численно h₋(19) = 1) и, при факторизации
ζ_K19 = ζ·L(χ₁₉) (hfac), L(1,χ₁₉) = π/√19 (`ed19_specialValue_one_of_factorization`);
(√19/π)·(π/√19) = 1 (legacy: безусловная версия — `ed19_glueGoal_unconditional`
в §19a ниже). -/
theorem ed19_glueGoal_of_factorization
    (hfac : ∀ s : ℂ, 1 < s.re → NumberField.dedekindZeta K19 s =
      riemannZeta s * DirichletCharacter.LFunction (AnalyticL.chi_p 19) s) :
    AnalyticL.glueGoal 19 := by
  unfold AnalyticL.glueGoal
  rw [ed19_hminusDirichlet]
  have hsqrt : (Real.sqrt (19 : ℝ) : ℂ) ≠ 0 := by
    intro h
    exact (Real.sqrt_pos.2 (by norm_num : 0 < (19 : ℝ))).ne' (Complex.ofReal_injective h)
  have hpi : (Real.pi : ℂ) ≠ 0 := by
    intro h
    exact Real.pi_ne_zero (Complex.ofReal_injective h)
  have hR : (Real.sqrt (19 : ℝ) : ℂ) / (Real.pi : ℂ) *
        DirichletCharacter.LFunction (AnalyticL.chi_p 19) 1 = 1 := by
    rw [ed19_specialValue_one_of_factorization hfac]
    field_simp [hsqrt, hpi]
  exact hR.symm

/-- ЗАМЫКАНИЕ W-E5 (ℤ-форма h₋): glueFull 19 при hfac19 (legacy: безусловная
версия — `ed19_glueFull_unconditional` ниже). -/
theorem ed19_glueFull_of_factorization
    (hfac : ∀ s : ℂ, 1 < s.re → NumberField.dedekindZeta K19 s =
      riemannZeta s * DirichletCharacter.LFunction (AnalyticL.chi_p 19) s) :
    AnalyticMerge.glueFull 19 :=
  AnalyticMerge.glueFull_of_glueGoal 19 (by norm_num : 5 ≤ 19)
    (ed19_glueGoal_of_factorization hfac)

-- =====================================================================
-- §19a. p = 19: ШАГ 1..2 / ЗАМЫКАНИЕ W-E5 БЕЗУСЛОВНО
--       (coeff_identity19_final: `CoeffIdentity19Final.coeffIdentityK19_proved`
--       доказано ⟹ `CoeffIdentity19Final.zetaK19_unconditional` снимает hfac19;
--       образец — блок ed7_*_unconditional в §2 выше)
-- =====================================================================

/-- **ШАГ 1, БЕЗУСЛОВНО (W-D3 для K19)**: ζ_K19(s) = ζ(s)·L(s,χ₁₉) при Re s > 1.
Сборка: `CoeffIdentity19Final.coeffIdentityK19_proved` (W-D2, coeff_identity19_final)
→ `CoeffIdentity19Final.zetaK19_unconditional`. -/
theorem ed19_zeta_factor {s : ℂ} (hs : 1 < s.re) :
    NumberField.dedekindZeta K19 s =
      riemannZeta s * DirichletCharacter.LFunction (AnalyticL.chi_p 19) s :=
  CoeffIdentity19Final.zetaK19_unconditional hs

/-- ШАГ 1 в hfac-форме (сигнатура `ed19_specialValue_of_factorization`), БЕЗУСЛОВНО. -/
theorem ed19_hfac_unconditional :
    ∀ s : ℂ, 1 < s.re →
      NumberField.dedekindZeta K19 s =
        riemannZeta s * DirichletCharacter.LFunction (AnalyticL.chi_p 19) s := fun s hs =>
  ed19_zeta_factor hs

/-- ШАГ 2, БЕЗУСЛОВНО: L(1, χ₁₉) = π·classNumber(K19)/√19 (аналитическое ядро —
`ed19_specialValue_of_factorization`; hfac безусловна). -/
theorem ed19_specialValue_h_unconditional :
    DirichletCharacter.LFunction (AnalyticL.chi_p 19) 1 =
      (((Real.pi * (NumberField.classNumber K19 : ℝ)) /
        Real.sqrt (19 : ℝ)) : ℂ) :=
  ed19_specialValue_of_factorization ed19_hfac_unconditional

/-- **ШАГ 2, численно, БЕЗУСЛОВНО**: L(1, χ₁₉) = π/√19 — безусловная подстановка
h(K19) = 1 (`ed19_classNumber_eq_one`) в `ed19_specialValue_h_unconditional`
(то же утверждение в coeff_identity19_final —
`CoeffIdentity19Final.specialValue_K19_unconditional`). -/
theorem ed19_specialValue_unconditional :
    DirichletCharacter.LFunction (AnalyticL.chi_p 19) 1 =
      ((Real.pi / Real.sqrt (19 : ℝ)) : ℂ) := by
  calc
    DirichletCharacter.LFunction (AnalyticL.chi_p 19) 1 =
        (((Real.pi * (NumberField.classNumber K19 : ℝ)) / Real.sqrt (19 : ℝ)) : ℂ) :=
      ed19_specialValue_h_unconditional
    _ = ((Real.pi / Real.sqrt (19 : ℝ)) : ℂ) := by
      have hc : (NumberField.classNumber K19 : ℝ) = (1 : ℝ) := by
        rw [ed19_classNumber_eq_one]
        norm_num
      simp [hc]

/-- ШАГ 2 в форме каркаса `AnalyticL.specialValueGoal 19 K19`, БЕЗУСЛОВНО. -/
theorem ed19_specialValueGoal_unconditional :
    AnalyticL.specialValueGoal 19 K19 := by
  intro _hdiscr
  simpa [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast] using
    (ed19_specialValue_h_unconditional)

/-- **ЗАМЫКАНИЕ W-E5 для p = 19, БЕЗУСЛОВНО**:
`AnalyticL.glueGoal 19` = hminusDirichlet 19 (χ₁₉) = (√19/π)·L(1,χ₁₉).
Путь: hminusDirichlet 19 (χ₁₉) = 1 (`ed19_hminusDirichlet`, численно h₋(19) = 1)
и L(1,χ₁₉) = π/√19 (`ed19_specialValue_unconditional` — безусловно: ШАГ 1
`ed19_zeta_factor`/`ed19_hfac_unconditional` + h(K19) = 1);
(√19/π)·(π/√19) = 1 (полевая алгебра). -/
theorem ed19_glueGoal_unconditional : AnalyticL.glueGoal 19 := by
  unfold AnalyticL.glueGoal
  rw [ed19_hminusDirichlet]
  have hsqrt : (Real.sqrt (19 : ℝ) : ℂ) ≠ 0 := by
    intro h
    exact (Real.sqrt_pos.2 (by norm_num : 0 < (19 : ℝ))).ne' (Complex.ofReal_injective h)
  have hpi : (Real.pi : ℂ) ≠ 0 := by
    intro h
    exact Real.pi_ne_zero (Complex.ofReal_injective h)
  have hR : (Real.sqrt (19 : ℝ) : ℂ) / (Real.pi : ℂ) *
        DirichletCharacter.LFunction (AnalyticL.chi_p 19) 1 = 1 := by
    rw [ed19_specialValue_unconditional]
    field_simp [hsqrt, hpi]
  exact hR.symm

/-- ЗАМЫКАНИЕ W-E5 для p = 19 (имя из постановки), БЕЗУСЛОВНО. -/
theorem ed19_glueGoal_closed : AnalyticL.glueGoal 19 :=
  ed19_glueGoal_unconditional

/-- ЗАМЫКАНИЕ W-E5 (ℤ-форма h₋): glueFull 19, БЕЗУСЛОВНО. -/
theorem ed19_glueFull_unconditional : AnalyticMerge.glueFull 19 :=
  AnalyticMerge.glueFull_of_glueGoal 19 (by norm_num : 5 ≤ 19)
    ed19_glueGoal_unconditional

/-- **ШАГ 3 (ℂ-форма), БЕЗУСЛОВНО** (численно): h₋(19) = 1 = classNumber K19. -/
theorem ed19_hminus_eq_classNumber_num_c :
    (XAltHminus.hminus 19 : ℂ) = (NumberField.classNumber K19 : ℂ) := by
  rw [ed19_hminus19]
  norm_num [ed19_classNumber_eq_one]

/-- **ШАГ 3 (ℤ-форма), БЕЗУСЛОВНО**: h₋(19) = classNumber K19. -/
theorem ed19_hminus_eq_classNumber_num_z :
    XAltHminus.hminus 19 = (NumberField.classNumber K19 : ℤ) := by
  exact_mod_cast ed19_hminus_eq_classNumber_num_c

/-- E-D финал `AnalyticMerge.glueFullFinal 19 K19`, БЕЗУСЛОВНО (численно). -/
theorem ed19_glueFullFinal_num : AnalyticMerge.glueFullFinal 19 K19 := by
  intro _hdiscr
  exact ed19_hminus_eq_classNumber_num_c

/-- E-D финал `AnalyticL.glueGoalFinal 19 K19`, БЕЗУСЛОВНО (χ-форма). -/
theorem ed19_glueGoalFinal_num : AnalyticL.glueGoalFinal 19 K19 := by
  intro _hdiscr
  calc
    AnalyticL.hminusDirichlet 19 (AnalyticL.chi_p 19) = (XAltHminus.hminus 19 : ℂ) :=
      (ed19_hminus_complex_eq).symm
    _ = (NumberField.classNumber K19 : ℂ) :=
          ed19_hminus_eq_classNumber_num_c

/-- **2 — первообразный корень по модулю 19**: orderOf (2 : ZMod 19) = 18 = p−1. -/
lemma hord2_ed19 : orderOf (2 : ZMod 19) = 18 := by
  refine orderOf_zmod_eq_of_pow (p := 19) (b := 2) (N := 18) (by norm_num) ?_ ?_
  · decide
  · intro d hd hlt
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd (by norm_num)
    have hcases : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 6 ∨ d = 9 := by
      interval_cases d <;> norm_num at hd <;> decide
    rcases hcases with rfl | rfl | rfl | rfl | rfl
    · decide
    · decide
    · decide
    · decide
    · decide

/-- **МАСТЕР (p = 19; общий b), БЕЗУСЛОВНО** (численно: h₋(19) = 1 =
classNumber K19): для 1 ≤ n < 19 и полного периода b: X_{T/2}(n/19) = −(n/19)·(b+1)·classNumber K19. -/
theorem master_ed19_num (b : ℕ) (hcop : Nat.Coprime b 19)
    (hord : orderOf (b : ZMod 19) = 18)
    (n : ℕ) (hn1 : 1 ≤ n) (hnp : n < 19) :
    XAltNumerator.xn_X 19 b n =
      -(legendreSym 19 (n : ℤ)) * ((b : ℤ) + 1) *
        (NumberField.classNumber K19 : ℤ) := by
  have hX := XAltMaster.xam_master (p := 19) (b := b) (n := n)
    (hp7 := by norm_num) (hp4 := by norm_num) (hcop := hcop) (hord := hord) hn1 hnp
  have hbridge_z : XAltHminus.hminus 19 =
      (NumberField.classNumber K19 : ℤ) :=
    ed19_hminus_eq_classNumber_num_z
  calc
    XAltNumerator.xn_X 19 b n
        = -(legendreSym 19 (n : ℤ)) * ((b : ℤ) + 1) * XAltHminus.hminus 19 := hX
    _ = -(legendreSym 19 (n : ℤ)) * ((b : ℤ) + 1) *
          (NumberField.classNumber K19 : ℤ) := by
          rw [hbridge_z]

/-- **МАСТЕР (p = 19, b = 2), БЕЗУСЛОВНО**: X_{T/2}(n/19) = −(n/19)·3·classNumber K19. -/
theorem master_ed19_2_num (n : ℕ) (hn1 : 1 ≤ n) (hnp : n < 19) :
    XAltNumerator.xn_X 19 2 n =
      -(legendreSym 19 (n : ℤ)) * ((2 : ℤ) + 1) *
        (NumberField.classNumber K19 : ℤ) :=
  master_ed19_num 2 (by norm_num : Nat.Coprime 2 19) hord2_ed19 n hn1 hnp

/-- **ПОЛНАЯ теорема `AnalyticMerge.glue_final 19 b n K19`, БЕЗУСЛОВНО**. -/
theorem glue_final_ed19_num (b : ℕ) (n : ℕ) (hn1 : 1 ≤ n) (hnp : n < 19) :
    AnalyticMerge.glue_final 19 b n K19 := by
  intro hdiscr h7 h4 hcop hord hn1' hnp' hfull hspec
  have hxam : XAltNumerator.xn_X 19 b n =
      -(legendreSym 19 (n : ℤ)) * ((b : ℤ) + 1) * XAltHminus.hminus 19 :=
    XAltMaster.xam_master (p := 19) (b := b) (n := n) h7 h4 hcop hord hn1' hnp'
  exact AnalyticMerge.master_classNumber (p := 19) (b := b) (n := n)
    (K := K19) hxam ed19_hminus_eq_classNumber_num_c

/-- Полная Prop-форма для b = 2, БЕЗУСЛОВНО. -/
theorem glue_final_ed19_2_num (n : ℕ) (hn1 : 1 ≤ n) (hnp : n < 19) :
    AnalyticMerge.glue_final 19 2 n K19 :=
  glue_final_ed19_num 2 n hn1 hnp

/-- Численная витрина (n = 1, b = 2): X_{T/2}(1/19) = −(2+1)·h₋(19) = −3
(сверено python-ом: знакопеременная сумма цифр полного 18-значного периода
дроби 1/19 в базе 2 равна −3). -/
theorem ed19_x1_2 : XAltNumerator.xn_X 19 2 1 = -3 := by
  have h := master_ed19_2_num 1 (by norm_num : 1 ≤ 1) (by norm_num : 1 < 19)
  rw [h]
  rw [ed19_classNumber_eq_one]
  norm_num

/-!
# ИТОГ: что собрано и что осталось

Собрано (rc=0, 0 sorry/axiom; namespace AnalyticEDPsmall; файл analytic_ed7_11_19.lean):

* p = 11 — БЕЗУСЛОВНО (ζ-факторизация снята через `CoeffIdentityFinal.coeffIdentityK11_proved`):
  ed11_zeta_factor, ed11_hfac_unconditional, ed11_specialValue_h_unconditional
  (L(1,χ₁₁) = π·h(K11)/√11), ed11_specialValue_unconditional (L(1,χ₁₁) = π/√11),
  ed11_specialValueGoal_unconditional; численно: ed11_dirichletSum (S = −11),
  ed11_hminus11 (h₋(11) = 1), ed11_hminusDirichlet (hminusDirichlet 11 χ₁₁ = 1);
  ЗАМЫКАНИЕ W-E5: ed11_glueGoal_unconditional = ed11_glueGoal_closed
  (AnalyticL.glueGoal 11), ed11_glueFull_unconditional; мосты
  ed11_hminus_eq_classNumber_num_c/_z (h₋(11) = classNumber K11),
  ed11_glueFullFinal_num, ed11_glueGoalFinal_num; структурные (при hglue)
  ed11_hminus_eq_classNumber_c/_z, ed11_glueFullFinal, ed11_glueGoalFinal;
  hord2_ed11; master_ed11_num/master_ed11_2_num, glue_final_ed11_num/
  glue_final_ed11_2_num; витрина ed11_x1_2 (X(1/11) = −3).
* p = 7 — БЕЗУСЛОВНО (ζ-факторизация снята через
  `CoeffIdentity7Final.coeffIdentityK7_proved`): ed7_zeta_factor, ed7_hfac_unconditional,
  ed7_specialValue_h_unconditional (L(1,χ₇) = π·h(K7)/√7), ed7_specialValue_unconditional
  (L(1,χ₇) = π/√7), ed7_specialValueGoal_unconditional; residue и h(K7) = 1 безусловны
  (ed7_residue, ed7_residue_value = π/√7 — из analytic_special7); ЗАМЫКАНИЕ W-E5:
  ed7_glueGoal_unconditional = ed7_glueGoal_closed (AnalyticL.glueGoal 7),
  ed7_glueFull_unconditional (AnalyticMerge.glueFull 7); hfac-версии
  ed7_specialValueGoal_of_factorization, ed7_glueGoal_of_factorization,
  ed7_glueFull_of_factorization — legacy; численно: ed7_dirichletSum (S = −7),
  ed7_hminus7, ed7_hminusDirichlet; мосты ed7_hminus_eq_classNumber_num_c/_z,
  ed7_glueFullFinal_num, ed7_glueGoalFinal_num — БЕЗУСЛОВНО; hord3_ed7;
  master_ed7_num/master_ed7_3_num, glue_final_ed7_num/glue_final_ed7_3_num —
  БЕЗУСЛОВНО; витрина ed7_x1_3 (X(1/7) = −4).
* p = 19 — БЕЗУСЛОВНО (ζ-факторизация снята через
  `CoeffIdentity19Final.coeffIdentityK19_proved`): ed19_zeta_factor,
  ed19_hfac_unconditional, ed19_specialValue_h_unconditional (L(1,χ₁₉) =
  π·h(K19)/√19), ed19_specialValue_unconditional (L(1,χ₁₉) = π/√19),
  ed19_specialValueGoal_unconditional; residue ζ_K19 = π·h(K19)/√19 БЕЗУСЛОВНО
  (ed19_torsionOrder, ed19_regulator, dedekindZeta_residue_K19) и численно
  residue = π/√19 (ed19_residue_value); ЗАМЫКАНИЕ W-E5: ed19_glueGoal_unconditional
  = ed19_glueGoal_closed (AnalyticL.glueGoal 19), ed19_glueFull_unconditional
  (AnalyticMerge.glueFull 19); hfac-версии ed19_specialValue_of_factorization,
  ed19_specialValue_one_of_factorization, ed19_specialValueGoal_of_factorization,
  ed19_glueGoal_of_factorization, ed19_glueFull_of_factorization — legacy;
  численно: ed19_dirichletSum (S = −19), ed19_hminus19, ed19_hminusDirichlet;
  мосты ed19_hminus_eq_classNumber_num_c/_z, ed19_glueFullFinal_num,
  ed19_glueGoalFinal_num — БЕЗУСЛОВНО; hord2_ed19; master_ed19_num/
  master_ed19_2_num, glue_final_ed19_num/glue_final_ed19_2_num — БЕЗУСЛОВНО;
  витрина ed19_x1_2 (X(1/19) = −3).

Осталось (внешние зоны):
  1. W-E5 в ОБЩЕМ виде: `AnalyticL.glueGoal p` для произвольного p ≡ 3 (mod 4)
     (аналитическое ядро; для p = 7/11/19 закрыто численно здесь, для p = 23 —
     в analytic_ed23).
-/

end AnalyticEDPsmall
