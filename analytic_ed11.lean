import analytic_special
import analytic_merge
import analytic_factor
import x_alt_hminus

/-! Сборка (проект ath/lean; нужны olean'ы E-блока в ath/lean, уже собраны):
```
LEAN_PATH=/home/cc/src/wmw/ath/lean lake env lean -R . analytic_ed11.lean
```
-/

set_option linter.unnecessarySeqFocus false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false

/-!
# analytic_ed11.lean — E-D СШИВКА для p = 11 (namespace `AnalyticED11`)

ПОЛНАЯ АНАЛИТИЧЕСКАЯ цепочка (modulo ζ-факторизации hfac и формулы Дирихле
hglue; БЕЗ численных h₋-инстансов и БЕЗ численного classNumber K11 = 1):

    ШАГ 1  ζ_K11(s) = ζ(s)·L(s,χ₁₁)  на Re s > 1  (W-D3; из коэффициентной
           леммы `AnalyticFactor.coeffIdentityK11` (W-D2) — теорема
           `zeta_factor_ed11_of_coeffIdentity` / `hfac_of_coeffIdentity`;
           coeffIdentityK11 ПОКА НЕ доказана (открытая цель мультипликативности
           a_n в analytic_coeff) — поэтому везде гипотеза hfac/hcoeff)
    ШАГ 2  residue ζ_K11 = π·h(K11)/√11 — БЕЗУСЛОВНО (`ed11_residue`,
           analytic_special §4: torsionOrder=2, regulator=1, r1=0, r2=1,
           discr=−11 — всё доказано для K11); умножение пределов
           ((s−1)ζ_K11 → residue и → 1·L(1,χ₁₁), riemannZeta_residue_one)
           ⟹ L(1,χ₁₁) = π·h(K11)/√11 при hfac (`ed11_specialValue`,
           `ed11_specialValueGoal` — analytic_special §5)
    ШАГ 3  h₋(11) = (√11/π)·L(1,χ₁₁) — ЭТО формула Дирихле в форме конечных
           сумм (`AnalyticL.glueGoal 11`; открытая цель W-E5, общая для всех p:
           даже для p=23 в analytic_glue23 она закрыта ЧИСЛЕННО h₋(23)=3);
           здесь оставлена гипотезой `hglue`. Мост h₋ ↔ hminusDirichlet —
           `ed11_hminus_complex_eq` (БЕЗУСЛОВНО, AnalyticMerge §3);
           подстановка ШАГ 2 + полевая алгебра (√11/π)·(π·h/√11) = h
           ⟹ h₋(11) = classNumber K11 в ℂ и в ℤ
           (`ed11_hminus_eq_classNumber_c` / `_z`), и Prop-формы каркаса
           `ed11_glueFullFinal`, `ed11_glueGoalFinal`
    ШАГ 4  МАСТЕР: xam_master (p=11, b=2) + мост h₋ = classNumber
           ⟹ X_{T/2}(n/11) = −(n/11)·(2+1)·classNumber K11
           (`master_ed11`, `glue_final_ed11` — полная теорема).

## ⚠️ ВАЖНО о параметре b (расхождение с постановкой «b=10, коэффициент 11»)

Постановка «xam_master (p=11, b=10) ⟹ X(n/11) = −(n/11)·11·classNumber K11»
МАТЕМАТИЧЕСКИ НЕВЕРНА: xam_master требует full-reptend
`orderOf (b : ZMod p) = p−1`, а 10 ≡ −1 (mod 11) имеет ПОРЯДОК 2 (не 10):
`hord10_ed11 : orderOf (10 : ZMod 11) = 2`. Соответственно заключение ложно
(численно: X(1/11) при основании 10 = 0−9+0−9+…+0−9 = −45 ≠ −11·h₋(11) = −11;
уже даже сдвиговое свойство X(n/P) = (n/p)·X(1/P) требует полного периода).

Настоящие первообразные корни mod 11: {2, 6, 7, 8}. ЕДИНСТВЕННЫЙ правильный
мастер-инстанс, согласованный с численными свидетелями репозитория
(`x_alt_master_cn.lean`: master_cn11 — b = 2, коэффициент (b+1) = 3;
`witness_more.lean`: X = −(2+1)·classNumber K11), — база **b = 2**
(`hord2_ed11 : orderOf (2 : ZMod 11) = 10`), дающая

    X_{T/2}(n/11) = −(n/11)·3·classNumber K11.

Именно эта форма и доказывается здесь аналитически (`master_ed11`);
коэффициент «11» из постановки соответствует b = 10 = −1 (не первообразный
корень), для него теорема X = −(b+1)·h₋ НЕ имеет места.

## Статус гипотез (когда снимутся)

* `hfac`/`hcoeff` — ζ-факторизация (W-D3): снимутся доказательством
  `AnalyticFactor.coeffIdentityK11` (W-D2; локальные a_q уже безусловны в
  analytic_coeff; не хватает мультипликативности a_n и простых степеней).
* `hglue : AnalyticL.glueGoal 11` — формула Дирихле h₋ = (√11/π)·L(1,χ₁₁)
  (W-E5, E-D-ядро): глубокая аналитическая теорема (сумма Дирихле ↔ L(1,χ)),
  НЕ выводится из E-C (E-C даёт L(1,χ) = π·h/√11 с СИМВОЛЬНЫМ classNumber;
  для отождествления конечной суммы h₋ с classNumber нужна сама формула
  Дирихле). Для p = 11 её альтернатива — численные факты h₋(11) = 1
  (`ed11_hminus11`, прямое вычисление, §0) и classNumber K11 = 1
  (`WitnessMore.K11.witness11_classNumber_one`) — здесь НЕ используются.

Правило имён: только ПОЛНЫЕ имена (без open чужих namespace).
0 sorry/axiom/admit/unsafe; rc = 0.
-/

noncomputable section

open Complex
open scoped Real

namespace AnalyticED11

-- =====================================================================
-- §0. Арифметика h₋(11) (прямое вычисление по определению; БЕЗ свидетелей;
--      НЕ используется в аналитической сборке — только документация)
-- =====================================================================

/-- Σ_{a=0}^{10} (a/11)·a = −11: прямое вычисление суммы Дирихле
(`legendreSym`-значения mod 11 считает norm_num). -/
theorem ed11_dirichletSum : XAltHminus.dirichletSum 11 = -11 := by
  norm_num [XAltHminus.dirichletSum, Finset.sum_range_succ]

/-- h₋(11) = −(dirichletSum 11)/11 = 1: прямое вычисление по определению
(ср. численный мост `XAltMasterCN.hminus11_eq_one`, здесь witness не нужен). -/
theorem ed11_hminus11 : XAltHminus.hminus 11 = 1 := by
  unfold XAltHminus.hminus
  rw [ed11_dirichletSum]
  norm_num

-- =====================================================================
-- §1. ШАГ 1 + ШАГ 2: residue ζ_K11 (безусловно) и L(1,χ₁₁) = π·h/√11 при hfac
-- =====================================================================

/-- ШАГ 2(а), БЕЗУСЛОВНО (E-C(1)/W-E1 для K11): residue ζ_K11 =
π·classNumber(K11)/√11 (подстановка r1=0, r2=1, reg=1, torsion=2, discr=−11
в `dedekindZeta_residue_def`; torsionOrder_K11/regulator_K11 доказаны в
analytic_special §2–§3; discr_K11 — в analytic_ground). -/
theorem ed11_residue :
    NumberField.dedekindZeta_residue (AnalyticGround.K11) =
      (Real.pi * (NumberField.classNumber (AnalyticGround.K11) : ℝ)) / Real.sqrt (11 : ℝ) :=
  AnalyticSpecial.dedekindZeta_residue_K11

/-- ШАГ 1: ζ_K11(s) = ζ(s)·L(s,χ₁₁) при Re s > 1 из коэффициентной леммы
`AnalyticFactor.coeffIdentityK11` (W-D2: a_n = Σ_{d|n} χ₁₁(d), n ≠ 0;
теорема analytic_factor §3 — свёртка L-рядов на Re s > 1). -/
theorem zeta_factor_ed11_of_coeffIdentity (hcoeff : AnalyticFactor.coeffIdentityK11)
    {s : ℂ} (hs : 1 < s.re) :
    NumberField.dedekindZeta (AnalyticGround.K11) s =
      riemannZeta s * DirichletCharacter.LFunction (AnalyticL.chi_p 11) s :=
  AnalyticFactor.zetaK11_factor_of_coeffIdentity hcoeff hs

/-- ШАГ 1 в форме гипотезы `hfac` (сигнатура analytic_special/analytic_merge). -/
theorem hfac_of_coeffIdentity (hcoeff : AnalyticFactor.coeffIdentityK11) :
    ∀ s : ℂ, 1 < s.re →
      NumberField.dedekindZeta (AnalyticGround.K11) s =
        riemannZeta s * DirichletCharacter.LFunction (AnalyticL.chi_p 11) s := fun s hs =>
  AnalyticFactor.zetaK11_factor_of_coeffIdentity hcoeff hs

/-- ШАГ 2(б), E-C(2)/W-E2: L(1, χ₁₁) = π·classNumber(K11)/√11 при факторизации
hfac. Доказательство (analytic_special §5): умножение пределов при s → 1⁺ —
(s−1)·ζ_K11(s) → residue (tendsto_sub_one_mul_dedekindZeta_nhdsGT), в то же
время (s−1)·ζ(s)·L(s,χ₁₁) → 1·L(1,χ₁₁) (riemannZeta_residue_one +
дифференцируемость LFunction в 1, χ₁₁ ≠ 1); residue посчитан в §1. -/
theorem ed11_specialValue
    (hfac : ∀ s : ℂ, 1 < s.re →
      NumberField.dedekindZeta (AnalyticGround.K11) s =
        riemannZeta s * DirichletCharacter.LFunction (AnalyticL.chi_p 11) s) :
    DirichletCharacter.LFunction (AnalyticL.chi_p 11) 1 =
      (((Real.pi * (NumberField.classNumber (AnalyticGround.K11) : ℝ)) /
        Real.sqrt (11 : ℝ)) : ℂ) :=
  AnalyticSpecial.specialValue_K11_of_factorization hfac

/-- ШАГ 2 в форме каркаса `AnalyticL.specialValueGoal 11 K11` (discr-гипотеза
внутри def закрывается `AnalyticGround.discr_K11`). -/
theorem ed11_specialValueGoal
    (hfac : ∀ s : ℂ, 1 < s.re →
      NumberField.dedekindZeta (AnalyticGround.K11) s =
        riemannZeta s * DirichletCharacter.LFunction (AnalyticL.chi_p 11) s) :
    AnalyticL.specialValueGoal 11 (AnalyticGround.K11) := by
  intro _hdiscr
  simpa [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast] using
    (AnalyticSpecial.specialValue_K11_of_factorization hfac)

/-- Мост ℤ↔ℂ (БЕЗУСЛОВНО, AnalyticMerge §3): (h₋(11) : ℂ) =
hminusDirichlet 11 χ₁₁ = −(1/11)·Σ_{a mod 11} χ₁₁(a)·a (p ≥ 5). -/
theorem ed11_hminus_complex_eq :
    (XAltHminus.hminus 11 : ℂ) = AnalyticL.hminusDirichlet 11 (AnalyticL.chi_p 11) :=
  AnalyticMerge.hminus_complex_eq 11 (by norm_num : 5 ≤ 11)

/-- Обратный мост форм «hres»: glueFull (h₋-форма) ⟹ glueGoal (χ-форма
`AnalyticL.glueGoal 11`, нужен `master_classNumber_analytic`). -/
theorem glueGoal_of_glueFull_ed11 (hfull : AnalyticMerge.glueFull 11) :
    AnalyticL.glueGoal 11 := by
  unfold AnalyticL.glueGoal
  calc
    AnalyticL.hminusDirichlet 11 (AnalyticL.chi_p 11) = (XAltHminus.hminus 11 : ℂ) :=
      (AnalyticMerge.hminus_complex_eq 11 (by norm_num : 5 ≤ 11)).symm
    _ = (Real.sqrt (11 : ℝ) : ℂ) / (Real.pi : ℂ) *
          DirichletCharacter.LFunction (AnalyticL.chi_p 11) 1 := hfull

/-- **ШАГ 3 (E-D, ℂ-форма)**: h₋(11) = classNumber K11 при факторизации hfac
и формуле Дирихле hglue : AnalyticL.glueGoal 11 (h₋ = (√11/π)·L(1,χ₁₁);
W-E5 — открытая цель, здесь гипотеза).
Путь: hglue → glueFull (мост §2) → подстановка L(1,χ₁₁) = π·h/√11 (ШАГ 2,
`ed11_specialValueGoal` + `discr_K11`) → полевая алгебра (√11/π)·(π·h/√11) = h
(√11 ≠ 0, π ≠ 0). -/
theorem ed11_hminus_eq_classNumber_c
    (hfac : ∀ s : ℂ, 1 < s.re →
      NumberField.dedekindZeta (AnalyticGround.K11) s =
        riemannZeta s * DirichletCharacter.LFunction (AnalyticL.chi_p 11) s)
    (hglue : AnalyticL.glueGoal 11) :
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
    ed11_specialValueGoal hfac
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

/-- **ШАГ 3 (ℤ-форма)**: h₋(11) = classNumber K11 в ℤ (каст ℂ→ℤ инъективен:
`Int.cast_injective`). -/
theorem ed11_hminus_eq_classNumber_z
    (hfac : ∀ s : ℂ, 1 < s.re →
      NumberField.dedekindZeta (AnalyticGround.K11) s =
        riemannZeta s * DirichletCharacter.LFunction (AnalyticL.chi_p 11) s)
    (hglue : AnalyticL.glueGoal 11) :
    XAltHminus.hminus 11 = (NumberField.classNumber (AnalyticGround.K11) : ℤ) := by
  apply (Int.cast_injective (α := ℂ))
  push_cast
  exact ed11_hminus_eq_classNumber_c hfac hglue

/-- E-D финал в Prop-форме `AnalyticMerge.glueFullFinal 11 K11` (шаг 2c;
discr-гипотеза внутри def). -/
theorem ed11_glueFullFinal
    (hfac : ∀ s : ℂ, 1 < s.re →
      NumberField.dedekindZeta (AnalyticGround.K11) s =
        riemannZeta s * DirichletCharacter.LFunction (AnalyticL.chi_p 11) s)
    (hglue : AnalyticL.glueGoal 11) :
    AnalyticMerge.glueFullFinal 11 (AnalyticGround.K11) := by
  intro _hdiscr
  exact ed11_hminus_eq_classNumber_c hfac hglue

/-- E-D финал в χ-форме `AnalyticL.glueGoalFinal 11 K11` (шаг 2c;
hminusDirichlet ↔ h₋ — мост §2). -/
theorem ed11_glueGoalFinal
    (hfac : ∀ s : ℂ, 1 < s.re →
      NumberField.dedekindZeta (AnalyticGround.K11) s =
        riemannZeta s * DirichletCharacter.LFunction (AnalyticL.chi_p 11) s)
    (hglue : AnalyticL.glueGoal 11) :
    AnalyticL.glueGoalFinal 11 (AnalyticGround.K11) := by
  intro _hdiscr
  calc
    AnalyticL.hminusDirichlet 11 (AnalyticL.chi_p 11) = (XAltHminus.hminus 11 : ℂ) :=
      (AnalyticMerge.hminus_complex_eq 11 (by norm_num : 5 ≤ 11)).symm
    _ = (NumberField.classNumber (AnalyticGround.K11) : ℂ) :=
          ed11_hminus_eq_classNumber_c hfac hglue

-- =====================================================================
-- §3. ШАГ 4: МАСТЕР X_{T/2}(n/11) = −(n/11)·3·classNumber K11 (b = 2)
-- =====================================================================

/-- порядок элемента в ZMod p равен N, если b^N = 1 (N ≠ 0) и b^d ≠ 1 для всех
собственных делителей d | N, d < N (копия XAltMasterCN.orderOf_zmod_eq_of_pow;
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

/-- **2 — первообразный корень по модулю 11**: 2^10 = 1 и 2^d ≠ 1 для всех
собственных делителей d | 10 (d = 1, 2, 5) ⟹ orderOf (2 : ZMod 11) = 10 = p−1
(full-reptend база b = 2 для p = 11). -/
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

/-- **Почему b = 10 НЕ годится**: 10 ≡ −1 (mod 11) имеет порядок 2 (10² = 100 ≡ 1,
10¹ ≠ 1), а xam_master требует порядок p−1 = 10. ⟹ full-reptend мастер-теорема
к паре (p, b) = (11, 10) НЕПРИМЕНИМА (и её заключение X(n/11) = −(n/11)·11·h₋
ложно — см. шапку файла). -/
lemma hord10_ed11 : orderOf (10 : ZMod 11) = 2 := by
  refine orderOf_zmod_eq_of_pow (p := 11) (b := 10) (N := 2) (by norm_num) ?_ ?_
  · decide
  · intro d hd hlt
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd (by norm_num)
    interval_cases d <;> norm_num at hd <;> decide

/-- **МАСТЕР (E-D, p = 11, b = 2)**: для 1 ≤ n < 11
    X_{T/2}(n/11) = −(n/11)·3·classNumber K11
(в ℤ-записи; K11 = AnalyticGround.K11 = ℚ(√−11)) при факторизации hfac и
формуле Дирихле hglue — полный АНАЛИТИЧЕСКИЙ путь без численных h₋/classNumber
инстансов (класс-число остаётся символом `NumberField.classNumber K11`).
Сборка: xam_master (ШАГ 1 арифметики, x_alt_master: p=11, b=2, hord2_ed11,
hp4: 11%4=3, hcop: 2 ⊥ 11, hn1, hnp) + мост h₋(11) = classNumber K11 в ℤ
(`ed11_hminus_eq_classNumber_z`, ШАГ 3) + нормализация ((2:ℤ)+1) = 3. -/
theorem master_ed11
    (hfac : ∀ s : ℂ, 1 < s.re →
      NumberField.dedekindZeta (AnalyticGround.K11) s =
        riemannZeta s * DirichletCharacter.LFunction (AnalyticL.chi_p 11) s)
    (hglue : AnalyticL.glueGoal 11) (n : ℕ) (hn1 : 1 ≤ n) (hnp : n < 11) :
    XAltNumerator.xn_X 11 2 n =
      -(legendreSym 11 (n : ℤ)) * 3 * (NumberField.classNumber (AnalyticGround.K11) : ℤ) := by
  have hX := XAltMaster.xam_master (p := 11) (b := 2) (n := n)
    (hp7 := by norm_num) (hp4 := by norm_num) (hcop := by norm_num)
    (hord := hord2_ed11) hn1 hnp
  have hbridge_z : XAltHminus.hminus 11 =
      (NumberField.classNumber (AnalyticGround.K11) : ℤ) :=
    ed11_hminus_eq_classNumber_z hfac hglue
  calc
    XAltNumerator.xn_X 11 2 n
        = -(legendreSym 11 (n : ℤ)) * (((2 : ℕ) : ℤ) + 1) * XAltHminus.hminus 11 := hX
    _ = -(legendreSym 11 (n : ℤ)) * 3 * XAltHminus.hminus 11 := by norm_num
    _ = -(legendreSym 11 (n : ℤ)) * 3 * (NumberField.classNumber (AnalyticGround.K11) : ℤ) := by
          rw [hbridge_z]

/-- **ПОЛНАЯ теорема в Prop-форме каркаса** `AnalyticMerge.glue_final 11 2 n K11`
(шаг 3 карты analytic_merge): все xam-условия p=11/b=2/n + discr K11 = −11 +
glueFull + specialValueGoal, влекущие X(n/11) = −(n/11)·(2+1)·classNumber K11.
Доказательство: intro всех гипотез → glueFull ⟹ glueGoal (мост §2) →
`AnalyticMerge.master_classNumber_analytic` (готовая сборка «последней мили»). -/
theorem glue_final_ed11
    (hfac : ∀ s : ℂ, 1 < s.re →
      NumberField.dedekindZeta (AnalyticGround.K11) s =
        riemannZeta s * DirichletCharacter.LFunction (AnalyticL.chi_p 11) s)
    (hglue : AnalyticL.glueGoal 11) (n : ℕ) (hn1 : 1 ≤ n) (hnp : n < 11) :
    AnalyticMerge.glue_final 11 2 n (AnalyticGround.K11) := by
  intro hdiscr h7 h4 hcop hord hn1' hnp' hfull hspec
  have hglue' : AnalyticL.glueGoal 11 := glueGoal_of_glueFull_ed11 hfull
  exact AnalyticMerge.master_classNumber_analytic (p := 11) (b := 2) (n := n)
    (K := AnalyticGround.K11) h7 h4 hcop hord hn1' hnp' hdiscr hglue' hspec

-- =====================================================================
-- §4. Варианты с гипотезой коэффициентной леммы coeffIdentityK11 (W-D2)
--      вместо hfac: снимутся, когда coeffIdentityK11 будет доказана
-- =====================================================================

/-- ШАГ 2 с гипотезой coeffIdentityK11 (W-D2) вместо hfac. -/
theorem ed11_specialValue_of_coeffIdentity (hcoeff : AnalyticFactor.coeffIdentityK11) :
    DirichletCharacter.LFunction (AnalyticL.chi_p 11) 1 =
      (((Real.pi * (NumberField.classNumber (AnalyticGround.K11) : ℝ)) /
        Real.sqrt (11 : ℝ)) : ℂ) :=
  ed11_specialValue (hfac_of_coeffIdentity hcoeff)

/-- ШАГ 3 (ℂ) с гипотезой coeffIdentityK11. -/
theorem ed11_hminus_eq_classNumber_c_of_coeffIdentity
    (hcoeff : AnalyticFactor.coeffIdentityK11) (hglue : AnalyticL.glueGoal 11) :
    (XAltHminus.hminus 11 : ℂ) = (NumberField.classNumber (AnalyticGround.K11) : ℂ) :=
  ed11_hminus_eq_classNumber_c (hfac_of_coeffIdentity hcoeff) hglue

/-- ШАГ 3 (ℤ) с гипотезой coeffIdentityK11. -/
theorem ed11_hminus_eq_classNumber_z_of_coeffIdentity
    (hcoeff : AnalyticFactor.coeffIdentityK11) (hglue : AnalyticL.glueGoal 11) :
    XAltHminus.hminus 11 = (NumberField.classNumber (AnalyticGround.K11) : ℤ) :=
  ed11_hminus_eq_classNumber_z (hfac_of_coeffIdentity hcoeff) hglue

/-- ШАГ 4 (МАСТЕР) с гипотезой coeffIdentityK11. -/
theorem master_ed11_of_coeffIdentity
    (hcoeff : AnalyticFactor.coeffIdentityK11) (hglue : AnalyticL.glueGoal 11)
    (n : ℕ) (hn1 : 1 ≤ n) (hnp : n < 11) :
    XAltNumerator.xn_X 11 2 n =
      -(legendreSym 11 (n : ℤ)) * 3 * (NumberField.classNumber (AnalyticGround.K11) : ℤ) :=
  master_ed11 (hfac_of_coeffIdentity hcoeff) hglue n hn1 hnp

/-- Полная Prop-форма с гипотезой coeffIdentityK11. -/
theorem glue_final_ed11_of_coeffIdentity
    (hcoeff : AnalyticFactor.coeffIdentityK11) (hglue : AnalyticL.glueGoal 11)
    (n : ℕ) (hn1 : 1 ≤ n) (hnp : n < 11) :
    AnalyticMerge.glue_final 11 2 n (AnalyticGround.K11) :=
  glue_final_ed11 (hfac_of_coeffIdentity hcoeff) hglue n hn1 hnp

/-!
# ИТОГ (5): что собрано и что осталось

Собрано (rc=0, 0 sorry/axiom; БЕЗ численных h₋-инстансов и БЕЗ численного
classNumber K11 = 1 — класс-число остаётся символом):

* БЕЗУСЛОВНО:  ed11_residue (residue ζ_K11 = π·h(K11)/√11), ed11_dirichletSum
  (Σχ(a)a = −11), ed11_hminus11 (h₋(11) = 1 — прямое вычисление), мост
  ed11_hminus_complex_eq, hord2_ed11 (2 — первообразный корень mod 11),
  hord10_ed11 (10 — НЕ первообразный корень: порядок 2).
* modulo hfac (ζ-факторизация, W-D3; из coeffIdentityK11 — W-D2):
  ed11_specialValue, ed11_specialValueGoal (L(1,χ₁₁) = π·h/√11).
* modulo hfac + hglue (формула Дирихле h₋ = (√11/π)·L(1,χ₁₁), W-E5):
  ed11_hminus_eq_classNumber_c/_z (h₋(11) = classNumber K11), ed11_glueFullFinal,
  ed11_glueGoalFinal, master_ed11 (X(n/11) = −(n/11)·3·classNumber K11, b = 2),
  glue_final_ed11 (полная Prop-форма) + все _of_coeffIdentity-варианты.

Осталось (внешние зоны):
  1. W-D2/W-D3: доказать `AnalyticFactor.coeffIdentityK11` (a_n = Σ_{d|n}χ₁₁(d);
     локальные a_2..a_11 уже безусловны в analytic_coeff.lean) ⟹ снять hcoeff/hfac.
  2. W-E5: доказать `AnalyticL.glueGoal 11` (формула Дирихле: конечная сумма
     Дирихле ↔ L(1,χ₁₁); аналог для p=23 закрыт численно в analytic_glue23)
     ⟹ снять hglue. Тогда master_ed11 становится БЕЗУСЛОВНЫМ аналитическим
     доказательством X_{T/2}(n/11) = −(n/11)·3·classNumber K11 (значение
     classNumber K11 = 1 — отдельный вопрос, в witness_more уже есть).
-/

end AnalyticED11
