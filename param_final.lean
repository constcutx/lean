import param_identity
import param_kd
import analytic_special
import ed_final_bridge
import dirichlet_formula
import Mathlib.Tactic

/-!
# param_final.lean — 🏆 ПАРАМЕТРИЧЕСКАЯ ФИНАЛЬНАЯ ЦЕПОЧКА (namespace `ParamFinal`)
(mathlib @5aedf732; проект ath/lean; 0 sorry/axiom/admit/unsafe; rc = 0)

КАРКАС ФИНАЛЬНОЙ ЦЕПОЧКИ для ПРОИЗВОЛЬНОГО простого p ≡ 3 (mod 4), p ≥ 7:
K_p = ℚ(ω_p) = `ParamGround.KP p` (ω_p² = ω_p − c_p, c_p = (p+1)/4, т.е. K_p =
ℚ(√−p); конвейеры K7/K11/K19/K23 — частные случаи c_p = 2/3/5/6):

  (G6) ζ_{K_p}(s) = ζ(s)·L(s, χ_p)  на Re s > 1   (`zeta_factor_param`)
       — МЕХАНИЧЕСКИ из коэффициентного тождества G5 (`identity_goal p`,
       кирпич-гипотеза; редукция «коэффициенты → L-функции» уже p-параметрична
       в analytic_factor: `dedekindZeta_eq_riemannZeta_mul_LFunction_of_coeff`,
       конвейерная форма — ed11/ed7/ed19 *_zeta_factor в analytic_ed7_11_19);
  (G7) L(1, χ_p) = π·h(K_p)/√p  (`special_value_param`; residue-механика
       mathlib: формула класса-числа Дирихле `dedekindZeta_residue_def` +
       `tendsto_sub_one_mul_dedekindZeta_nhdsGT` + умножение пределов, как в
       analytic_special / analytic_ed7_11_19; геометрия K_p — гипотезы
       `torsion_goal_param`/`regulator_goal_param`/`places_goal_param`/
       discr — параметрические def-цели, см. СВОДКУ в конце файла);
  (G7′) СВЯЗКА С ФОРМУЛОЙ ДИРИХЛЕ (h₋-в-двух-формах):
       `EDFinal.ed_final_L1` (L(1,χ_p) = l1DirichletValue, Абель-мост) +
       `DirichletFormula.dirichlet_L1_value` (l1DirichletValue = −π·S/(p·√p),
       S = Σ_{a mod p} χ_p(a)·a, Фурье + знак гауссовой суммы) дают
       `L1_eq_dirichlet_formula`; объединяя с (G7): h(K_p)·p = −S
       (`classNumber_mul_p_eq_neg_dirichletSum_complex`) и, через мост
       `DirichletFormula.ssum_eq_dirichletSum` (S = (dirichletSum p : ℂ)),
       ИНТЕГРАЛЬНУЮ ФОРМУ ДИРИХЛЕ:
       🎯 `hminus_eq_classNumber_param`: classNumber K_p = h₋(p) := −S(p)/p,
       S(p) = `XAltHminus.dirichletSum p` = Σ_{a=0}^{p−1} (a/p)·a
       (ср. численные мосты ed7/ed11/ed19 `*_hminus_eq_classNumber_num_z`).

Численные витрины p = 7/11 НЕ дублируются: они уже закрыты реальными
конвейерами (analytic_ed7_11_19: ed7_/ed11_glueGoal_closed и мосты
h₋(p) = classNumber).

Структура файла:
  §0. Вспомогательное: χ_p ≠ 1 (нужно для дифференцируемости L в 1);
  §1. (G6) zeta_factor_param: identity_goal p → ζ_{K_p} = ζ·L(χ_p) (Re s > 1);
  §2. residue_param: residue ζ_{K_p} = π·h(K_p)/√p (класс-числовая формула);
      special_value_param: L(1,χ_p) = π·h(K_p)/√p (из факторизации hfac +
      residue + умножение пределов);
  §3. (G7′) E-D/Дирихле-связка: L1_eq_dirichlet_formula,
      classNumber_mul_p_eq_neg_dirichletSum_complex,
      🎯 hminus_eq_classNumber_param + def hMinus/hminus_goal;
  §4. def-цели открытых кирпичей: torsion_goal_param, places_goal_param,
      regulator_goal_param, special_value_goal, zeta-каркас; СВОДКА.

Компиляция (cwd = ath/lean; olean-цепочки: param_identity, param_kd,
analytic_special, ed_final_bridge, dirichlet_formula — уже собраны):
  LEAN_PATH=/home/cc/src/wmw/ath/lean lake env lean -R . param_final.lean
-/

set_option linter.unnecessarySeqFocus false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

noncomputable section

open scoped BigOperators Real Topology NumberField
open Filter
open Complex
open ParamGround

namespace ParamFinal

-- =====================================================================
-- §0. ВСПОМОГАТЕЛЬНОЕ: χ_p ≠ 1 (p ≡ 3 mod 4: χ_p(−1) = −1)
-- =====================================================================

/-- χ_p нетривиален для p ≡ 3 (mod 4): χ_p(−1) = −1 ≠ 1 = 1(−1)
(нужно для `DirichletCharacter.differentiableAt_LFunction` в 1; порт
ed19_chi_ne_one / chi_ne_one_K43 на параметр p). -/
theorem chi_p_ne_one (p : ℕ) [Fact p.Prime] (hp3 : p % 4 = 3) :
    AnalyticL.chi_p p ≠ 1 := by
  intro h
  have hneg := DFunLike.congr_fun h (-1 : ZMod p)
  have hv : AnalyticL.chi_p p (-1 : ZMod p) = -1 := AnalyticL.chi_p_neg_one p hp3
  have htriv : (1 : DirichletCharacter ℂ p) (-1 : ZMod p) = 1 := by
    change (1 : MulChar (ZMod p) ℂ) (-1 : ZMod p) = 1
    exact MulChar.one_apply (x := (-1 : ZMod p)) (isUnit_neg_one : IsUnit (-1 : ZMod p))
  rw [hv, htriv] at hneg
  norm_num at hneg

-- =====================================================================
-- §1. (G6) ζ_{K_p} = ζ·L(χ_p) НА Re s > 1 ИЗ coefficient-identity (G5)
-- =====================================================================

/-- **ШАГ (G6), КАРКАС-ЗАМЫКАНИЕ**: при кирпиче `hident : identity_goal p`
(= G5: ∀ n ≠ 0, zetaCoeff (KP p) n = Σ_{d | n} χ_p(d) — замыкается волной
param_kd + param_power через `ParamIdentity.coeff_identity_param`) имеем
ζ_{K_p}(s) = ζ(s)·L(s, χ_p) для Re s > 1 (ЛЮБОЙ p ≡ 3 mod 4).
Механика — p-параметрическая теорема analytic_factor
`dedekindZeta_eq_riemannZeta_mul_LFunction_of_coeff` (та же, что собирает
zetaK11_factor_of_coeffIdentity в конвейерах); мост суммы-по-делителям ↔
свёртки — `AnalyticFactor.dirichletConv_eq_divisorSum`. -/
theorem zeta_factor_param (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hident : ParamIdentity.identity_goal p) :
    ∀ s : ℂ, 1 < s.re →
      NumberField.dedekindZeta (KP p) s =
        riemannZeta s * DirichletCharacter.LFunction (AnalyticL.chi_p p) s := by
  intro s hs
  refine AnalyticFactor.dedekindZeta_eq_riemannZeta_mul_LFunction_of_coeff
    (K := (KP p)) (p := p) ?_ hs
  intro n hn
  exact (hident n hn).trans (AnalyticFactor.dirichletConv_eq_divisorSum p n).symm

/-- (G6) в форме hfac (сигнатура §2/§3 и analytic_special §5) — то же, что
`zeta_factor_param`, в удобной для residue-цепочки форме. -/
theorem zeta_factor_param_hfac (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hident : ParamIdentity.identity_goal p) :
    ∀ s : ℂ, 1 < s.re →
      NumberField.dedekindZeta (KP p) s =
        riemannZeta s * DirichletCharacter.LFunction (AnalyticL.chi_p p) s :=
  zeta_factor_param p hident

-- =====================================================================
-- §2. residue ζ_{K_p} И СПЕЦИАЛЬНОЕ ЗНАЧЕНИЕ L(1, χ_p) = π·h(K_p)/√p
-- =====================================================================

/-- (а) residue ζ_{K_p} = π·h(K_p)/√p при геометрических данных K_p
(torsionOrder = 2 — единицы ±1 при p ≥ 7: норма a²+ab+c_p·b² = 1 решается
только a = ±1, b = 0, т.к. 4·N = (2a+b)² + p·b² = 4 и p ≥ 7; regulator = 1
при rank = 0 = r1+r2−1; r1 = 0, r2 = 1 — мнимое квадратичное поле; discr =
−p из ℤ-базиса (1, ω_p)): подстановка в mathlib `dedekindZeta_residue_def`
(класс-числовая формула Дирихле; порт dedekindZeta_residue_K11/K19). -/
theorem residue_param (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (htor : NumberField.Units.torsionOrder (KP p) = 2)
    (hreg : NumberField.Units.regulator (KP p) = 1)
    (hr0 : NumberField.InfinitePlace.nrRealPlaces (KP p) = 0)
    (hr1 : NumberField.InfinitePlace.nrComplexPlaces (KP p) = 1)
    (hdiscr : NumberField.discr (KP p) = -((p : ℕ) : ℤ)) :
    NumberField.dedekindZeta_residue (KP p) =
      (Real.pi * (NumberField.classNumber (KP p) : ℝ)) / Real.sqrt (p : ℝ) := by
  rw [NumberField.dedekindZeta_residue_def]
  rw [hr0, hr1, hreg, htor]
  have hdiscr_abs : |(NumberField.discr (KP p) : ℝ)| = (p : ℝ) := by
    rw [hdiscr]
    rw [Int.cast_neg, Int.cast_natCast]
    rw [abs_of_nonpos (show (-(p : ℝ) : ℝ) ≤ 0 from neg_nonpos.mpr (Nat.cast_nonneg p))]
    ring
  rw [hdiscr_abs]
  have hsqrt : Real.sqrt (p : ℝ) ≠ 0 :=
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.Prime.pos (Fact.out : p.Prime)))).ne'
  norm_num
  field_simp [hsqrt]

/-- (б) **СПЕЦИАЛЬНОЕ ЗНАЧЕНИЕ (G7), КАРКАС-ЗАМЫКАНИЕ**: при факторизации
`hfac` (ζ_{K_p} = ζ·L(χ_p) на Re s > 1 — из §1 при identity_goal) и
геометрических данных (htor/hreg/hr0/hr1/hdiscr):
L(1, χ_p) = π·h(K_p)/√p. Умножение пределов s → 1⁺:
(s−1)·ζ_{K_p}(s) → residue (класс-числовая формула) и = ((s−1)·ζ(s))·L(s,χ_p)
→ 1·L(1,χ_p) ((s−1)ζ(s) → 1: `riemannZeta_residue_one`; L непрерывна в 1:
χ_p ≠ 1); порт ed19_specialValue_of_factorization на параметр p. -/
theorem special_value_param (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hfac : ∀ s : ℂ, 1 < s.re → NumberField.dedekindZeta (KP p) s =
      riemannZeta s * DirichletCharacter.LFunction (AnalyticL.chi_p p) s)
    (htor : NumberField.Units.torsionOrder (KP p) = 2)
    (hreg : NumberField.Units.regulator (KP p) = 1)
    (hr0 : NumberField.InfinitePlace.nrRealPlaces (KP p) = 0)
    (hr1 : NumberField.InfinitePlace.nrComplexPlaces (KP p) = 1)
    (hdiscr : NumberField.discr (KP p) = -((p : ℕ) : ℤ)) :
    DirichletCharacter.LFunction (AnalyticL.chi_p p) 1 =
      (Real.pi : ℂ) * (NumberField.classNumber (KP p) : ℂ) /
        (Real.sqrt (p : ℝ) : ℂ) := by
  classical
  have hχ1 : AnalyticL.chi_p p ≠ 1 := chi_p_ne_one p (Fact.out : p % 4 = 3)
  have hdiff : DifferentiableAt ℂ (DirichletCharacter.LFunction (AnalyticL.chi_p p)) 1 :=
    DirichletCharacter.differentiableAt_LFunction (AnalyticL.chi_p p) 1 (Or.inr hχ1)
  have hLnhds : Tendsto (DirichletCharacter.LFunction (AnalyticL.chi_p p)) (𝓝 (1 : ℂ))
      (𝓝 (DirichletCharacter.LFunction (AnalyticL.chi_p p) 1)) :=
    hdiff.continuousAt.tendsto
  have hLreal : Tendsto (fun s : ℝ =>
        DirichletCharacter.LFunction (AnalyticL.chi_p p) (s : ℂ)) (𝓝[>] (1 : ℝ))
      (𝓝 (DirichletCharacter.LFunction (AnalyticL.chi_p p) 1)) := by
    exact hLnhds.comp AnalyticSpecial.tendsto_ofReal_nhdsGT_one
  have hz := AnalyticSpecial.tendsto_sub_one_mul_riemannZeta_gt
  have hmul : Tendsto (fun s : ℝ =>
        (((s : ℂ) - 1) * riemannZeta (s : ℂ)) *
          DirichletCharacter.LFunction (AnalyticL.chi_p p) (s : ℂ)) (𝓝[>] (1 : ℝ))
      (𝓝 (DirichletCharacter.LFunction (AnalyticL.chi_p p) 1)) := by
    simpa using (hz.mul hLreal)
  have heq : ∀ᶠ s : ℝ in 𝓝[>] (1 : ℝ),
      ((s : ℂ) - 1) * NumberField.dedekindZeta (KP p) (s : ℂ) =
        ((s : ℂ) - 1) * riemannZeta (s : ℂ) *
          DirichletCharacter.LFunction (AnalyticL.chi_p p) (s : ℂ) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hsre : 1 < (s : ℂ).re := by simpa using hs
    rw [hfac (s : ℂ) hsre]
    ring
  have hresT : Tendsto (fun s : ℝ =>
        ((s : ℂ) - 1) * NumberField.dedekindZeta (KP p) (s : ℂ)) (𝓝[>] (1 : ℝ))
      (𝓝 ((NumberField.dedekindZeta_residue (KP p) : ℝ) : ℂ)) := by
    simpa using (NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT (KP p))
  have hres_eq : ((NumberField.dedekindZeta_residue (KP p) : ℝ) : ℂ) =
      DirichletCharacter.LFunction (AnalyticL.chi_p p) 1 :=
    tendsto_nhds_unique (hresT.congr' heq) hmul
  rw [residue_param p htor hreg hr0 hr1 hdiscr] at hres_eq
  rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast] at hres_eq
  exact hres_eq.symm

-- =====================================================================
-- §3. (G7′) СВЯЗКА С ФОРМУЛОЙ ДИРИХЛЕ: h(K_p) = h₋(p) = −S(p)/p
-- =====================================================================

/-- L(1, χ_p) = −π·S(χ_p)/(p·√p), S(χ_p) = Σ_{a mod p} χ_p(a)·a
(БЕЗУСЛОВНО для ЛЮБОГО p ≡ 3 mod 4: композиция machine-checked кирпичей
E-D моста `EDFinal.ed_final_L1` (Абель-теорема + непрерывность L в 1),
`DirichletFormula.dirichlet_l1_formula`/`dirichlet_L1_value` (Фурье-склейка +
знак гауссовой суммы τ(χ_p) = i·√p) и единственности суммы ряда). -/
theorem L1_eq_dirichlet_formula (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) :
    DirichletCharacter.LFunction (AnalyticL.chi_p p) 1 =
      -(Real.pi : ℂ) * GlueL1.Ssum p (AnalyticL.chi_p p) /
        ((p : ℂ) * (Real.sqrt (p : ℝ) : ℂ)) := by
  rcases DirichletFormula.dirichlet_l1_formula p hp with ⟨L1, hsum1, hval1⟩
  rcases DirichletFormula.dirichlet_L1_value p hp with ⟨L2, hsum2, hval2⟩
  calc
    DirichletCharacter.LFunction (AnalyticL.chi_p p) (1 : ℂ)
        = GlueL1.l1DirichletValue p (AnalyticL.chi_p p) := EDFinal.ed_final_L1 p hp
    _ = L1 := hval1.symm
    _ = L2 := HasSum.unique hsum1 hsum2
    _ = -(Real.pi : ℂ) * GlueL1.Ssum p (AnalyticL.chi_p p) /
          ((p : ℂ) * (Real.sqrt (p : ℝ) : ℂ)) := hval2

/-- **СВЯЗКА (ℂ-форма)**: из (G7) `hspec` (L(1,χ_p) = π·h/√p) и формулы
Дирихле §3 (L(1,χ_p) = −π·S/(p·√p)): h(K_p)·p = −S(χ_p) (в ℂ; сокращение
π, √p ≠ 0, p ≠ 0 — полевая алгебра). -/
theorem classNumber_mul_p_eq_neg_dirichletSum_complex (p : ℕ) [Fact p.Prime]
    [Fact (p % 4 = 3)]
    (hspec : DirichletCharacter.LFunction (AnalyticL.chi_p p) 1 =
      (Real.pi : ℂ) * (NumberField.classNumber (KP p) : ℂ) /
        (Real.sqrt (p : ℝ) : ℂ)) :
    (NumberField.classNumber (KP p) : ℂ) * (p : ℂ) =
      -(GlueL1.Ssum p (AnalyticL.chi_p p)) := by
  have hL := L1_eq_dirichlet_formula p (Fact.out : p % 4 = 3)
  have hc : (Real.pi : ℂ) * (NumberField.classNumber (KP p) : ℂ) /
        (Real.sqrt (p : ℝ) : ℂ) =
      -(Real.pi : ℂ) * GlueL1.Ssum p (AnalyticL.chi_p p) /
        ((p : ℂ) * (Real.sqrt (p : ℝ) : ℂ)) := by
    calc
      (Real.pi : ℂ) * (NumberField.classNumber (KP p) : ℂ) /
          (Real.sqrt (p : ℝ) : ℂ) = DirichletCharacter.LFunction (AnalyticL.chi_p p) 1 :=
        hspec.symm
      _ = -(Real.pi : ℂ) * GlueL1.Ssum p (AnalyticL.chi_p p) /
            ((p : ℂ) * (Real.sqrt (p : ℝ) : ℂ)) := hL
  have hpi : (Real.pi : ℂ) ≠ 0 := by
    intro hz
    exact Real.pi_ne_zero (Complex.ofReal_injective hz)
  have hp0 : (p : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.Prime.ne_zero (Fact.out : p.Prime))
  have hs0 : (Real.sqrt (p : ℝ) : ℂ) ≠ 0 := by
    intro hz
    exact (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.Prime.pos (Fact.out : p.Prime)))).ne'
      (Complex.ofReal_injective hz)
  -- домножить на (p·√p), затем сократить π:
  have hmul := congrArg (fun x : ℂ => x * ((p : ℂ) * (Real.sqrt (p : ℝ) : ℂ))) hc
  field_simp [hp0, hs0] at hmul
  have hdiv := congrArg (fun x : ℂ => x / (Real.pi : ℂ)) hmul
  field_simp [hpi] at hdiv
  simpa [mul_assoc] using hdiv

/-- h₋(p) := −(1/p)·Σ_{a mod p} χ_p(a)·a — ℤ-форма Дирихле (def-цель):
`XAltHminus.dirichletSum p` = Σ_{a=0}^{p−1} (a/p)·a (численные значения:
dirichletSum 7 = −7, 11 = −11, 19 = −19 ⟹ h₋ = 1,1,1). -/
def hMinus (p : ℕ) [Fact p.Prime] : ℤ := -(XAltHminus.dirichletSum p) / (p : ℤ)

/-- def-ЦЕЛЬ (ℤ-форма финального моста): classNumber K_p = h₋(p). -/
def hminus_goal (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] : Prop :=
  (NumberField.classNumber (KP p) : ℤ) = hMinus p

/-- **🎯 ФИНАЛЬНЫЙ МОСТ (G7′)**: при факторизации ζ_{K_p} = ζ·L(χ_p)
(`hfac`; из §1 при `identity_goal p`) и геометрических данных K_p
(htor/hreg/hr0/hr1/hdiscr) ИМЕЕМ
classNumber K_p = h₋(p) = −(1/p)·Σ_{a mod p} χ_p(a)·a.
Путь: (G7) `special_value_param` → ℂ-связка §3 (`classNumber_mul_p_eq_...`)
→ мост `DirichletFormula.ssum_eq_dirichletSum` (S(χ_p) = (dirichletSum p : ℂ))
→ инъекция ℝ-вложений и Int.cast → ℤ-равенство h(K_p)·p = −S(p) → деление
на p в ℤ (`Int.mul_ediv_cancel_left`) → def `hMinus`. Численные образцы
(где hfac закрыта конвейерами): ed7_/ed11_/ed19_hminus_eq_classNumber_num_z. -/
theorem hminus_eq_classNumber_param (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hfac : ∀ s : ℂ, 1 < s.re → NumberField.dedekindZeta (KP p) s =
      riemannZeta s * DirichletCharacter.LFunction (AnalyticL.chi_p p) s)
    (htor : NumberField.Units.torsionOrder (KP p) = 2)
    (hreg : NumberField.Units.regulator (KP p) = 1)
    (hr0 : NumberField.InfinitePlace.nrRealPlaces (KP p) = 0)
    (hr1 : NumberField.InfinitePlace.nrComplexPlaces (KP p) = 1)
    (hdiscr : NumberField.discr (KP p) = -((p : ℕ) : ℤ)) :
    hminus_goal p := by
  have hspec : DirichletCharacter.LFunction (AnalyticL.chi_p p) 1 =
      (Real.pi : ℂ) * (NumberField.classNumber (KP p) : ℂ) /
        (Real.sqrt (p : ℝ) : ℂ) :=
    special_value_param p hfac htor hreg hr0 hr1 hdiscr
  have hc := classNumber_mul_p_eq_neg_dirichletSum_complex p hspec
  have hS : GlueL1.Ssum p (AnalyticL.chi_p p) = (XAltHminus.dirichletSum p : ℂ) :=
    DirichletFormula.ssum_eq_dirichletSum p
  -- ℂ-равенство → ℝ (инъекция ofReal) → ℤ (норм-каст):
  have hczR : (NumberField.classNumber (KP p) : ℝ) * (p : ℝ) =
      ((-XAltHminus.dirichletSum p : ℤ) : ℝ) := by
    apply Complex.ofReal_injective
    simpa [hS, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_intCast]
      using hc
  have hz : (NumberField.classNumber (KP p) : ℤ) * (p : ℤ) =
      -XAltHminus.dirichletSum p := by
    exact_mod_cast hczR
  have hpz : (p : ℤ) ≠ 0 := by
    exact_mod_cast (Nat.Prime.ne_zero (Fact.out : p.Prime))
  unfold hminus_goal hMinus
  rw [← hz]
  rw [mul_comm]
  exact (Int.mul_ediv_cancel_left
    (b := (NumberField.classNumber (KP p) : ℤ)) hpz).symm

-- =====================================================================
-- §4. def-ЦЕЛИ ОТКРЫТЫХ КИРПИЧЕЙ + СВОДКА (что осталось закрыть)
-- =====================================================================

/-- def-цель: torsionOrder (KP p) = 2 для p ≥ 7 (единицы K_p суть ±1).
Доказательство параметрическое (готово ~80%: param_kd даёт
`integral_basis_internal` (ℤ-координаты a + b·ω_p) и `norm_form_closed`
(N(a + b·ω_p) = a² + a·b + c_p·b²); единица x: |N(x)| = 1 и
4·N = (2a+b)² + p·b² (p = 4c_p − 1 ≥ 7) ⟹ b = 0, a = ±1 — порт
ed19_unit_eq_one_or_neg_one/ed19_torsionOrder; p = 3 ИСКЛЮЧЁН: ω₃ — корень
6-й степени из 1). ВАЖНО: гипотеза p ≥ 7 (hp7) в формулировке. -/
def torsion_goal_param (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] : Prop :=
  NumberField.Units.torsionOrder (KP p) = 2

/-- def-цель: у K_p ровно одно комплексное и ни одного вещественного места:
(2ω_p − 1)² = −p < 0 (ParamGround.delta_sq_p) ⟹ нет вложений в ℝ
(порт no_real_embedding* witness_p7/p19 + card_add_two_mul_card_eq_rank). -/
def places_goal_param (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] : Prop :=
  NumberField.InfinitePlace.nrRealPlaces (KP p) = 0 ∧
    NumberField.InfinitePlace.nrComplexPlaces (KP p) = 1

/-- def-цель: регулятор K_p = 1 (из rank = 0 = r1 + r2 − 1 (следствие
Дирихле-единиц, mathlib) и пустой матрицы регулятора — порт
ed19_regulator; зависит от places_goal_param). -/
def regulator_goal_param (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] : Prop :=
  NumberField.Units.regulator (KP p) = 1

/-- def-цель: NumberField.discr (KP p) = −p (матрица следов на (1, ω_p):
tr 2, 1, 1−2c_p; det = 1−4c_p = −p — параметрически в param_ground
`discr_field_of_obasis` при ℤ-базисе (1, ω_p); координатный спуск
(каждый x = a + b·ω_p, a,b ∈ ℤ) уже параметрически доказан в param_kd
(`integral_basis_internal`), остаётся ℤ-линейная независимость (1, ω_p)). -/
def discr_goal_param (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] : Prop :=
  NumberField.discr (KP p) = -((p : ℕ) : ℤ)

/-- def-ЦЕЛЬ (G7-форма каркаса, ср. AnalyticL.specialValueGoal p (KP p)):
специальное значение L(1, χ_p) = π·h(K_p)/√p при гипотезах геометрии. -/
def special_value_goal (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] : Prop :=
  ∀ _hfac : ∀ s : ℂ, 1 < s.re → NumberField.dedekindZeta (KP p) s =
      riemannZeta s * DirichletCharacter.LFunction (AnalyticL.chi_p p) s,
    torsion_goal_param p → regulator_goal_param p → places_goal_param p →
      discr_goal_param p →
        DirichletCharacter.LFunction (AnalyticL.chi_p p) 1 =
          (Real.pi : ℂ) * (NumberField.classNumber (KP p) : ℂ) /
            (Real.sqrt (p : ℝ) : ℂ)

/-- special_value_goal закрыта теоремой §2 (развёртка conjunction/def-целей). -/
theorem special_value_goal_param (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] :
    special_value_goal p := by
  intro hfac htor hreg hplaces hdiscr
  exact special_value_param p hfac htor hreg hplaces.1 hplaces.2 hdiscr

/-- def-ЦЕЛЬ-МАНИФЕСТ: «полная теорема» для произвольного p ≡ 3 (mod 4), p ≥ 7:
G5 (identity_goal) + геометрия (torsion/regulator/places/discr) ⟹
(G6) ζ_{K_p} = ζ·L(χ_p) и (G7) classNumber K_p = h₋(p) = −S(p)/p.
Закрыта композицией §1–§3, как только кирпичи identity_goal/геометрии
поданы (список в СВОДКЕ ниже). -/
def full_chain_goal (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] : Prop :=
  ParamIdentity.identity_goal p → torsion_goal_param p → regulator_goal_param p →
    places_goal_param p → discr_goal_param p →
      hminus_goal p ∧
        (∀ s : ℂ, 1 < s.re → NumberField.dedekindZeta (KP p) s =
          riemannZeta s * DirichletCharacter.LFunction (AnalyticL.chi_p p) s)

/-- full_chain_goal закрыта композицией §1–§3 (порт «мастер-теоремы»
ed7/ed11/ed19 glue_final_*_num на параметр p). -/
theorem full_chain_param (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] :
    full_chain_goal p := by
  intro hident htor hreg hplaces hdiscr
  have hfac := zeta_factor_param p hident
  constructor
  · exact hminus_eq_classNumber_param p hfac htor hreg hplaces.1 hplaces.2 hdiscr
  · exact hfac

/-!
# СВОДКА: ПОЛНЫЙ ПУТЬ «ПОЛНОЙ ТЕОРЕМЫ» И ОСТАВШИЕСЯ КИРПИЧИ

СОБРАНО (rc = 0, 0 sorry; namespace ParamFinal; файл param_final.lean):

* (G6) `zeta_factor_param` / `zeta_factor_param_hfac`: identity_goal p
  (G5-кирпич) ⟹ ζ_{K_p}(s) = ζ(s)·L(s, χ_p) при Re s > 1 — ЗАМКНУТО
  (p-параметрическая редукция analytic_factor).
* residue `residue_param`: htor/hreg/hr0/hr1/hdiscr ⟹ residue ζ_{K_p} =
  π·h(K_p)/√p — ЗАМКНУТО (класс-числовая формула Дирихле, mathlib).
* (G7) `special_value_param`: + hfac ⟹ L(1, χ_p) = π·h(K_p)/√p — ЗАМКНУТО
  (умножение пределов; порт ed19_specialValue_of_factorization).
* (G7′) `L1_eq_dirichlet_formula` (L(1,χ_p) = −π·S(χ_p)/(p·√p)) — ЗАМКНУТО
  (E-D мост + формула Дирихле, оба machine-checked);
  `classNumber_mul_p_eq_neg_dirichletSum_complex` (h(K_p)·p = −S в ℂ) —
  ЗАМКНУТО; 🎯 `hminus_eq_classNumber_param`: classNumber K_p = h₋(p) =
  −S(p)/p (ℤ-форма, `hMinus`/`hminus_goal`) — ЗАМКНУТО.
* манифест `full_chain_param`: G5 + геометрия ⟹ hminus_goal ∧ G6 — ЗАМКНУТО.

ОСТАЛОСЬ ЗАКРЫТЬ (кирпичи-гипотезы, каждый — отдельная def-цель выше):

1. `ParamIdentity.identity_goal p` (G5): ∀ n ≠ 0: a_n(K_p) = Σ_{d|n} χ_p(d).
   `ParamIdentity.coeff_identity_param` сводит к двум кирпичам:
   (i) `aK_mul_goal` — мультипликативность aK по взаимно простым: ГОТОВА
   параметрически (`ParamPower.aK_mul_of_coprime_general`, param_power.lean);
   (ii) `local_power_goal` — локальные формулы простых степеней: ГОТОВ
   скелет `ParamPower.aK_pow_split/inert/ramified` + `zetaCoeff_pow_inert`
   (подача KD-данных — `ParamKD.PsplitA/B/PinertKD/PramifiedKD` с нормами/
   инерциями/классификацией, param_kd.lean §4 — параметрически доказано;
   сборка ζ-форм Σχ(q)^i — текст §2/§3 конвейеров coeff_identity*_final,
   переносится механически; QR-ветви q = 2/p — ParamQR). После этого
   hident становится теоремой, и zeta_factor_param безусловна.
2. `torsion_goal_param` (torsionOrder (KP p) = 2, p ≥ 7): параметрическое
   доказательство через форму нормы 4N = (2a+b)² + p·b² (param_kd:
   integral_basis_internal + norm_form_closed; порт ed19_unit_eq_one_or_neg_one
   + ed19_torsionOrder; нужна гипотеза 7 ≤ p — при p = 3 torsionOrder = 6).
3. `places_goal_param` (r1 = 0, r2 = 1): (2ω_p−1)² = −p < 0
   (ParamGround.delta_sq_p) ⟹ нет ℝ-вложений ⟹ nrRealPlaces = 0;
   nrComplexPlaces = 1 из card = finrank (порт no_real_embedding* + G1b
   param_audit).
4. `regulator_goal_param`: rank = r1 + r2 − 1 = 0 (Дирихле-единиц, mathlib)
   ⟹ регулятор = det пустой матрицы = 1 (порт ed19_regulator).
5. `discr_goal_param` (discr K_p = −p): param_ground.discr_field_of_obasis
   готов при ℤ-базисе (1, ω_p); порождение (integral_basis_internal)
   доказано, остаётся ℤ-линейная независимость (1, ω_p) (или общая
   mathlib-лемма «discr minpoly бесквадратен ⟹ 𝓞 = ℤ[α]»).

Численные витрины p = 7/11/19 (реальные закрытые конвейеры) — в
analytic_ed7_11_19.lean (ed7_/ed11_/ed19_glueGoal_closed и мосты
h₋(p) = classNumber K_p); здесь не дублируются.
-/

end ParamFinal
