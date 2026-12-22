import glue_l1_assembly
import hl1_convergence
import fourier_bridge
import gauss_sums_probe
import gauss_sign_theta2
import x_alt_hminus
import Mathlib.Tactic.NormNum.LegendreSymbol

/-!
# dirichlet_formula.lean — 🏆 ФИНАЛЬНАЯ СБОРКА: L(1,χ_p) = −(π/(p·√p))·Σ_{a=1}^{p−1} χ_p(a)·a
(namespace `DirichletFormula`; 0 sorry/axiom/admit/unsafe; rc = 0)

Все «кирпичи» закрыты; здесь — аккуратная склейка мостов:

* **мост τ-форм** `gaussTau_eq_tau` — `GlueL1.gaussTau p (chi_p p)` (сумма Дирихле-формы
  Σ_a χ(a)·ζ^a, ζ = e^{2πi/p}) равна `GaussSums.tau p` (mathlib-форма
  `gaussSum (chi_p p) stdAddChar`); поточечно: ζ^{a.val} = e^{2πi·a.val/p}
  (`gaussTau_zmod_exp` из `FourierBridge.zeta_pow_exp` + `GaussSums.tau_eq_sum_exp`);
* **знак** `h_tau_closed` — из теоремы Гаусса 1801 `GaussSignTheta2.signGoal_threeModFour`
  (= `GaussSums.signGoal_threeModFour`: τ(χ_p) = i·√p при p ≡ 3 (mod 4)) через мост:
  ровно гипотеза `h_tau` каркаса `GlueL1.glue_l1_formula_chi_p`;
* 🏆 **`dirichlet_l1_formula`** — подстановка `h_tau_closed` в
  `FourierBridge.glue_formula_closed` (h_fourier закрыт `FourierBridge.h_fourier_proved`,
  сходимость hL1 автоматическая — `HL1.hL1_hasSum_chi_p`, признак Дирихле):
  ряд Σ_{k≥0} χ_p(k+1)/(k+1) сходится (условно, `SummationFilter.conditional ℕ`) и его
  сумма = `GlueL1.l1DirichletValue p (chi_p p)` = −π·S(χ_p)/(p·√p);
* **развёрнутая витрина** `dirichlet_L1_value` — та же теорема со значением, записанным
  через `GlueL1.Ssum p (chi_p p)` и `√p` явно;
* **численная витрина p = 7** (по желанию): `ssum_7` (S(χ₇) = Σ a·χ₇(a) = −7 через
  norm_num-Лежандра, мост `ssum_eq_dirichletSum` с `XAltHminus.dirichletSum`),
  `dirichlet_7` (l1DirichletValue 7 (chi_p 7) = π/√7) и `dirichlet_7_hasSum`
  (сумма L(1,χ₇) = π/√7).

Компиляция (cwd = ath/lean):
  LEAN_PATH=ath/lean /home/cc/.elan/bin/lake env lean -R . dirichlet_formula.lean
-/

noncomputable section

open scoped BigOperators Real
open Complex

namespace DirichletFormula

-- =====================================================================
-- §1. МОСТ τ-форм: GlueL1.gaussTau = GaussSums.tau (терм-лемма + сборка)
-- =====================================================================

/-- Терм-мост: ζ_p^{a.val} = e^{2πi·a.val/p} (ζ_p = e^{2πi/p}: раскрытие показательной
формы + коммутативность кольца ℂ). -/
lemma gaussTau_zmod_exp (p : ℕ) [Fact p.Prime] (a : ZMod p) :
    GlueL1.zeta p ^ a.val =
      Complex.exp (2 * Real.pi * Complex.I * (a.val : ℂ) / (p : ℂ)) := by
  have hpow := FourierBridge.zeta_pow_exp p a.val
  rw [hpow]
  congr 1
  field_simp [show (p : ℂ) ≠ 0 by
    exact_mod_cast (Nat.Prime.ne_zero (Fact.out : p.Prime))]

/-- **МОСТ**: `GlueL1.gaussTau p (chi_p p)` (сумма Σ_a χ(a)·ζ^{a.val}) совпадает с
`GaussSums.tau p` (математическая форма `gaussSum (chi_p p) stdAddChar`). -/
theorem gaussTau_eq_tau (p : ℕ) [Fact p.Prime] :
    GlueL1.gaussTau p (AnalyticL.chi_p p) = GaussSums.tau p := by
  classical
  rw [GaussSums.tau_eq_sum_exp]
  unfold GlueL1.gaussTau
  apply Finset.sum_congr rfl
  intro a _
  rw [gaussTau_zmod_exp p a]

-- =====================================================================
-- §2. ЗНАК: h_tau_closed — ровно гипотеза h_tau каркаса GlueL1
-- =====================================================================

/-- **Знак для каркаса**: τ(χ_p) = GlueL1.gaussTau p (chi_p p) = i·√p при p ≡ 3 (mod 4).
Цепочка: теорема Гаусса 1801 `GaussSignTheta2.signGoal_threeModFour`
(= `GaussSums.signGoal_threeModFour`: `GaussSums.tau p = i·√p`) + мост `gaussTau_eq_tau`. -/
theorem h_tau_closed (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) :
    GlueL1.gaussTau p (AnalyticL.chi_p p) =
      Complex.I * (Real.sqrt (p : ℝ) : ℂ) := by
  have htau := GaussSignTheta2.signGoal_threeModFour p hp
  rw [gaussTau_eq_tau p]
  simpa [GaussSums.signGoal_threeModFour] using htau

-- =====================================================================
-- §3. 🏆 ГЛАВНАЯ ТЕОРЕМА: L(1,χ_p) = −(π/(p·√p))·S(χ_p), S = Σ_a χ(a)·a
-- =====================================================================

/-- **🏆 ФОРМУЛА ДИРИХЛЕ (χ-форма, конечная)**: для p ≡ 3 (mod 4) ряд
`Σ_{k≥0} χ_p(k+1)/(k+1)` сходится (условно — классические частичные суммы) и его сумма
равна `GlueL1.l1DirichletValue p (chi_p p) = −(π/(p·√p))·Σ_{a mod p} χ_p(a)·a`.

Доказательство: `FourierBridge.glue_formula_closed` (каркас закрыт кирпичами
h_fourier = `FourierBridge.h_fourier_proved`, сходимость по Дирихле автоматически),
знак — `h_tau_closed` из §2. -/
theorem dirichlet_l1_formula (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) :
    ∃ L1 : ℂ, HasSum (fun k : ℕ => GlueL1.l1Term p (AnalyticL.chi_p p) k) L1
        (SummationFilter.conditional ℕ) ∧
      L1 = GlueL1.l1DirichletValue p (AnalyticL.chi_p p) :=
  FourierBridge.glue_formula_closed p hp (h_tau_closed p hp)

-- =====================================================================
-- §4. РАЗВЁРНУТАЯ ВИТРИНА (l1DirichletValue через Ssum и √p в явном виде)
-- =====================================================================

/-- **Формула Дирихле, развёрнутая**: сумма ряда L(1,χ_p) (существующая по
`dirichlet_l1_formula`) равна `−(π·S)/(p·√p)` с `S = GlueL1.Ssum p (chi_p p) =
Σ_{a mod p} χ_p(a)·a` — та же теорема, со значением, записанным вручную через
`Ssum` и `Real.sqrt (p : ℝ)` (в ℂ). -/
theorem dirichlet_L1_value (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) :
    ∃ L1 : ℂ, HasSum (fun k : ℕ => GlueL1.l1Term p (AnalyticL.chi_p p) k) L1
        (SummationFilter.conditional ℕ) ∧
      L1 = -(Real.pi : ℂ) * GlueL1.Ssum p (AnalyticL.chi_p p) /
        ((p : ℂ) * (Real.sqrt (p : ℝ) : ℂ)) := by
  rcases dirichlet_l1_formula p hp with ⟨L1, hsum, hval⟩
  refine ⟨L1, hsum, ?_⟩
  simpa [GlueL1.l1DirichletValue] using hval

-- =====================================================================
-- §5. ЧИСЛЕННАЯ ВИТРИНА p = 7: S(χ₇) = −7, L(1,χ₇)-сумма = π/√7
-- =====================================================================

instance prime7 : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Мост Ssum ↔ dirichletSum (ℤ-форма Лежандра): Σ_{x mod p} χ_p(x)·x = ↑S(p)
(копия моста GlueProbe §3; здесь с лёгкими импортами: x_alt_hminus + norm_num-Лежандр). -/
theorem ssum_eq_dirichletSum (p : ℕ) [Fact p.Prime] :
    GlueL1.Ssum p (AnalyticL.chi_p p) = (XAltHminus.dirichletSum p : ℂ) := by
  classical
  unfold GlueL1.Ssum
  calc
    (∑ x : ZMod p, AnalyticL.chi_p p x * (x.val : ℂ))
        = ∑ a ∈ Finset.range p, AnalyticL.chi_p p (a : ZMod p) *
            (((a : ℕ) : ZMod p).val : ℂ) := by
            exact (XAltHminus.a1_sum_range_zmod (p := p)
              (G := fun x : ZMod p => AnalyticL.chi_p p x * (x.val : ℂ))).symm
    _ = ∑ a ∈ Finset.range p, ((legendreSym p (a : ℤ) : ℤ) : ℂ) * ((a : ℤ) : ℂ) := by
            apply Finset.sum_congr rfl
            intro a ha
            have hap : a < p := Finset.mem_range.mp ha
            have hval : (a : ZMod p).val = a := ZMod.val_natCast_of_lt hap
            simp [legendreSym, hval, Int.cast_natCast]
    _ = (XAltHminus.dirichletSum p : ℂ) := by
            unfold XAltHminus.dirichletSum
            simp

/-- p = 7: S(7) = Σ_{a=0}^{6} (a/7)·a = −7 (norm_num по символу Лежандра; значения
(a/7), a = 1..6: 1,1,−1,1,−1,−1). -/
theorem dirichletSum_7 : XAltHminus.dirichletSum 7 = -7 := by
  norm_num [XAltHminus.dirichletSum, Finset.sum_range_succ]

/-- p = 7: Σ_{a mod 7} χ₇(a)·a = −7 (мост `ssum_eq_dirichletSum` + `dirichletSum_7`). -/
theorem ssum_7 : GlueL1.Ssum 7 (AnalyticL.chi_p 7) = (-7 : ℂ) := by
  rw [ssum_eq_dirichletSum 7]
  norm_num [dirichletSum_7]

/-- p = 7: значение формулы Дирихле = π/√7 (−π·S/(7·√7) при S = −7). -/
theorem dirichlet_7 : GlueL1.l1DirichletValue 7 (AnalyticL.chi_p 7) =
    ((Real.pi : ℂ) / (Real.sqrt (7 : ℝ) : ℂ)) := by
  unfold GlueL1.l1DirichletValue
  rw [ssum_7]
  have hs : (Real.sqrt (7 : ℝ) : ℂ) ≠ 0 := by
    intro h
    exact (Real.sqrt_pos.mpr (by norm_num : 0 < (7 : ℝ))).ne' (Complex.ofReal_injective h)
  have h7 : (7 : ℂ) ≠ 0 := by norm_num
  field_simp [hs, h7]
  ring

/-- p = 7, витрина в форме ряда: ряд `Σ_{k≥0} χ₇(k+1)/(k+1)` сходится и его сумма
равна π/√7 (подстановка `dirichlet_7` в `dirichlet_l1_formula` при p = 7). -/
theorem dirichlet_7_hasSum :
    ∃ L1 : ℂ, HasSum (fun k : ℕ => GlueL1.l1Term 7 (AnalyticL.chi_p 7) k) L1
        (SummationFilter.conditional ℕ) ∧
      L1 = ((Real.pi : ℂ) / (Real.sqrt (7 : ℝ) : ℂ)) := by
  rcases dirichlet_l1_formula 7 (by norm_num : 7 % 4 = 3) with ⟨L1, hsum, hval⟩
  refine ⟨L1, hsum, ?_⟩
  rw [hval]
  exact dirichlet_7

-- =====================================================================
-- §6. #check-протокол (сигнатуры, на которых стоит сборка)
-- =====================================================================

#check GlueL1.glue_l1_formula_chi_p
#check HL1.l1_formula_closed
#check FourierBridge.glue_formula_closed
#check FourierBridge.h_fourier_proved
#check HL1.hL1_hasSum_chi_p
#check GaussSignTheta2.signGoal_threeModFour
#check GaussSums.signGoal_threeModFour
#check GaussSums.tau_eq_sum_exp
#check DirichletFormula.gaussTau_eq_tau
#check DirichletFormula.h_tau_closed
#check DirichletFormula.dirichlet_l1_formula
#check DirichletFormula.dirichlet_L1_value
#check DirichletFormula.ssum_7
#check DirichletFormula.dirichlet_7
#check DirichletFormula.dirichlet_7_hasSum

end DirichletFormula
