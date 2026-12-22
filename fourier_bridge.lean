import fourier_series
import hl1_convergence

/-!
# fourier_bridge.lean — h_fourier-МОСТ: fourier_series.lean ⇒ каркас GlueL1
(namespace `FourierBridge`; 0 sorry/axiom/admit/unsafe; rc = 0)

Закрывает гипотезу-«кирпич» **h_fourier** каркаса `glue_l1_assembly.lean`
(`GlueL1.glue_l1_formula_chi_p`, `HL1.l1_formula_closed`) доказанной теоремой
`FourierSeries.tendsto_sum_zpow_div_neg_log` (Tendsto-форма частичных сумм):

  `Σ_{n<N} e^{ix(n+1)}/(n+1) → −log(1 − e^{ix})` при `x ∈ (0, 2π)`.

Для `a ∈ [1, p)` кладём `x = 2·(π·a/p) ∈ (0, 2π)` и получаем:

* **терм-мост** `fourierTerm_eq_exp`: `ζ_p^{a(k+1)}/(k+1) = (e^{ix})^{k+1}/(k+1)`
  (ζ_p = e^{2πi/p}; сравнение аргументов экспонент — кольцевая арифметика:
  `Complex.exp_nat_mul`, `Complex.ofReal_*`, `Nat.cast_mul`, `ring`);
* **предел-мост** `fourierLimit_eq_neg_log`: `fourierLimit p a = −log(1−e^{ix})`
  (главная ветвь: внутри `FourierSeries.log_one_sub_exp_mul_I`; здесь — каноническая
  форма `fourierLimit_form` и переписывание `I`-коэффициентов через re/im);
* **HasSum-переформулировка** (механика hl1_convergence): `HasSum`-def разворачивается
  в `Tendsto` по `(SummationFilter.conditional ℕ).filter`, который равен
  `atTop.map Finset.range` (`SummationFilter.conditional_filter_eq_map_range`),
  затем `Filter.tendsto_map'_iff` возвращает Tendsto частичных сумм `Σ_{k<N}`.

Результаты:

* `h_fourier_proved` — ровно гипотеза h_fourier каркаса:
  `HasSum (fun k => GlueL1.fourierTerm p a k) (GlueL1.fourierLimit p a)
    (SummationFilter.conditional ℕ)` для `1 ≤ a < p`;
* `glue_formula_closed` — закрытие каркаса: из `h_tau` (знак гауссовой суммы) следует
  `∃ L1, HasSum (Σ χ_p(k+1)/(k+1)) L1 ∧ L1 = l1DirichletValue p χ_p`
  (подстановка `h_fourier_proved` в `HL1.l1_formula_closed`; сходимость ряда L1 —
  автоматически по Дирихле).

Сборка (cwd = ath/lean):
  /home/cc/.elan/bin/lake env lean fourier_bridge.lean
-/

noncomputable section

open Filter Finset ComplexConjugate
open scoped Topology BigOperators Real

namespace FourierBridge

/-! ## §1. Терм-мост: ζ_p^m как exp, fourierTerm как exp(x·I)^(k+1)/(k+1) -/

/-- `ζ_p^m = exp(m·2πi/p)`: показательная форма ζ-степеней (m : ℕ). -/
lemma zeta_pow_exp (p : ℕ) [Fact p.Prime] (m : ℕ) :
    GlueL1.zeta p ^ m =
      Complex.exp (((m : ℕ) : ℂ) * ((2 : ℂ) * (Real.pi : ℂ) * Complex.I) / (p : ℂ)) := by
  unfold GlueL1.zeta
  rw [← Complex.exp_nat_mul]
  congr 1
  ring

/-- Терм-мост: `fourierTerm p a k = e^{ix(k+1)}/(k+1)`, если `(x : ℂ) = 2πa/p`. -/
lemma fourierTerm_eq_exp (p : ℕ) [Fact p.Prime] (a k : ℕ) (x : ℝ)
    (hx : (x : ℂ) = (2 : ℂ) * (Real.pi : ℂ) * (a : ℂ) / (p : ℂ)) :
    GlueL1.fourierTerm p a k =
      Complex.exp (x * Complex.I) ^ (k + 1) / ((k + 1 : ℕ) : ℂ) := by
  unfold GlueL1.fourierTerm GlueL1.zeta
  rw [← Complex.exp_nat_mul]
  rw [← Complex.exp_nat_mul]
  congr 1
  rw [hx]
  rw [Nat.cast_mul]
  ring

/-! ## §2. Предел-мост: каноническая форма fourierLimit и главная ветвь log -/

/-- I-часть fourierLimit равна `I·(π/2 − πa/p)` (как вещественное число). -/
lemma fourierLimit_I_part (p : ℕ) [Fact p.Prime] (a : ℕ) :
    Complex.I * ((Real.pi : ℂ) * ((1 : ℂ) / 2 - (a : ℂ) / (p : ℂ))) =
      Complex.I * (((Real.pi / 2 - (Real.pi * (a : ℝ)) / (p : ℝ)) : ℝ) : ℂ) := by
  apply congrArg (fun z : ℂ => Complex.I * z)
  apply Complex.ext
  · simp [Complex.div_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    field_simp [show (p : ℝ) ≠ 0 by
      exact_mod_cast (Nat.Prime.ne_zero (Fact.out : p.Prime))]
  · simp [Complex.div_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]

/-- Каноническая форма: `fourierLimit p a = −log(2 sin(πa/p)) + i·(π/2 − πa/p)`. -/
lemma fourierLimit_form (p : ℕ) [Fact p.Prime] (a : ℕ) :
    GlueL1.fourierLimit p a =
      -(((Real.log (2 * Real.sin ((Real.pi * (a : ℝ)) / (p : ℝ)))) : ℂ)) +
        Complex.I * (((Real.pi / 2 - (Real.pi * (a : ℝ)) / (p : ℝ)) : ℝ) : ℂ) := by
  unfold GlueL1.fourierLimit
  rw [fourierLimit_I_part p a]

/-- Предел-мост: `fourierLimit p a = −log(1 − e^{ix})` при `x = 2πa/p ∈ (0, 2π)`. -/
lemma fourierLimit_eq_neg_log (p : ℕ) [Fact p.Prime] {a : ℕ} (ha1 : 1 ≤ a)
    (hap : a < p) (x : ℝ) (hx : x = 2 * ((Real.pi * (a : ℝ)) / (p : ℝ))) :
    GlueL1.fourierLimit p a = -Complex.log (1 - Complex.exp (x * Complex.I)) := by
  subst x
  have hx2 : (2 * ((Real.pi * (a : ℝ)) / (p : ℝ))) / 2 = (Real.pi * (a : ℝ)) / (p : ℝ) := by
    norm_num
  have hx₀ : 0 < 2 * ((Real.pi * (a : ℝ)) / (p : ℝ)) := by
    have ha0r : 0 < (a : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one ha1)
    have hp0r : 0 < (p : ℝ) := by
      exact_mod_cast
        (lt_of_lt_of_le (by norm_num : (0 : ℕ) < 2) (Nat.Prime.two_le (Fact.out : p.Prime)))
    have ht : 0 < (Real.pi * (a : ℝ)) / (p : ℝ) := div_pos (mul_pos Real.pi_pos ha0r) hp0r
    exact mul_pos (by norm_num) ht
  have hx₁ : 2 * ((Real.pi * (a : ℝ)) / (p : ℝ)) < 2 * Real.pi := by
    have hp0r : 0 < (p : ℝ) := by
      exact_mod_cast
        (lt_of_lt_of_le (by norm_num : (0 : ℕ) < 2) (Nat.Prime.two_le (Fact.out : p.Prime)))
    have hapr : (a : ℝ) < (p : ℝ) := by exact_mod_cast hap
    have ht : (Real.pi * (a : ℝ)) / (p : ℝ) < Real.pi := by
      rw [div_lt_iff₀ hp0r]
      exact mul_lt_mul_of_pos_left hapr Real.pi_pos
    exact mul_lt_mul_of_pos_left ht (by norm_num)
  rw [FourierSeries.log_one_sub_exp_mul_I (x := 2 * ((Real.pi * (a : ℝ)) / (p : ℝ)))
    hx₀ hx₁]
  rw [fourierLimit_form p a]
  apply Complex.ext
  · simp [Complex.add_re, Complex.neg_re, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  · simp [Complex.add_im, Complex.neg_im, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]

/-! ## §3. h_fourier: HasSum-переформулировка Tendsto-теоремы fourier_series -/

/-- **h_fourier-МОСТ**: ряд Фурье `Σ_{k≥0} ζ^{a(k+1)}/(k+1)` сходится (условно,
в смысле классических частичных сумм `SummationFilter.conditional ℕ`) к
`fourierLimit p a = −log(2 sin(πa/p)) + iπ(1/2 − a/p)` для `1 ≤ a < p`. -/
theorem h_fourier_proved (p : ℕ) [Fact p.Prime] {a : ℕ} (ha1 : 1 ≤ a) (hap : a < p) :
    HasSum (fun k : ℕ => GlueL1.fourierTerm p a k) (GlueL1.fourierLimit p a)
      (SummationFilter.conditional ℕ) := by
  classical
  let x : ℝ := 2 * ((Real.pi * (a : ℝ)) / (p : ℝ))
  have hp0n : p ≠ 0 := Nat.Prime.ne_zero (Fact.out : p.Prime)
  have hx₀ : 0 < x := by
    dsimp [x]
    have ha0r : 0 < (a : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one ha1)
    have hp0r : 0 < (p : ℝ) := by
      exact_mod_cast
        (lt_of_lt_of_le (by norm_num : (0 : ℕ) < 2) (Nat.Prime.two_le (Fact.out : p.Prime)))
    have ht : 0 < (Real.pi * (a : ℝ)) / (p : ℝ) := div_pos (mul_pos Real.pi_pos ha0r) hp0r
    exact mul_pos (by norm_num) ht
  have hx₁ : x < 2 * Real.pi := by
    dsimp [x]
    have hp0r : 0 < (p : ℝ) := by
      exact_mod_cast
        (lt_of_lt_of_le (by norm_num : (0 : ℕ) < 2) (Nat.Prime.two_le (Fact.out : p.Prime)))
    have hapr : (a : ℝ) < (p : ℝ) := by exact_mod_cast hap
    have ht : (Real.pi * (a : ℝ)) / (p : ℝ) < Real.pi := by
      rw [div_lt_iff₀ hp0r]
      exact mul_lt_mul_of_pos_left hapr Real.pi_pos
    exact mul_lt_mul_of_pos_left ht (by norm_num)
  have hxcast : (x : ℂ) = (2 : ℂ) * (Real.pi : ℂ) * (a : ℂ) / (p : ℂ) := by
    dsimp [x]
    apply Complex.ext
    · simp [Complex.mul_re, Complex.div_re, Complex.ofReal_re, Complex.ofReal_im]
      field_simp [show (p : ℝ) ≠ 0 by exact_mod_cast hp0n]
    · simp [Complex.mul_im, Complex.div_im, Complex.ofReal_re, Complex.ofReal_im]
  have hmain := FourierSeries.tendsto_sum_zpow_div_neg_log (x := x) hx₀ hx₁
  have hterm (k : ℕ) : GlueL1.fourierTerm p a k =
      Complex.exp (x * Complex.I) ^ (k + 1) / ((k + 1 : ℕ) : ℂ) :=
    fourierTerm_eq_exp p a k x hxcast
  have hlim : GlueL1.fourierLimit p a = -Complex.log (1 - Complex.exp (x * Complex.I)) := by
    exact fourierLimit_eq_neg_log p ha1 hap x rfl
  have hps : (fun N : ℕ => ∑ k ∈ Finset.range N, GlueL1.fourierTerm p a k) =
      (fun N : ℕ => ∑ k ∈ Finset.range N,
        Complex.exp (x * Complex.I) ^ (k + 1) / ((k + 1 : ℕ) : ℂ)) := by
    funext N
    apply Finset.sum_congr rfl
    intro k hk
    exact hterm k
  have htend : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, GlueL1.fourierTerm p a k)
      atTop (𝓝 (-Complex.log (1 - Complex.exp (x * Complex.I)))) := by
    rwa [← hps] at hmain
  change Tendsto (fun s : Finset ℕ => ∑ k ∈ s, GlueL1.fourierTerm p a k)
      (SummationFilter.conditional ℕ).filter (𝓝 (GlueL1.fourierLimit p a))
  rw [SummationFilter.conditional_filter_eq_map_range]
  rw [Filter.tendsto_map'_iff]
  rw [hlim]
  simpa [Function.comp_def] using htend

/-! ## §4. Закрытие каркаса: glue_formula_closed -/

/-- **Каркас закрыт**: из кирпича h_tau (знак гауссовой суммы: τ(χ_p) = i·√p)
следует формула Дирихле: ряд `Σ_{k≥0} χ_p(k+1)/(k+1)` сходится и его сумма равна
`GlueL1.l1DirichletValue p χ_p = −(π/(p√p))·Σ_a χ(a)·a`. -/
theorem glue_formula_closed (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3)
    (h_tau : GlueL1.gaussTau p (AnalyticL.chi_p p) =
      Complex.I * (Real.sqrt (p : ℝ) : ℂ)) :
    ∃ L1 : ℂ, HasSum (fun k : ℕ => GlueL1.l1Term p (AnalyticL.chi_p p) k) L1
        (SummationFilter.conditional ℕ) ∧
      L1 = GlueL1.l1DirichletValue p (AnalyticL.chi_p p) := by
  exact HL1.l1_formula_closed p hp
    (fun a ha1 hap => h_fourier_proved (p := p) (a := a) ha1 hap) h_tau

/-! ## §5. #check-протокол -/

#check FourierBridge.h_fourier_proved
#check FourierBridge.glue_formula_closed
#check FourierSeries.tendsto_sum_zpow_div_neg_log
#check GlueL1.glue_l1_formula_chi_p
#check HL1.l1_formula_closed

end FourierBridge
