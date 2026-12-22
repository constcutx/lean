import gauss_sign_theta2
import gauss_sign_steps
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# gauss_sign_theta3.lean — C3a-ФИНАЛ: знак гауссовой суммы (ШАГИ 5–6 плана theta2)

Продолжение `gauss_sign_theta2.lean` (namespace `GaussSignTheta3`). Цель —
`GaussSums.signGoalG_oneModFour` (G = √p при p % 4 = 1) и
`GaussSums.signGoalG_threeModFour` (G = i·√p при p % 4 = 3), G = quadraticGaussSum p
(теорема Гаусса 1801 о знаке; ≡ `GaussSums.signGoal_*` через мост из gauss_sign_steps.lean).

**ТЕКУЩИЙ СТАТУС (0 sorry/axiom/admit/unsafe; rc = 0):**
* §1 (ШАГ 5 тета-плана, готов): `thetaModFourLimit_of_pos` — точное mod-4-разложение
  θ(−p/2+iδ) = Σ_{a:Fin 4} c_a·Σ'_m e^{−πδ(a.val+4m)²} (`theta_mod4_decomp`,
  `phase4_of_even`/`phase4_of_odd`, `sum_phase4_fin`, `sum_phase4_div_four`) и предел
  **√δ·θ(−p/2+iδ) → (1+e^{−iπp/2})/2 при δ → 0⁺** (тот же механизм mod-p/Пуассон,
  что ШАГИ 1–3 в theta2, при m = 4 через `sqrt_shift_modp_tendsto`);
* §2 (готово): re/im-формулы η_t = −1/τ_t (`thetaTau_im`, `thetaTau_re`,
  `normSq_thetaTau`, `thetaTauS_re_formula`, `thetaTauS_im_formula`) — база для
  пределов δ_t → 0⁺, √(t/δ_t) → 2/p и |u_t|/δ_t → 0.

**Осталось (НЕ доказано, честно):**
* §3 «горизонтальная поправка»: √t·‖θ(η_t) − θ(−p/2+iδ_t)‖ → 0 (оценка
  ‖θ(z)−θ(w)‖ ≤ π|u|·Σ_n n²e^{−πδn²} через ‖e^{ix}−1‖ ≤ |x|, хвост
  Σ n²e^{−πδn²} = O(δ^{−3/2}) через θ(iδ/2)-границу C/√δ) и, как следствие,
  √t·θ(η_t) → (1+e^{−iπp/2})/p;
* §4 ФУ-перенос: √t·θ(τ_t) = (−iτ_t)^{−1/2}·√t·θ(η_t) (`jacobiTheta_functional_equation_complex`),
  предел (−iτ_t)^{−1/2} → (−2i/p)^{−1/2} (`ContinuousAt.cpow`, −2i/p ∈ slitPlane),
  значение (−2i/p)^{−1/2} = √p·(1+i)/2 (через `cpow_def_of_ne_zero` + `log_neg_I` +
  `log_ofReal_mul`), сборка gaussSumZ = √p·(1+i)(1+e^{−iπp/2})/2;
* §5 mod-4-значения e^{−iπp/2} = −I (p≡1) / = I (p≡3) и финальные signGoalG-теоремы
  (мосты `signGoalG_*_iff_signGoal_*`, `tau_eq_gaussSumZ`/`quadraticGaussSum_eq_gaussSumZ`
  уже в импортах).
-/

noncomputable section

open Complex Real Filter Topology Finset
open scoped Real Topology ComplexConjugate

namespace GaussSignTheta3

open GaussSignTheta

/-- mod-4 фаза: c_a = e^{−iπp·a²/2} (a : ℕ). -/
def phase4 (p a : ℕ) : ℂ :=
  cexp (-π * I * (p : ℂ) * ((a : ℂ) ^ 2) / 2)

/-- im-часть −(p:ℂ)/2 равна 0 (вещественная). -/
lemma im_neg_nat_div_two (p : ℕ) : (-(p : ℂ) / 2).im = 0 := by
  have hc : (p : ℂ) = ((p : ℝ) : ℂ) := (Complex.ofReal_natCast p).symm
  rw [hc]
  rw [div_eq_mul_inv, Complex.mul_im]
  have h2 : ((2 : ℂ)⁻¹) = ((1 / 2 : ℝ) : ℂ) := by norm_num
  rw [h2]
  rw [Complex.ofReal_im, Complex.ofReal_re]
  rw [Complex.neg_im, Complex.neg_re]
  rw [Complex.ofReal_im, Complex.ofReal_re]
  ring

/-- Точное mod-4-разложение: θ(−p/2+iδ) = Σ_{a:Fin 4} c_a·Σ'_m e^{−πδ(a.val+4m)²}. -/
lemma theta_mod4_decomp (p : ℕ) (hp0 : 0 < p) (δ : ℝ) (hδ : 0 < δ) :
    jacobiTheta (-(p : ℂ) / 2 + I * (δ : ℂ)) =
      ∑' a : Fin 4, phase4 p a.val *
        (∑' m : ℤ, cexp (-π * (δ : ℂ) * ((((a.val : ℤ) + (4 : ℤ) * m) : ℤ) : ℂ) ^ 2)) := by
  have hpℂ : (p : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hp0)
  have hτ : 0 < (-(p : ℂ) / 2 + I * (δ : ℂ)).im := by
    rw [Complex.add_im]
    rw [mul_comm I (δ : ℂ), Complex.mul_I_im]
    rw [im_neg_nat_div_two p, zero_add, Complex.ofReal_re]
    exact hδ
  have hdec := GaussSignTheta2.theta_tsum_decomp_mod 4 (by norm_num : 0 < 4)
    (τ := -(p : ℂ) / 2 + I * (δ : ℂ)) hτ
  rw [hdec]
  apply tsum_congr
  intro a
  rw [← tsum_mul_left]
  apply tsum_congr
  intro m
  have hterm := theta_mod4_term (p : ℤ) m (a.val : ℤ) δ (by exact_mod_cast hpℂ)
  have htauCast : (-(p : ℂ) / 2 + I * (δ : ℂ)) = (-(((p : ℤ) : ℂ)) / 2 + I * (δ : ℂ)) := by
    simp [Int.cast_natCast]
  have hphase : cexp (-π * I * ((p : ℤ) : ℂ) * (((a.val : ℤ) : ℂ) ^ 2) / 2) =
      phase4 p a.val := by
    unfold phase4
    push_cast
    rfl
  calc
    cexp (π * I * (((((a.val : ℤ) + (4 : ℤ) * m) : ℤ) : ℂ) ^ 2) *
        (-(p : ℂ) / 2 + I * (δ : ℂ)))
        = cexp (π * I * (((((a.val : ℤ) + (4 : ℤ) * m) : ℤ) : ℂ) ^ 2) *
            (-(((p : ℤ) : ℂ)) / 2 + I * (δ : ℂ))) := by
          rw [htauCast]
    _ = cexp (-π * I * ((p : ℤ) : ℂ) * (((a.val : ℤ) : ℂ) ^ 2) / 2) *
          cexp (-π * (δ : ℂ) * (((((a.val : ℤ) + (4 : ℤ) * m) : ℤ) : ℂ) ^ 2)) := by
          simpa [Int.cast_natCast] using hterm
    _ = phase4 p a.val *
          cexp (-π * (δ : ℂ) * (((((a.val : ℤ) + (4 : ℤ) * m) : ℤ) : ℂ) ^ 2)) := by
          rw [hphase]

/-- Значения mod-4 фаз по чётности: c_a = 1 для чётного a. -/
lemma phase4_of_even (p a : ℕ) (ha : a % 2 = 0) : phase4 p a = 1 := by
  obtain ⟨k, hk⟩ : ∃ k, a = 2 * k := by
    exact ⟨a / 2, by omega⟩
  subst a
  unfold phase4
  have h1 : cexp (2 * π * I * ((p * (k ^ 2) : ℕ) : ℂ)) = 1 :=
    GaussSignTheta.cexp_two_pi_mul_nat (p * k ^ 2)
  have hexp : -π * I * (p : ℂ) * (((2 * k : ℕ) : ℂ) ^ 2) / 2 =
      -(2 * π * I * ((p * (k ^ 2) : ℕ) : ℂ)) := by
    rw [show (((2 * k : ℕ) : ℂ) ^ 2) = ((4 * (k ^ 2) : ℕ) : ℂ) by
      rw [← Nat.cast_pow]
      congr 1
      ring]
    rw [show (((4 * (k ^ 2) : ℕ) : ℂ)) = ((4 : ℂ) * (k : ℂ) ^ 2) by
      rw [Nat.cast_mul, Nat.cast_pow]
      norm_num]
    rw [show ((p * (k ^ 2) : ℕ) : ℂ) = (p : ℂ) * (k : ℂ) ^ 2 by
      rw [Nat.cast_mul, Nat.cast_pow]]
    ring
  rw [hexp, Complex.exp_neg, h1]
  simp

/-- Значения mod-4 фаз по чётности: c_a = e^{−iπp/2} для нечётного a. -/
lemma phase4_of_odd (p a : ℕ) (ha : a % 2 = 1) : phase4 p a = cexp (-π * I * (p : ℂ) / 2) := by
  have ho : Odd a := by
    rw [Nat.odd_iff]
    exact ha
  rcases ho with ⟨k, hk⟩
  subst a
  unfold phase4
  have h1 : cexp (2 * π * I * ((p * (k * (k + 1)) : ℕ) : ℂ)) = 1 :=
    GaussSignTheta.cexp_two_pi_mul_nat (p * (k * (k + 1)))
  have hexp : -π * I * (p : ℂ) * (((2 * k + 1 : ℕ) : ℂ) ^ 2) / 2 =
      -π * I * (p : ℂ) / 2 - 2 * π * I * ((p * (k * (k + 1)) : ℕ) : ℂ) := by
    rw [show (((2 * k + 1 : ℕ) : ℂ) ^ 2) = ((4 * (k * (k + 1)) + 1 : ℕ) : ℂ) by
      rw [← Nat.cast_pow]
      congr 1
      ring]
    rw [show (((4 * (k * (k + 1)) + 1 : ℕ) : ℂ)) =
        ((4 : ℂ) * (k : ℂ) * ((k : ℂ) + 1) + 1) by
      push_cast
      norm_num
      ring]
    rw [show ((p * (k * (k + 1)) : ℕ) : ℂ) = (p : ℂ) * ((k : ℂ) * ((k : ℂ) + 1)) by
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one]]
    ring
  rw [hexp, Complex.exp_sub, h1]
  simp

/-- Сумма mod-4 фаз: Σ_{a<4} c_a = 2 + 2·e^{−iπp/2}. -/
lemma sum_phase4_fin (p : ℕ) :
    (∑ a : Fin 4, phase4 p a.val) = 2 + 2 * cexp (-π * I * (p : ℂ) / 2) := by
  classical
  rw [show (Finset.univ : Finset (Fin 4)) = ({0, 1, 2, 3} : Finset (Fin 4)) by
    ext a
    fin_cases a <;> simp]
  simp
  rw [phase4_of_even p 0 (by norm_num), phase4_of_odd p 1 (by norm_num),
    phase4_of_even p 2 (by norm_num), phase4_of_odd p 3 (by norm_num)]
  ring

/-- Σ_{a:Fin 4} c_a·(1/4) = (1 + e^{−iπp/2})/2 (значение предела шага 5). -/
lemma sum_phase4_div_four (p : ℕ) :
    (∑ a : Fin 4, phase4 p a.val * (1 / (4 : ℂ))) =
      (1 + cexp (-π * I * (p : ℂ) / 2)) / 2 := by
  rw [← Finset.sum_mul]
  rw [sum_phase4_fin]
  ring

/-- ШАГ 5: **√δ·θ(−p/2+iδ) → (1+e^{−iπp/2})/2 при δ → 0⁺** (mod-4 + Пуассон, как шаги 1–3). -/
theorem thetaModFourLimit_of_pos (p : ℕ) (hp0 : 0 < p) :
    Tendsto (fun δ : ℝ => (Real.sqrt δ : ℂ) * jacobiTheta
        (-(p : ℂ) / 2 + I * (δ : ℂ)))
      (𝓝[>] (0 : ℝ)) (𝓝 ((1 + cexp (-π * I * (p : ℂ) / 2)) / 2)) := by
  let c : Fin 4 → ℂ := fun a => phase4 p a.val
  let S := fun (δ : ℝ) (a : Fin 4) => (Real.sqrt δ : ℂ) *
    (∑' m : ℤ, cexp (-π * (δ : ℂ) * ((((a.val : ℤ) + (4 : ℤ) * m) : ℤ) : ℂ) ^ 2))
  have heq : (fun δ : ℝ => (Real.sqrt δ : ℂ) * jacobiTheta
        (-(p : ℂ) / 2 + I * (δ : ℂ))) =ᶠ[𝓝[>] (0 : ℝ)]
      fun δ : ℝ => ∑ a : Fin 4, c a * S δ a := by
    filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)) (a := (0 : ℝ))] with δ hδ
    have hdec := theta_mod4_decomp p hp0 δ hδ
    calc
      (Real.sqrt δ : ℂ) * jacobiTheta (-(p : ℂ) / 2 + I * (δ : ℂ))
          = (Real.sqrt δ : ℂ) * (∑' a : Fin 4, c a *
              (∑' m : ℤ, cexp (-π * (δ : ℂ) * ((((a.val : ℤ) + (4 : ℤ) * m) : ℤ) : ℂ) ^ 2))) := by
            rw [hdec]
      _ = (∑ a : Fin 4, c a * ((Real.sqrt δ : ℂ) *
              (∑' m : ℤ, cexp (-π * (δ : ℂ) * ((((a.val : ℤ) + (4 : ℤ) * m) : ℤ) : ℂ) ^ 2)))) := by
            rw [tsum_fintype]
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro a ha
            ring
  have hlim : Tendsto (fun δ : ℝ => ∑ a : Fin 4, c a * S δ a) (𝓝[>] (0 : ℝ))
      (𝓝 ((1 + cexp (-π * I * (p : ℂ) / 2)) / 2)) := by
    have hper (a : Fin 4) : Tendsto (fun δ : ℝ => c a * S δ a) (𝓝[>] (0 : ℝ))
        (𝓝 (c a * (1 / (4 : ℂ)))) :=
      (tendsto_const_nhds (x := c a)).mul
        (GaussSignTheta2.sqrt_shift_modp_tendsto 4 (by norm_num) a)
    have hfinsum : Tendsto (fun δ : ℝ => ∑ a : Fin 4, c a * S δ a) (𝓝[>] (0 : ℝ))
        (𝓝 (∑ a : Fin 4, c a * (1 / (4 : ℂ)))) := by
      simpa using (tendsto_finset_sum (s := Finset.univ)
        (f := fun a : Fin 4 => fun δ : ℝ => c a * S δ a)
        (a := fun a : Fin 4 => c a * (1 / (4 : ℂ)))) (fun a ha => hper a)
    have hval : (∑ a : Fin 4, c a * (1 / (4 : ℂ))) = (1 + cexp (-π * I * (p : ℂ) / 2)) / 2 := by
      simpa [c] using sum_phase4_div_four p
    convert hfinsum using 1
    rw [hval]
  exact Tendsto.congr' heq.symm hlim

/-! ## §2. η_t = −1/τ_t: re/im-формулы и реальные пределы (r = (p:ℝ) > 0) -/

/-- im(2/(p:ℂ)) = 0. -/
lemma im_two_div_nat (p : ℕ) : ((2 : ℂ) / (p : ℂ)).im = 0 := by
  have hc : (p : ℂ) = ((p : ℝ) : ℂ) := (Complex.ofReal_natCast p).symm
  rw [hc]
  rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by exact (Complex.ofReal_ofNat 2).symm]
  rw [← Complex.ofReal_div]
  rw [Complex.ofReal_im]

/-- re(2/(p:ℂ)) = 2/(p:ℝ). -/
lemma re_two_div_nat (p : ℕ) : ((2 : ℂ) / (p : ℂ)).re = (2 : ℝ) / (p : ℝ) := by
  have hc : (p : ℂ) = ((p : ℝ) : ℂ) := (Complex.ofReal_natCast p).symm
  rw [hc]
  rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by exact (Complex.ofReal_ofNat 2).symm]
  rw [← Complex.ofReal_div]
  rw [Complex.ofReal_re]

/-- im θTau p t = t. -/
lemma thetaTau_im (p : ℕ) (t : ℝ) : (thetaTau p t).im = t := by
  unfold thetaTau
  rw [Complex.add_im]
  rw [mul_comm I (t : ℂ), Complex.mul_I_im]
  rw [im_two_div_nat p, zero_add, Complex.ofReal_re]

/-- re θTau p t = 2/(p:ℝ). -/
lemma thetaTau_re (p : ℕ) (t : ℝ) : (thetaTau p t).re = (2 : ℝ) / (p : ℝ) := by
  unfold thetaTau
  rw [Complex.add_re]
  rw [mul_comm I (t : ℂ), Complex.mul_I_re, Complex.ofReal_im]
  rw [re_two_div_nat p, neg_zero, add_zero]

/-- normSq θTau p t = (2/(p:ℝ))² + t². -/
lemma normSq_thetaTau (p : ℕ) (t : ℝ) :
    normSq (thetaTau p t) = ((2 : ℝ) / (p : ℝ)) ^ 2 + t ^ 2 := by
  change (thetaTau p t).re * (thetaTau p t).re + (thetaTau p t).im * (thetaTau p t).im =
    ((2 : ℝ) / (p : ℝ)) ^ 2 + t ^ 2
  rw [thetaTau_re p t, thetaTau_im p t]
  ring

/-- re-формула η_t. -/
lemma thetaTauS_re_formula (p : ℕ) (hp0 : 0 < p) (t : ℝ) :
    (thetaTauS p t).re = -2 * (p : ℝ) / (4 + (p : ℝ) ^ 2 * t ^ 2) := by
  have hr : (p : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hp0)
  unfold thetaTauS
  have hs : -(1 : ℂ) / thetaTau p t = -(thetaTau p t)⁻¹ := by
    rw [div_eq_mul_inv]
    ring
  rw [hs, Complex.neg_re, Complex.inv_re]
  rw [normSq_thetaTau, thetaTau_re p t]
  field_simp [hr]
  ring

/-- im-формула η_t. -/
lemma thetaTauS_im_formula (p : ℕ) (hp0 : 0 < p) (t : ℝ) :
    (thetaTauS p t).im = (p : ℝ) ^ 2 * t / (4 + (p : ℝ) ^ 2 * t ^ 2) := by
  have hr : (p : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hp0)
  unfold thetaTauS
  have hs : -(1 : ℂ) / thetaTau p t = -(thetaTau p t)⁻¹ := by
    rw [div_eq_mul_inv]
    ring
  rw [hs, Complex.neg_im, Complex.inv_im]
  rw [normSq_thetaTau, thetaTau_im p t]
  field_simp [hr]
  ring

end GaussSignTheta3
