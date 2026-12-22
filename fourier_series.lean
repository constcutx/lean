import Mathlib.Analysis.Complex.AbelLimit
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# fourier_series.lean — классические ряды Фурье: sin- и cos-ряды с коэффициентами 1/n

Формализуются (namespace `FourierSeries`, rc = 0, без sorry/axiom/admit/unsafe):

* (S1) `Σ_{n=1}^{∞} sin(nx)/n = (π − x)/2` для `x ∈ (0, 2π)`:
  `FourierSeries.sin_div_n_tendsto` (сходимость частичных сумм).
* (S2) `Σ_{n=1}^{∞} cos(nx)/n = −log(2·sin(x/2))` для `x ∈ (0, 2π)`:
  `FourierSeries.cos_div_n_tendsto`.
* Эквивалентные формы с периодом 2π (`x ∈ (0,1)` — как в формулировке КИРПИЧ W-E5):
  `sin_two_pi_mul_div_n_tendsto`, `cos_two_pi_mul_div_n_tendsto`:
  `Σ sin(2πnx)/n → π·(1/2 − x)`, `Σ cos(2πnx)/n → −log(2·sin(πx))`.

## Доказательство (Абелев путь)

1. Степенной ряд логарифма на |z| < 1 (mathlib, `LogBounds.lean`):
   `Complex.hasSum_taylorSeries_neg_log`:
   `HasSum (fun n ↦ z^n / n) (-log (1 - z))` при `‖z‖ < 1`.
2. Ряд `Σ z₀^{n+1}/(n+1)`, `z₀ = e^{ix}`, сходится условно при `x ∈ (0, 2π)`
   (признак Дирихле: `Antitone.cauchySeq_series_mul_of_tendsto_zero_of_bounded`
   + ограниченность частичных сумм геометрической `‖Σ z₀^i‖ ≤ 2·‖(1−z₀)⁻¹‖`).
3. Теорема Абеля (mathlib, `Analysis/Complex/AbelLimit.lean`):
   `Complex.tendsto_tsum_powerSeries_nhdsWithin_lt` — предел степенного ряда на границе
   (вдоль вещественной оси) равен пределу частичных сумм.
4. Тот же предел вычисляется явно: `−log(1 − z₀·r)/r → −log(1 − z₀)` при `r → 1⁻`
   (непрерывность `Complex.log` на slitPlane: `ContinuousAt.clog`; `1 − z₀` имеет
   положительную вещественную часть).
5. Главная ветвь: `1 − e^{ix} = 2·sin(x/2)·exp(i·(x/2 − π/2))` (доказывается через
   `Complex.exp_mul_I` и вещественные тригонометрические тождества), откуда
   `Re log(1−e^{ix}) = log(2 sin(x/2))`, `Im log(1−e^{ix}) = x/2 − π/2`
   (`Complex.log_ofReal_mul` + `Complex.log_exp`).
6. Вещественные S1/S2 получаются проекциями re/im пределов.

Сборка (cwd = ath/lean):
```
LEAN_PATH=/home/cc/src/wmw/ath/lean /home/cc/.elan/bin/lake env lean -R . fourier_series.lean
```
-/

noncomputable section

open Filter Finset ComplexConjugate
open scoped Topology BigOperators Real

namespace FourierSeries

/-! ## §0. Вспомогательные комплексно-тригонометрические леммы -/

/-- `exp(iθ)` имеет вещественную часть `cos θ`. -/
lemma re_exp_mul_I (θ : ℝ) : (Complex.exp (θ * Complex.I)).re = Real.cos θ := by
  rw [Complex.exp_mul_I]
  rw [← Complex.ofReal_cos θ, ← Complex.ofReal_sin θ]
  rw [Complex.add_re, Complex.ofReal_re]
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  rw [Complex.I_re, Complex.I_im]
  ring

/-- `exp(iθ)` имеет мнимую часть `sin θ`. -/
lemma im_exp_mul_I (θ : ℝ) : (Complex.exp (θ * Complex.I)).im = Real.sin θ := by
  rw [Complex.exp_mul_I]
  rw [← Complex.ofReal_cos θ, ← Complex.ofReal_sin θ]
  rw [Complex.add_im, Complex.ofReal_im]
  rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  rw [Complex.I_re, Complex.I_im]
  ring

/-- `exp(ix)^m = exp(i·m·x)` для `m : ℕ`. -/
lemma exp_pow_mul_I (x : ℝ) (m : ℕ) :
    Complex.exp (x * Complex.I) ^ m = Complex.exp (((m : ℝ) * x) * Complex.I) := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [pow_succ, ih]
      rw [← Complex.exp_add]
      congr 1
      apply Complex.ext
      · simp [Complex.add_re, Complex.ofReal_im]
      · simp [Complex.add_im, Complex.ofReal_re]
        ring

/-- `‖exp(ix)‖ = 1`. -/
lemma norm_exp_mul_I_eq_one (x : ℝ) : ‖Complex.exp (x * Complex.I)‖ = 1 := by
  rw [Complex.norm_exp]
  have hre : ((x * Complex.I : ℂ).re) = 0 := by
    rw [Complex.mul_I_re, Complex.ofReal_im]
    ring
  rw [hre, Real.exp_zero]

/-- `1 − cos(2a) = 2·sin²a`. -/
lemma one_sub_cos_two_mul (a : ℝ) : 1 - Real.cos (2 * a) = 2 * Real.sin a ^ 2 := by
  rw [Real.cos_two_mul']
  have h₁ : Real.cos a ^ 2 = 1 - Real.sin a ^ 2 := by
    have hs : Real.sin a ^ 2 + Real.cos a ^ 2 = 1 := by
      simp [Real.sin_sq_add_cos_sq a]
    nlinarith
  rw [h₁]
  ring

/-- `cos x = 1 − 2·sin²(x/2)`. -/
lemma cos_eq_one_sub_two_sin_half_sq (x : ℝ) : Real.cos x = 1 - 2 * Real.sin (x / 2) ^ 2 := by
  rw [← one_sub_cos_two_mul (x / 2)]
  ring

/-- `sin x = 2·sin(x/2)·cos(x/2)`. -/
lemma sin_eq_two_sin_half_mul_cos_half (x : ℝ) :
    Real.sin x = 2 * Real.sin (x / 2) * Real.cos (x / 2) := by
  rw [← Real.sin_two_mul (x / 2)]
  congr 1
  ring

/-- Разложение `1 − e^{ix}` на главной ветви:
`1 − e^{ix} = 2·sin(x/2)·exp(i(x/2 − π/2))`. -/
lemma one_sub_exp_eq_two_sin_half_exp (x : ℝ) :
    1 - Complex.exp (x * Complex.I) =
      ((2 * Real.sin (x / 2) : ℝ) : ℂ) * Complex.exp (((x / 2 - Real.pi / 2) : ℝ) * Complex.I) := by
  rw [Complex.ext_iff]
  constructor
  · rw [Complex.sub_re, Complex.one_re]
    rw [re_exp_mul_I]
    rw [Complex.mul_re]
    rw [Complex.ofReal_re, Complex.ofReal_im]
    rw [re_exp_mul_I, im_exp_mul_I]
    simp
    rw [Real.cos_sub_pi_div_two, cos_eq_one_sub_two_sin_half_sq]
    ring
  · rw [Complex.sub_im, Complex.one_im]
    rw [im_exp_mul_I]
    rw [Complex.mul_im]
    rw [Complex.ofReal_re, Complex.ofReal_im]
    rw [re_exp_mul_I, im_exp_mul_I]
    simp
    rw [Real.sin_sub_pi_div_two, sin_eq_two_sin_half_mul_cos_half]
    ring

/-- `sin(x/2) > 0` при `x ∈ (0, 2π)`. -/
lemma sin_half_pos {x : ℝ} (hx₀ : 0 < x) (hx₁ : x < 2 * Real.pi) : 0 < Real.sin (x / 2) := by
  apply Real.sin_pos_of_pos_of_lt_pi
  · linarith
  · linarith

/-- `e^{ix} ≠ 1` при `x ∈ (0, 2π)`. -/
lemma exp_mul_I_ne_one {x : ℝ} (hx₀ : 0 < x) (hx₁ : x < 2 * Real.pi) :
    Complex.exp (x * Complex.I) ≠ 1 := by
  intro h
  have hz : 1 - Complex.exp (x * Complex.I) = 0 := by
    rw [h]
    ring
  have hfac := one_sub_exp_eq_two_sin_half_exp x
  have hsin : 0 < Real.sin (x / 2) := sin_half_pos hx₀ hx₁
  have hne : ((2 * Real.sin (x / 2) : ℝ) : ℂ) *
      Complex.exp (((x / 2 - Real.pi / 2) : ℝ) * Complex.I) ≠ 0 := by
    exact mul_ne_zero (by exact_mod_cast (ne_of_gt (mul_pos (by norm_num) hsin)))
      (Complex.exp_ne_zero _)
  rw [hz] at hfac
  exact hne hfac.symm

/-- Главная ветвь: `log(1 − e^{ix}) = log(2·sin(x/2)) + i·(x/2 − π/2)`. -/
lemma log_one_sub_exp_mul_I {x : ℝ} (hx₀ : 0 < x) (hx₁ : x < 2 * Real.pi) :
    Complex.log (1 - Complex.exp (x * Complex.I)) =
      ((Real.log (2 * Real.sin (x / 2)) : ℝ) : ℂ) + ((x / 2 - Real.pi / 2) : ℝ) * Complex.I := by
  rw [one_sub_exp_eq_two_sin_half_exp x]
  rw [Complex.log_ofReal_mul]
  · rw [Complex.log_exp]
    · have h₁ : -Real.pi < (x / 2 - Real.pi / 2) := by
        have hπ : 0 < Real.pi := Real.pi_pos
        linarith
      simpa [Complex.mul_I_im, Complex.ofReal_re] using h₁
    · have h₂ : (x / 2 - Real.pi / 2) ≤ Real.pi := by
        have hπ : 0 < Real.pi := Real.pi_pos
        linarith
      simpa [Complex.mul_I_im, Complex.ofReal_re] using h₂
  · have hsin : 0 < Real.sin (x / 2) := sin_half_pos hx₀ hx₁
    positivity
  · exact Complex.exp_ne_zero _

/-- Вещественная часть `log(1 − e^{ix})` при `x ∈ (0, 2π)`. -/
lemma log_one_sub_exp_mul_I_re {x : ℝ} (hx₀ : 0 < x) (hx₁ : x < 2 * Real.pi) :
    (Complex.log (1 - Complex.exp (x * Complex.I))).re = Real.log (2 * Real.sin (x / 2)) := by
  rw [log_one_sub_exp_mul_I hx₀ hx₁]
  simp

/-- Мнимая часть `log(1 − e^{ix})` при `x ∈ (0, 2π)`. -/
lemma log_one_sub_exp_mul_I_im {x : ℝ} (hx₀ : 0 < x) (hx₁ : x < 2 * Real.pi) :
    (Complex.log (1 - Complex.exp (x * Complex.I))).im = x / 2 - Real.pi / 2 := by
  rw [log_one_sub_exp_mul_I hx₀ hx₁]
  simp

/-- Вещественная часть при делении на натуральное (как комплексное). -/
lemma re_div_natCast (w : ℂ) (k : ℕ) : (w / (k : ℂ)).re = w.re / (k : ℝ) := by
  cases k with
  | zero => simp
  | succ k =>
      rw [div_eq_mul_inv, div_eq_mul_inv]
      have hcast : ((k + 1 : ℕ) : ℂ) = (((k + 1 : ℕ) : ℝ) : ℂ) := by norm_num
      rw [hcast]
      rw [← Complex.ofReal_inv]
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
      simp

/-- Мнимая часть при делении на натуральное (как комплексное). -/
lemma im_div_natCast (w : ℂ) (k : ℕ) : (w / (k : ℂ)).im = w.im / (k : ℝ) := by
  cases k with
  | zero => simp
  | succ k =>
      rw [div_eq_mul_inv, div_eq_mul_inv]
      have hcast : ((k + 1 : ℕ) : ℂ) = (((k + 1 : ℕ) : ℝ) : ℂ) := by norm_num
      rw [hcast]
      rw [← Complex.ofReal_inv]
      rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
      simp

/-- re-проекция перестановочна с конечными суммами. -/
lemma re_sum_eq_sum_re (s : Finset ℕ) (w : ℕ → ℂ) :
    (∑ n ∈ s, w n).re = ∑ n ∈ s, (w n).re := by
  refine Finset.induction_on s ?_ ?_
  · simp
  · intro a s has ih
    rw [Finset.sum_insert has, Finset.sum_insert has, Complex.add_re, ih]

/-- im-проекция перестановочна с конечными суммами. -/
lemma im_sum_eq_sum_im (s : Finset ℕ) (w : ℕ → ℂ) :
    (∑ n ∈ s, w n).im = ∑ n ∈ s, (w n).im := by
  refine Finset.induction_on s ?_ ?_
  · simp
  · intro a s has ih
    rw [Finset.sum_insert has, Finset.sum_insert has, Complex.add_im, ih]

/-- `(exp(ix)^m).re = cos(m·x)`. -/
lemma re_pow_exp_mul_I (x : ℝ) (m : ℕ) :
    (Complex.exp (x * Complex.I) ^ m).re = Real.cos ((m : ℝ) * x) := by
  rw [exp_pow_mul_I]
  rw [← Complex.ofReal_mul]
  rw [re_exp_mul_I]

/-- `(exp(ix)^m).im = sin(m·x)`. -/
lemma im_pow_exp_mul_I (x : ℝ) (m : ℕ) :
    (Complex.exp (x * Complex.I) ^ m).im = Real.sin ((m : ℝ) * x) := by
  rw [exp_pow_mul_I]
  rw [← Complex.ofReal_mul]
  rw [im_exp_mul_I]

/-! ## §1. Сходимость комплексных частичных сумм к `-log(1 - e^{ix})` -/

/-- Основная комплексная теорема: частичные суммы `Σ_{n<N} e^{ix(n+1)}/(n+1)`
сходятся к `−log(1 − e^{ix})` при `x ∈ (0, 2π)`. -/
theorem tendsto_sum_zpow_div_neg_log {x : ℝ} (hx₀ : 0 < x) (hx₁ : x < 2 * Real.pi) :
    Tendsto (fun N : ℕ ↦
        ∑ n ∈ Finset.range N,
          Complex.exp (x * Complex.I) ^ (n + 1) / ((n + 1 : ℕ) : ℂ))
      atTop (𝓝 (-Complex.log (1 - Complex.exp (x * Complex.I)))) := by
  let z₀ : ℂ := Complex.exp (x * Complex.I)
  let c : ℕ → ℂ := fun n ↦ z₀ ^ (n + 1) / ((n + 1 : ℕ) : ℂ)
  let f : ℕ → ℝ := fun n ↦ (1 : ℝ) / ((n : ℝ) + 1)
  have hz₀ne : z₀ ≠ 1 := by
    dsimp [z₀]
    exact exp_mul_I_ne_one hx₀ hx₁
  have hz₀n : ‖z₀‖ = 1 := by
    dsimp [z₀]
    exact norm_exp_mul_I_eq_one x
  have hgeom : ∀ n : ℕ, ‖∑ i ∈ Finset.range n, z₀ ^ (i + 1)‖ ≤ 2 * ‖(1 - z₀)⁻¹‖ := by
    intro n
    calc
      ‖∑ i ∈ Finset.range n, z₀ ^ (i + 1)‖
          = ‖∑ i ∈ Finset.range n, z₀ ^ i * z₀‖ := by
            apply congrArg norm
            apply Finset.sum_congr rfl
            intro i hi
            rw [pow_succ]
      _ = ‖(∑ i ∈ Finset.range n, z₀ ^ i) * z₀‖ := by
            apply congrArg norm
            rw [Finset.sum_mul]
      _ = ‖∑ i ∈ Finset.range n, z₀ ^ i‖ := by
            rw [norm_mul, hz₀n]
            ring
      _ ≤ 2 * ‖(1 - z₀)⁻¹‖ := by
            by_cases hn : n = 0
            · subst hn
              simp
            · have hz₀m1 : z₀ - 1 ≠ 0 := sub_ne_zero.mpr hz₀ne
              have hsum : (∑ i ∈ Finset.range n, z₀ ^ i) = (z₀ ^ n - 1) * (z₀ - 1)⁻¹ := by
                have hg := geom_sum_mul z₀ n
                calc
                  (∑ i ∈ Finset.range n, z₀ ^ i)
                      = ((∑ i ∈ Finset.range n, z₀ ^ i) * (z₀ - 1)) * (z₀ - 1)⁻¹ := by
                        rw [mul_assoc, mul_inv_cancel₀ hz₀m1, mul_one]
                  _ = (z₀ ^ n - 1) * (z₀ - 1)⁻¹ := by rw [hg]
              have hzinv : ‖(z₀ - 1)⁻¹‖ = ‖(1 - z₀)⁻¹‖ := by
                rw [show z₀ - 1 = -(1 - z₀) by ring]
                rw [← neg_inv, norm_neg]
              calc
                ‖∑ i ∈ Finset.range n, z₀ ^ i‖ = ‖(z₀ ^ n - 1) * (z₀ - 1)⁻¹‖ := by rw [hsum]
                _ ≤ (‖z₀ ^ n‖ + ‖(1 : ℂ)‖) * ‖(z₀ - 1)⁻¹‖ := by
                  rw [norm_mul]
                  gcongr
                  exact norm_sub_le _ _
                _ = 2 * ‖(1 - z₀)⁻¹‖ := by
                  rw [norm_pow, hz₀n, one_pow, norm_one, hzinv]
                  ring
  have hant : Antitone f := by
    rw [antitone_iff_forall_lt]
    intro i j hij
    dsimp [f]
    gcongr
  have hf₀ : Tendsto f atTop (𝓝 (0 : ℝ)) := by
    simpa [f] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hcau : CauchySeq (fun N : ℕ ↦ ∑ n ∈ Finset.range N, f n • z₀ ^ (n + 1)) :=
    hant.cauchySeq_series_mul_of_tendsto_zero_of_bounded (f := f) (z := fun n ↦ z₀ ^ (n + 1))
      hf₀ hgeom
  have hsmul : ∀ n : ℕ, f n • z₀ ^ (n + 1) = c n := by
    intro n
    dsimp [f, c]
    rw [Complex.ofReal_div]
    rw [Complex.ofReal_one]
    have hcast : (((n : ℝ) + 1 : ℝ) : ℂ) = ((n + 1 : ℕ) : ℂ) := by norm_num
    rw [hcast]
    -- 1 / x = x⁻¹, w / x = w·x⁻¹, затем коммутативность
    rw [one_div]
    rw [div_eq_mul_inv]
    exact mul_comm (((n + 1 : ℕ) : ℂ)⁻¹) (z₀ ^ (n + 1))
  have hcau' : CauchySeq (fun N : ℕ ↦ ∑ n ∈ Finset.range N, c n) := by
    -- та же последовательность, что и smul-версия (поточечно)
    have hps : (fun N : ℕ ↦ ∑ n ∈ Finset.range N, f n • z₀ ^ (n + 1)) =
        (fun N : ℕ ↦ ∑ n ∈ Finset.range N, c n) := by
      funext N
      apply Finset.sum_congr rfl
      intro n hn
      exact hsmul n
    rwa [hps] at hcau
  obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete hcau'
  -- Теорема Абеля: степенной ряд стремится к l на границе (вдоль вещественной оси)
  have habel := Complex.tendsto_tsum_powerSeries_nhdsWithin_lt (f := c) (l := l) hl
  let F : ℂ → ℂ := fun w ↦ -(Complex.log (1 - z₀ * w)) / w
  have hFev : (fun z : ℂ ↦ ∑' n : ℕ, c n * z ^ n) =ᶠ[((𝓝[<] (1 : ℝ)).map (fun r : ℝ ↦ (r : ℂ)))] F := by
    change (∀ᶠ z : ℂ in ((𝓝[<] (1 : ℝ)).map (fun r : ℝ ↦ (r : ℂ))),
      (∑' n : ℕ, c n * z ^ n) = F z)
    rw [Filter.eventually_map]
    rw [Filter.eventually_iff_exists_mem]
    refine ⟨Set.Ioo (0 : ℝ) 1, Ioo_mem_nhdsLT (a := (0 : ℝ)) (b := (1 : ℝ)) (by norm_num), ?_⟩
    intro r hr
    have hr₀ : 0 < r := hr.1
    have hr₁ : r < 1 := hr.2
    have hnorm : ‖(r : ℂ) * z₀‖ < 1 := by
      rw [norm_mul]
      calc
        ‖(r : ℂ)‖ * ‖z₀‖ = r * 1 := by
          rw [hz₀n, Complex.norm_real, Real.norm_of_nonneg hr₀.le]
        _ < 1 := by linarith
    have hb := Complex.hasSum_taylorSeries_neg_log (z := (r : ℂ) * z₀) hnorm
    have hsh : HasSum (fun n : ℕ ↦ ((r : ℂ) * z₀) ^ (n + 1) / ((n + 1 : ℕ) : ℂ))
        (-Complex.log (1 - (r : ℂ) * z₀)) := by
      simpa using ((hasSum_nat_add_iff (G := ℂ) (k := 1)
        (f := fun n : ℕ ↦ ((r : ℂ) * z₀) ^ n / (n : ℂ))
        (g := -Complex.log (1 - (r : ℂ) * z₀))).2 (by simpa using hb))
    have hrne : (r : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hr₀)
    have hrm := hsh.mul_right ((r : ℂ)⁻¹)
    have hterm : ∀ n : ℕ, c n * (r : ℂ) ^ n =
        (((r : ℂ) * z₀) ^ (n + 1) / ((n + 1 : ℕ) : ℂ)) * (r : ℂ)⁻¹ := by
      intro n
      dsimp [c]
      rw [mul_pow]
      ring_nf
      field_simp [hrne]
    have hts : (∑' n : ℕ, c n * (r : ℂ) ^ n) =
        (-Complex.log (1 - (r : ℂ) * z₀)) * (r : ℂ)⁻¹ := by
      rw [tsum_congr hterm]
      exact hrm.tsum_eq
    dsimp [F]
    rw [hts]
    rw [div_eq_mul_inv]
    congr 1
    congr 1
    ring
  have hFc : ContinuousAt F (1 : ℂ) := by
    have hc₀ : ContinuousAt (fun w : ℂ ↦ 1 - z₀ * w) 1 := by fun_prop
    have hsp : (1 - z₀ * (1 : ℂ) : ℂ) ∈ Complex.slitPlane := by
      rw [mul_one]
      rw [Complex.mem_slitPlane_iff]
      left
      rw [Complex.sub_re, Complex.one_re]
      dsimp [z₀]
      rw [re_exp_mul_I]
      rw [cos_eq_one_sub_two_sin_half_sq]
      have hsin : 0 < Real.sin (x / 2) := sin_half_pos hx₀ hx₁
      have hpos : 0 < 2 * Real.sin (x / 2) ^ 2 := by positivity
      linarith
    have hc₁ : ContinuousAt (fun w : ℂ ↦ Complex.log (1 - z₀ * w)) 1 := hc₀.clog hsp
    have hc₂ : ContinuousAt (fun w : ℂ ↦ -(Complex.log (1 - z₀ * w))) 1 := hc₁.neg
    change ContinuousAt (fun w : ℂ ↦ -Complex.log (1 - z₀ * w) / w) 1
    exact hc₂.div continuousAt_id (by norm_num : (1 : ℂ) ≠ 0)
  have hFlim : Tendsto F ((𝓝[<] (1 : ℝ)).map (fun r : ℝ ↦ (r : ℂ))) (𝓝 (F 1)) := by
    rw [Filter.tendsto_map'_iff]
    have hc₃ : ContinuousAt (fun r : ℝ ↦ (r : ℂ)) (1 : ℝ) := Complex.continuous_ofReal.continuousAt
    have hFc₁ : ContinuousAt F (((1 : ℝ) : ℂ)) := by
      rw [show ((1 : ℝ) : ℂ) = (1 : ℂ) by norm_num]
      exact hFc
    have hc₄ : ContinuousAt (fun r : ℝ ↦ F (r : ℂ)) (1 : ℝ) :=
      ContinuousAt.comp (g := F) (f := fun r : ℝ ↦ (r : ℂ)) (x := (1 : ℝ)) hFc₁ hc₃
    exact hc₄.mono_left nhdsWithin_le_nhds
  have hFlim_l : Tendsto F ((𝓝[<] (1 : ℝ)).map (fun r : ℝ ↦ (r : ℂ))) (𝓝 l) :=
    habel.congr' hFev
  have hl_eq : l = F 1 := tendsto_nhds_unique hFlim_l hFlim
  have hfinal : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, c n) atTop (𝓝 (F 1)) := by
    rwa [hl_eq] at hl
  simpa [c, z₀, F, mul_one, div_one, sub_mul, one_mul, mul_comm, mul_left_comm, mul_assoc]
    using hfinal

/-! ## §2. Вещественные ряды Фурье -/

/-- (S1) `Σ_{n=1}^{∞} sin(nx)/n = (π − x)/2` для `x ∈ (0, 2π)`. -/
theorem sin_div_n_tendsto {x : ℝ} (hx₀ : 0 < x) (hx₁ : x < 2 * Real.pi) :
    Tendsto (fun N : ℕ ↦
        ∑ n ∈ Finset.range N, Real.sin (((n + 1 : ℕ) : ℝ) * x) / ((n + 1 : ℕ) : ℝ))
      atTop (𝓝 ((Real.pi - x) / 2)) := by
  have hmain := tendsto_sum_zpow_div_neg_log (x := x) hx₀ hx₁
  have hIm : Tendsto (fun N : ℕ ↦ (∑ n ∈ Finset.range N,
        Complex.exp (x * Complex.I) ^ (n + 1) / ((n + 1 : ℕ) : ℂ)).im)
      atTop (𝓝 ((-Complex.log (1 - Complex.exp (x * Complex.I))).im)) := by
    exact (Complex.continuous_im.tendsto (-Complex.log (1 - Complex.exp (x * Complex.I)))).comp
      hmain
  have hPeq : (fun N : ℕ ↦ (∑ n ∈ Finset.range N,
        Complex.exp (x * Complex.I) ^ (n + 1) / ((n + 1 : ℕ) : ℂ)).im) =
      (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
        Real.sin (((n + 1 : ℕ) : ℝ) * x) / ((n + 1 : ℕ) : ℝ)) := by
    funext N
    rw [im_sum_eq_sum_im]
    apply Finset.sum_congr rfl
    intro n hn
    rw [im_div_natCast, im_pow_exp_mul_I]
  have hIm' : Tendsto (fun N : ℕ ↦
        ∑ n ∈ Finset.range N, Real.sin (((n + 1 : ℕ) : ℝ) * x) / ((n + 1 : ℕ) : ℝ))
      atTop (𝓝 ((-Complex.log (1 - Complex.exp (x * Complex.I))).im)) := by
    rwa [hPeq] at hIm
  have hlimv : (-Complex.log (1 - Complex.exp (x * Complex.I))).im = (Real.pi - x) / 2 := by
    rw [Complex.neg_im, log_one_sub_exp_mul_I_im hx₀ hx₁]
    ring
  rwa [hlimv] at hIm'

/-- (S2) `Σ_{n=1}^{∞} cos(nx)/n = −log(2·sin(x/2))` для `x ∈ (0, 2π)`. -/
theorem cos_div_n_tendsto {x : ℝ} (hx₀ : 0 < x) (hx₁ : x < 2 * Real.pi) :
    Tendsto (fun N : ℕ ↦
        ∑ n ∈ Finset.range N, Real.cos (((n + 1 : ℕ) : ℝ) * x) / ((n + 1 : ℕ) : ℝ))
      atTop (𝓝 (-Real.log (2 * Real.sin (x / 2)))) := by
  have hmain := tendsto_sum_zpow_div_neg_log (x := x) hx₀ hx₁
  have hRe : Tendsto (fun N : ℕ ↦ (∑ n ∈ Finset.range N,
        Complex.exp (x * Complex.I) ^ (n + 1) / ((n + 1 : ℕ) : ℂ)).re)
      atTop (𝓝 ((-Complex.log (1 - Complex.exp (x * Complex.I))).re)) := by
    exact (Complex.continuous_re.tendsto (-Complex.log (1 - Complex.exp (x * Complex.I)))).comp
      hmain
  have hPeq : (fun N : ℕ ↦ (∑ n ∈ Finset.range N,
        Complex.exp (x * Complex.I) ^ (n + 1) / ((n + 1 : ℕ) : ℂ)).re) =
      (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
        Real.cos (((n + 1 : ℕ) : ℝ) * x) / ((n + 1 : ℕ) : ℝ)) := by
    funext N
    rw [re_sum_eq_sum_re]
    apply Finset.sum_congr rfl
    intro n hn
    rw [re_div_natCast, re_pow_exp_mul_I]
  have hRe' : Tendsto (fun N : ℕ ↦
        ∑ n ∈ Finset.range N, Real.cos (((n + 1 : ℕ) : ℝ) * x) / ((n + 1 : ℕ) : ℝ))
      atTop (𝓝 ((-Complex.log (1 - Complex.exp (x * Complex.I))).re)) := by
    rwa [hPeq] at hRe
  have hlimv : (-Complex.log (1 - Complex.exp (x * Complex.I))).re =
      -Real.log (2 * Real.sin (x / 2)) := by
    rw [Complex.neg_re, log_one_sub_exp_mul_I_re hx₀ hx₁]
  rwa [hlimv] at hRe'

/-! ## §3. Формы с периодом 2π (x ∈ (0,1)) — эквивалент исходной формулировки КИРПИЧ -/

/-- (S1-форма КИРПИЧ) `Σ_{n=1}^{∞} sin(2πnx)/n = π·(1/2 − x)` для `x ∈ (0, 1)`. -/
theorem sin_two_pi_mul_div_n_tendsto {x : ℝ} (hx₀ : 0 < x) (hx₁ : x < 1) :
    Tendsto (fun N : ℕ ↦
        ∑ n ∈ Finset.range N,
          Real.sin (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * x) / ((n + 1 : ℕ) : ℝ))
      atTop (𝓝 (Real.pi * (1 / 2 - x))) := by
  have hx₂ : 0 < 2 * Real.pi * x := by
    have hπ : 0 < Real.pi := Real.pi_pos
    nlinarith
  have hx₃ : 2 * Real.pi * x < 2 * Real.pi := by
    have hπ : 0 < Real.pi := Real.pi_pos
    nlinarith
  have hmain := sin_div_n_tendsto (x := 2 * Real.pi * x) hx₂ hx₃
  convert hmain using 1
  · funext N
    apply Finset.sum_congr rfl
    intro n hn
    congr 1
    ring
  · ring

/-- (S2-форма КИРПИЧ) `Σ_{n=1}^{∞} cos(2πnx)/n = −log(2·sin(πx))` для `x ∈ (0, 1)`. -/
theorem cos_two_pi_mul_div_n_tendsto {x : ℝ} (hx₀ : 0 < x) (hx₁ : x < 1) :
    Tendsto (fun N : ℕ ↦
        ∑ n ∈ Finset.range N,
          Real.cos (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * x) / ((n + 1 : ℕ) : ℝ))
      atTop (𝓝 (-Real.log (2 * Real.sin (Real.pi * x)))) := by
  have hx₂ : 0 < 2 * Real.pi * x := by
    have hπ : 0 < Real.pi := Real.pi_pos
    nlinarith
  have hx₃ : 2 * Real.pi * x < 2 * Real.pi := by
    have hπ : 0 < Real.pi := Real.pi_pos
    nlinarith
  have hmain := cos_div_n_tendsto (x := 2 * Real.pi * x) hx₂ hx₃
  convert hmain using 1
  · funext N
    apply Finset.sum_congr rfl
    intro n hn
    congr 1
    ring
  · congr 1
    congr 1
    ring

/-! ## §4. #check-протокол: что ЕСТЬ в mathlib @5aedf732 (все #check ниже проходят) -/

-- Степенной ряд логарифма на |z| < 1 (Mathlib/Analysis/SpecialFunctions/Complex/LogBounds.lean)
#check Complex.hasSum_taylorSeries_neg_log
-- Теорема Абеля для комплексных степенных рядов (Mathlib/Analysis/Complex/AbelLimit.lean)
#check Complex.tendsto_tsum_powerSeries_nhdsWithin_lt
#check Complex.tendsto_tsum_powerSeries_nhdsWithin_stolzCone
-- Признак Дирихле (Mathlib/Analysis/SpecificLimits/Normed.lean)
#check Antitone.cauchySeq_series_mul_of_tendsto_zero_of_bounded
-- Полнота ⟹ существование предела частичных сумм
#check cauchySeq_tendsto_of_complete
-- Главная ветвь логарифма
#check Complex.log_exp
#check Complex.log_ofReal_mul
#check Complex.log_im
#check Complex.log_re
#check ContinuousAt.clog
#check Complex.mem_slitPlane_iff
-- Формула Эйлера exp(iθ) = cos θ + i·sin θ и следствия
#check Complex.exp_mul_I
#check Complex.ofReal_cos
#check Complex.ofReal_sin

-- Проверка формулировок (наши теоремы):
#check FourierSeries.sin_div_n_tendsto
#check FourierSeries.cos_div_n_tendsto
#check FourierSeries.sin_two_pi_mul_div_n_tendsto
#check FourierSeries.cos_two_pi_mul_div_n_tendsto

end FourierSeries
