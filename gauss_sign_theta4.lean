import gauss_sign_theta3

/-!
# gauss_sign_theta4.lean — C3a-ФИНАЛ-2: сборка знака гауссовой суммы (ШАГИ 3–6)

Продолжение `gauss_sign_theta3.lean` (namespace `GaussSignTheta4`). Цель —
`GaussSums.signGoalG_oneModFour` (G = √p при p % 4 = 1) и
`GaussSums.signGoalG_threeModFour` (G = i·√p при p % 4 = 3), G = quadraticGaussSum p.

Математика (τ_t = 2/p + i·t, η_t = −1/τ_t, δ_t = im η_t, w_t = −p/2 + i·δ_t):
* §3 «горизонтальная поправка»: |θ(η_t) − θ(w_t)| ≤ (16/π)·|η_t−w_t|/δ_t² (оценка
  ‖θ(z)−θ(w)‖ ≤ Σ_n ‖…‖ ≤ 2π|c|·Σ_n (n+1)²e^{−πδ(n+1)²} через ‖e^{ix}−1‖ ≤ 2|x|,
  хвост Σ_n n²e^{−πδn²} ≤ (2/(πδ))² из x·e^{−x} ≤ 1 и геометрической суммы);
  **√t·(θ(η_t) − θ(w_t)) → 0** (следствие точных формул |η_t−w_t|/δ_t² = (4+p²t²)/(2p));
* √t·θ(η_t) → (1 + e^{−iπp/2})/p (√t = √(t/δ_t)·√δ_t, √(t/δ_t) → 2/p,
  `GaussSignTheta3.thetaModFourLimit_of_pos` + поправка);
* §4 ФУ-перенос: √t·θ(τ_t) = (−i·τ_t)^{−1/2}·√t·θ(η_t)
  (`GaussSignTheta.jacobiTheta_functional_equation_complex`); сравнение пределов с
  `GaussSignTheta2.thetaGaussLimit_of_pos` даёт
  **gaussSumZ p = (−2i/p)^{−1/2}·(1 + e^{−iπp/2})**;
* §5 значение (−2i/p)^{−1/2} = √p·(1+i)/2 (через `Complex.log_ofReal_mul`/`log_neg_I`/`cpow_def_of_ne_zero`)
  и e^{−iπp/2} = −i (p ≡ 1 (mod 4)) / = i (p ≡ 3 (mod 4)); отсюда
  gaussSumZ p = √p (p ≡ 1) / i·√p (p ≡ 3);
* §6 мост `quadraticGaussSum_eq_gaussSumZ` ⟹ `signGoalG_oneModFour`/`signGoalG_threeModFour`
  (теоремы Гаусса 1801; 0 sorry/axiom/admit/unsafe; rc = 0).
-/

noncomputable section

open Complex Real Filter Topology Finset
open scoped Real Topology ComplexConjugate

namespace GaussSignTheta4

open GaussSignTheta

/-! ## §1. Базовые вещественные оценки -/

/-- ‖e^{ix} − 1‖ ≤ 2|x| (из `Complex.norm_exp_sub_one_le` при |x| ≤ 1 и ‖e^{ix}‖ = 1 иначе). -/
lemma exp_im_sub_one_le_two (x : ℝ) : ‖cexp (I * (x : ℂ)) - 1‖ ≤ 2 * |x| := by
  by_cases hx : |x| ≤ 1
  · have hb := Complex.norm_exp_sub_one_le (x := I * (x : ℂ)) (by simpa using hx)
    simpa [mul_assoc] using hb
  · have hx1 : 1 ≤ |x| := le_of_not_ge hx
    calc
      ‖cexp (I * (x : ℂ)) - 1‖ ≤ ‖cexp (I * (x : ℂ))‖ + ‖1‖ := norm_sub_le _ _
      _ = 2 := by norm_num
      _ ≤ 2 * |x| := by nlinarith [hx1]

/-- y·e^{−y} ≤ 1 для всех y (из e^{y} ≥ 1 + y). -/
lemma mul_exp_neg_le_one (y : ℝ) : y * rexp (-y) ≤ 1 := by
  have h : y ≤ rexp y := by
    calc y ≤ 1 + y := by linarith
    _ ≤ rexp y := by simpa [add_comm] using Real.add_one_le_exp y
  have hye : 0 < rexp y := Real.exp_pos y
  rw [Real.exp_neg]
  rw [← div_eq_mul_inv]
  rw [div_le_iff₀ hye]
  simpa using h

/-- x·e^{−ax} ≤ (2/a)·e^{−ax/2} (x ≥ 0, a > 0) — «супремум-трюк»: x·e^{−ax} =
(2/a)·y·e^{−2y} с y = ax/2, и y·e^{−y} ≤ 1. -/
lemma mul_exp_neg_half_le (a x : ℝ) (ha : 0 < a) (hx : 0 ≤ x) :
    x * rexp (-(a * x)) ≤ (2 / a) * rexp (-(a * x / 2)) := by
  let y : ℝ := a * x / 2
  have hy : 0 ≤ y := by dsimp [y]; positivity
  have hmain : y * rexp (-y) ≤ 1 := mul_exp_neg_le_one y
  have hye : 0 ≤ rexp (-y) := (Real.exp_pos (-y)).le
  have h1 : y * rexp (-(a * x)) ≤ rexp (-(a * x / 2)) := by
    have h4 : rexp (-(a * x)) = rexp (-(a * x / 2)) * rexp (-(a * x / 2)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have h2 : y * rexp (-y) * rexp (-y) ≤ rexp (-y) := by
      simpa using (mul_le_mul_of_nonneg_right hmain hye)
    calc
      y * rexp (-(a * x)) = y * (rexp (-(a * x / 2)) * rexp (-(a * x / 2))) := by rw [h4]
      _ = y * rexp (-y) * rexp (-y) := by dsimp [y]; ring
      _ ≤ rexp (-y) := h2
      _ = rexp (-(a * x / 2)) := by dsimp [y]
  calc
    x * rexp (-(a * x)) = (2 / a) * (y * rexp (-(a * x))) := by
      dsimp [y]
      field_simp [ha.ne']
    _ ≤ (2 / a) * rexp (-(a * x / 2)) := by
      exact mul_le_mul_of_nonneg_left h1 (by positivity)

/-- e^{(1/2)·log x} = √x (x > 0). -/
lemma exp_log_half_sqrt {x : ℝ} (hx : 0 < x) : rexp ((1 / 2) * Real.log x) = Real.sqrt x := by
  have hpos : 0 < rexp ((1 / 2) * Real.log x) := Real.exp_pos _
  symm
  rw [Real.sqrt_eq_iff_mul_self_eq_of_pos hpos]
  rw [← Real.exp_add]
  have harg : (1 / 2) * Real.log x + (1 / 2) * Real.log x = Real.log x := by ring
  rw [harg, Real.exp_log hx]

/-- log(2/p) = −log(p/2) (p > 0). -/
lemma log_two_div_neg {p : ℝ} (hp0 : 0 < p) : Real.log (2 / p) = -Real.log (p / 2) := by
  have h : (2 / p : ℝ)⁻¹ = p / 2 := by field_simp [hp0.ne']
  calc
    Real.log (2 / p) = -Real.log ((2 / p : ℝ)⁻¹) := by
      rw [Real.log_inv]
      ring
    _ = -Real.log (p / 2) := by rw [h]

/-- e^{−y}/(1 − e^{−y}) ≤ 1/y (y > 0): 1 − e^{−y} ≥ y·e^{−y} ⟸ 1 + y ≤ e^y. -/
lemma exp_neg_ratio_le_one_div (y : ℝ) (hy : 0 < y) : rexp (-y) / (1 - rexp (-y)) ≤ 1 / y := by
  have hx1 : rexp (-y) < 1 := exp_lt_one_iff.mpr (neg_lt_zero.mpr hy)
  have hden : 0 < 1 - rexp (-y) := sub_pos.mpr hx1
  have h1 : rexp (-y) * (1 + y) ≤ 1 := by
    calc
      rexp (-y) * (1 + y) = (1 + y) / rexp y := by
        rw [Real.exp_neg]
        field_simp [Real.exp_ne_zero y]
      _ ≤ 1 := by
        rw [div_le_iff₀ (Real.exp_pos y)]
        linarith [Real.add_one_le_exp y]
  rw [div_le_iff₀ hden]
  rw [show 1 / y * (1 - rexp (-y)) = (1 - rexp (-y)) / y by field_simp [hy.ne']]
  rw [le_div_iff₀ hy]
  nlinarith [h1]

/-- геометрическая сумма x^{n+1} (0 ≤ x < 1). -/
lemma geom_succ_hasSum (x : ℝ) (h0 : 0 ≤ x) (h1 : x < 1) :
    HasSum (fun n : ℕ => x ^ (n + 1)) (x / (1 - x)) := by
  simpa [pow_succ', div_eq_mul_inv] using (hasSum_geometric_of_lt_one h0 h1).mul_left x

/-! ## §2. Точки η_t, w_t, δ_t и их формулы -/

/-- δ_t = im η_t: p²t/(4 + p²t²). -/
def delta (p : ℕ) (t : ℝ) : ℝ :=
  (p : ℝ) ^ 2 * t / (4 + (p : ℝ) ^ 2 * t ^ 2)

/-- «горизонтальный партнёр» η_t: w_t = −p/2 + i·δ_t (та же мнимая часть δ_t). -/
def sPoint (p : ℕ) (t : ℝ) : ℂ :=
  -(p : ℂ) / 2 + I * (delta p t : ℂ)

/-- сдвиг по вещественной оси: c_t = Re η_t + p/2 = p³t²/(2(4 + p²t²)) = |η_t − w_t|. -/
def cVal (p : ℕ) (t : ℝ) : ℝ :=
  (p : ℝ) ^ 3 * t ^ 2 / (2 * (4 + (p : ℝ) ^ 2 * t ^ 2))

/-- знаменатели 4 + p²t² ≠ 0. -/
lemma denom_ne_zero (p : ℕ) (t : ℝ) : 4 + (p : ℝ) ^ 2 * t ^ 2 ≠ 0 := by positivity

/-- im θTauS p t = δ_t. -/
lemma thetaTauS_im_eq_delta (p : ℕ) (hp0 : 0 < p) (t : ℝ) :
    (thetaTauS p t).im = delta p t := by
  rw [GaussSignTheta3.thetaTauS_im_formula p hp0 t]
  rfl

/-- re sPoint p t = −p/2. -/
lemma sPoint_re (p : ℕ) (t : ℝ) : (sPoint p t).re = -(p : ℝ) / 2 := by
  unfold sPoint
  rw [Complex.add_re]
  have h1 : (I * (delta p t : ℂ)).re = 0 := by
    rw [mul_comm I ((delta p t : ℂ)), Complex.mul_I_re]
    simp
  rw [h1, add_zero]
  have hc : (p : ℂ) = (((p : ℝ) : ℂ)) := by rfl
  rw [hc]
  have hdiv : (-(((p : ℝ) : ℂ)) / 2) = (((-(p : ℝ) / 2) : ℝ) : ℂ) := by
    simpa [Complex.ofReal_div]
  rw [hdiv]
  rfl

/-- im sPoint p t = δ_t. -/
lemma sPoint_im (p : ℕ) (t : ℝ) : (sPoint p t).im = delta p t := by
  unfold sPoint
  rw [Complex.add_im]
  rw [mul_comm I ((delta p t : ℂ)), Complex.mul_I_im]
  rw [GaussSignTheta3.im_neg_nat_div_two p, zero_add, Complex.ofReal_re]

/-- δ_t > 0 при t > 0. -/
lemma delta_pos (p : ℕ) (hp0 : 0 < p) {t : ℝ} (ht : 0 < t) : 0 < delta p t := by
  have hp : 0 < (p : ℝ) := by exact_mod_cast hp0
  unfold delta
  have hnum : 0 < (p : ℝ) ^ 2 * t := mul_pos (sq_pos_of_ne_zero hp.ne') ht
  have hden : 0 < 4 + (p : ℝ) ^ 2 * t ^ 2 := by positivity
  exact div_pos hnum hden

/-- c_t ≥ 0. -/
lemma cVal_nonneg (p : ℕ) (hp0 : 0 < p) (t : ℝ) : 0 ≤ cVal p t := by
  have hp : 0 ≤ (p : ℝ) := by exact_mod_cast (le_of_lt hp0)
  unfold cVal
  have hnum : 0 ≤ (p : ℝ) ^ 3 * t ^ 2 := by
    rw [show (p : ℝ) ^ 3 * t ^ 2 = (p : ℝ) * ((p : ℝ) ^ 2 * t ^ 2) by ring]
    exact mul_nonneg hp (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have hden : 0 < 2 * (4 + (p : ℝ) ^ 2 * t ^ 2) := by positivity
  exact div_nonneg hnum hden.le

/-- η_t = w_t + (c_t : ℂ) (разность чисто вещественная). -/
lemma eta_eq_sPoint_add_cVal (p : ℕ) (hp0 : 0 < p) (t : ℝ) :
    thetaTauS p t = sPoint p t + (cVal p t : ℂ) := by
  apply Complex.ext
  · have hre := GaussSignTheta3.thetaTauS_re_formula p hp0 t
    have hre' : (sPoint p t).re + (cVal p t : ℂ).re = -2 * (p : ℝ) / (4 + (p : ℝ) ^ 2 * t ^ 2) := by
      rw [sPoint_re, Complex.ofReal_re]
      unfold cVal
      field_simp [denom_ne_zero p t, hp0.ne']
      ring
    rw [Complex.add_re, hre']
    exact hre
  · rw [Complex.add_im, Complex.ofReal_im, thetaTauS_im_eq_delta p hp0 t, sPoint_im]
    rw [add_zero]

/-- |η_t − w_t| = c_t. -/
lemma eta_sub_sPoint_norm_eq (p : ℕ) (hp0 : 0 < p) (t : ℝ) :
    ‖thetaTauS p t - sPoint p t‖ = cVal p t := by
  have h : thetaTauS p t - sPoint p t = (cVal p t : ℂ) := by
    rw [eta_eq_sPoint_add_cVal p hp0 t]
    ring
  have hc : 0 ≤ cVal p t := cVal_nonneg p hp0 t
  calc
    ‖thetaTauS p t - sPoint p t‖ = ‖(cVal p t : ℂ)‖ := by rw [h]
    _ = |cVal p t| := by simpa [Real.norm_eq_abs] using (Complex.norm_real (cVal p t))
    _ = cVal p t := abs_of_nonneg hc

/-- c_t = δ_t²·(4 + p²t²)/(2p) (точное тождество). -/
lemma cVal_eq_delta_sq_mul (p : ℕ) (hp0 : 0 < p) (t : ℝ) :
    cVal p t = (delta p t) ^ 2 * (4 + (p : ℝ) ^ 2 * t ^ 2) / (2 * (p : ℝ)) := by
  unfold cVal delta
  field_simp [denom_ne_zero p t, hp0.ne']

/-- √t = √(t/δ)·√δ при δ > 0, t ≥ 0. -/
lemma sqrt_mul_ratio (t δ : ℝ) (ht : 0 ≤ t) (hδ : 0 < δ) :
    Real.sqrt t = Real.sqrt (t / δ) * Real.sqrt δ := by
  have hq : 0 ≤ t / δ := div_nonneg ht hδ.le
  have hm := Real.sqrt_mul hq δ
  have harg : (t / δ) * δ = t := by field_simp [hδ.ne']
  calc
    Real.sqrt t = Real.sqrt ((t / δ) * δ) := by rw [harg]
    _ = Real.sqrt (t / δ) * Real.sqrt δ := hm

/-- δ_t → 0 при t → 0. -/
lemma tendsto_delta_zero (p : ℕ) : Tendsto (fun t : ℝ => delta p t) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
  have hnum : Tendsto (fun t : ℝ => t * (p : ℝ) ^ 2) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).mul (tendsto_const_nhds (x := (p : ℝ) ^ 2))
  have hnum' : Tendsto (fun t : ℝ => (p : ℝ) ^ 2 * t) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    simpa [mul_comm] using hnum
  have hsq : Tendsto (fun t : ℝ => t ^ 2) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    have hss : Tendsto (fun t : ℝ => t * t) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).mul (tendsto_id (x := 𝓝 (0 : ℝ)))
    simpa [pow_two] using hss
  have hnum2 : Tendsto (fun t : ℝ => (p : ℝ) ^ 2 * t ^ 2) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    have hq : Tendsto (fun t : ℝ => t ^ 2 * (p : ℝ) ^ 2) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      simpa using hsq.mul (tendsto_const_nhds (x := (p : ℝ) ^ 2))
    simpa [mul_comm] using hq
  have hden : Tendsto (fun t : ℝ => 4 + (p : ℝ) ^ 2 * t ^ 2) (𝓝 (0 : ℝ)) (𝓝 (4 : ℝ)) := by
    simpa using (tendsto_const_nhds (x := (4 : ℝ))).add hnum2
  have hinv : Tendsto (fun t : ℝ => (4 + (p : ℝ) ^ 2 * t ^ 2)⁻¹) (𝓝 (0 : ℝ)) (𝓝 ((4 : ℝ)⁻¹)) := by
    simpa using hden.inv₀ (by norm_num : (4 : ℝ) ≠ 0)
  have hm : Tendsto (fun t : ℝ => (p : ℝ) ^ 2 * t * (4 + (p : ℝ) ^ 2 * t ^ 2)⁻¹)
      (𝓝 (0 : ℝ)) (𝓝 ((0 : ℝ) * (4 : ℝ)⁻¹)) :=
    hnum'.mul hinv
  have hd : Tendsto (fun t : ℝ => (p : ℝ) ^ 2 * t / (4 + (p : ℝ) ^ 2 * t ^ 2))
      (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    simpa [div_eq_mul_inv] using hm
  simpa [delta] using hd

/-- δ_t → 0⁺ при t → 0⁺. -/
lemma tendsto_delta_nhdsGT (p : ℕ) (hp0 : 0 < p) :
    Tendsto (fun t : ℝ => delta p t) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
  rw [tendsto_nhdsWithin_iff]
  constructor
  · exact (tendsto_delta_zero p).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)) (a := (0 : ℝ))] with t ht
    exact delta_pos p hp0 ht

/-- √t → 0 при t → 0⁺. -/
lemma tendsto_sqrt_nhdsGT_zero : Tendsto (fun t : ℝ => Real.sqrt t) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
  simpa using (Real.continuous_sqrt.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds

/-! ## §3. Члены ряда θ(τ) = Σ'_n e^{πi(n+1)²τ} -/

/-- норма члена: ‖e^{πiN²z}‖ = e^{−π·im z·N²}, N = n+1. -/
lemma natTerm_norm (z : ℂ) (n : ℕ) :
    ‖cexp (π * I * (((n : ℂ) + 1) ^ 2) * z)‖ =
      rexp (-π * z.im * (((n : ℝ) + 1) ^ 2)) := by
  rw [Complex.norm_exp]
  congr 1
  have hre : (π * I * (((n : ℂ) + 1) ^ 2) * z).re =
      -π * z.im * (((n : ℝ) + 1) ^ 2) := by
    rw [(by push_cast; ring : (π * I * (((n : ℂ) + 1) ^ 2) * z : ℂ) =
        (π * (((n : ℝ) + 1) ^ 2) : ℝ) * (z * I))]
    rw [re_ofReal_mul, mul_I_re]
    ring
  exact hre

/-- e^{a} − e^{b} = e^{b}(e^{a−b} − 1). -/
lemma cexp_sub_factor (a b : ℂ) : cexp a - cexp b = cexp b * (cexp (a - b) - 1) := by
  calc
    cexp a - cexp b = cexp (b + (a - b)) - cexp b := by congr 1; ring
    _ = cexp b * cexp (a - b) - cexp b := by rw [Complex.exp_add]
    _ = cexp b * (cexp (a - b) - 1) := by ring

/-- чисто мнимый показатель сдвига: π·i·N²·c = i·(π·c·N²) (c : ℝ). -/
lemma natTerm_shift_exp_eq (n : ℕ) (c : ℝ) :
    cexp (π * I * (((n : ℂ) + 1) ^ 2) * (c : ℂ)) =
      cexp (I * (((π * c * (((n : ℝ) + 1) ^ 2)) : ℝ) : ℂ)) := by
  congr 1
  push_cast
  ring_nf

/-- поточечная оценка разности членов: ‖e^{πiN²(u+c)} − e^{πiN²u}‖ ≤ (2πc)·N²·e^{−π·im u·N²}. -/
lemma natTerm_sub_norm_le {u : ℂ} {δ : ℝ} (hu : u.im = δ) (c : ℝ) (hc : 0 ≤ c) (n : ℕ) :
    ‖cexp (π * I * (((n : ℂ) + 1) ^ 2) * (u + (c : ℂ))) -
        cexp (π * I * (((n : ℂ) + 1) ^ 2) * u)‖
      ≤ (2 * π * c) * ((((n : ℝ) + 1) ^ 2) * rexp (-π * δ * (((n : ℝ) + 1) ^ 2))) := by
  have hfac : cexp (π * I * (((n : ℂ) + 1) ^ 2) * (u + (c : ℂ))) -
        cexp (π * I * (((n : ℂ) + 1) ^ 2) * u) =
      cexp (π * I * (((n : ℂ) + 1) ^ 2) * u) *
        (cexp (π * I * (((n : ℂ) + 1) ^ 2) * (c : ℂ)) - 1) := by
    have h := cexp_sub_factor (π * I * (((n : ℂ) + 1) ^ 2) * (u + (c : ℂ)))
      (π * I * (((n : ℂ) + 1) ^ 2) * u)
    calc
      cexp (π * I * (((n : ℂ) + 1) ^ 2) * (u + (c : ℂ))) -
            cexp (π * I * (((n : ℂ) + 1) ^ 2) * u)
          = cexp (π * I * (((n : ℂ) + 1) ^ 2) * u) *
              (cexp (π * I * (((n : ℂ) + 1) ^ 2) * (u + (c : ℂ)) -
                π * I * (((n : ℂ) + 1) ^ 2) * u) - 1) := h
      _ = cexp (π * I * (((n : ℂ) + 1) ^ 2) * u) *
            (cexp (π * I * (((n : ℂ) + 1) ^ 2) * (c : ℂ)) - 1) := by
            congr 1
            ring
  rw [hfac]
  calc
    ‖cexp (π * I * (((n : ℂ) + 1) ^ 2) * u) *
        (cexp (π * I * (((n : ℂ) + 1) ^ 2) * (c : ℂ)) - 1)‖
        ≤ ‖cexp (π * I * (((n : ℂ) + 1) ^ 2) * u)‖ *
            ‖cexp (π * I * (((n : ℂ) + 1) ^ 2) * (c : ℂ)) - 1‖ := by
          rw [norm_mul]
    _ = rexp (-π * δ * (((n : ℝ) + 1) ^ 2)) *
            ‖cexp (π * I * (((n : ℂ) + 1) ^ 2) * (c : ℂ)) - 1‖ := by
          rw [natTerm_norm u n, hu]
    _ ≤ rexp (-π * δ * (((n : ℝ) + 1) ^ 2)) * (2 * π * c * (((n : ℝ) + 1) ^ 2)) := by
          have hb : ‖cexp (π * I * (((n : ℂ) + 1) ^ 2) * (c : ℂ)) - 1‖ ≤
              2 * π * c * (((n : ℝ) + 1) ^ 2) := by
            have hx0 : 0 ≤ π * c * (((n : ℝ) + 1) ^ 2) := by positivity
            calc
              ‖cexp (π * I * (((n : ℂ) + 1) ^ 2) * (c : ℂ)) - 1‖
                  = ‖cexp (I * (((π * c * (((n : ℝ) + 1) ^ 2)) : ℝ) : ℂ)) - 1‖ := by
                    rw [natTerm_shift_exp_eq n c]
              _ ≤ 2 * |π * c * (((n : ℝ) + 1) ^ 2)| := by
                    exact exp_im_sub_one_le_two (π * c * (((n : ℝ) + 1) ^ 2))
              _ = 2 * π * c * (((n : ℝ) + 1) ^ 2) := by
                    rw [abs_of_nonneg hx0]
                    ring
          exact mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le
    _ = (2 * π * c) * ((((n : ℝ) + 1) ^ 2) * rexp (-π * δ * (((n : ℝ) + 1) ^ 2))) := by ring

/-! ## §4. Хвосты рядов -/

/-- Σ_{n≥0} ((n:ℝ)+1)²·e^{−πδ(n+1)²} (хвост с весом n²). -/
def sqTail (δ : ℝ) : ℝ :=
  ∑' n : ℕ, ((n : ℝ) + 1) ^ 2 * rexp (-π * δ * (((n : ℝ) + 1) ^ 2))

/-- Σ_{n≥0} e^{−πδ(n+1)²/2}. -/
def halfTail (δ : ℝ) : ℝ :=
  ∑' n : ℕ, rexp (-π * δ * (((n : ℝ) + 1) ^ 2) / 2)

/-- поточечная геометрическая граница halfTail-членов: e^{−πδN²/2} ≤ (e^{−πδ/2})^{n+1}. -/
lemma halfTail_term_le (δ : ℝ) (hδ : 0 < δ) (n : ℕ) :
    rexp (-π * δ * (((n : ℝ) + 1) ^ 2) / 2) ≤ rexp (-π * δ / 2) ^ (n + 1) := by
  have hN : ((n : ℝ) + 1) ^ 2 ≥ (n : ℝ) + 1 := by
    have hs : 1 ≤ (n : ℝ) + 1 := by
      have hn : 0 ≤ (n : ℝ) := by exact_mod_cast Nat.zero_le n
      nlinarith
    have hm : ((n : ℝ) + 1) * 1 ≤ ((n : ℝ) + 1) * ((n : ℝ) + 1) := by
      exact mul_le_mul_of_nonneg_left hs (by positivity)
    nlinarith [hm]
  have harg : -π * δ * (((n : ℝ) + 1) ^ 2) / 2 ≤ -π * δ * ((n : ℝ) + 1) / 2 := by
    have hδ0 : 0 ≤ π * δ / 2 := by positivity
    calc
      -π * δ * (((n : ℝ) + 1) ^ 2) / 2 = (π * δ / 2) * (-(((n : ℝ) + 1) ^ 2)) := by ring
      _ ≤ (π * δ / 2) * (-((n : ℝ) + 1)) := by
        exact mul_le_mul_of_nonneg_left (by linarith [hN]) hδ0
      _ = -π * δ * ((n : ℝ) + 1) / 2 := by ring
  rw [← Real.exp_nat_mul (-π * δ / 2) (n + 1)]
  rw [Real.exp_le_exp]
  calc
    -π * δ * (((n : ℝ) + 1) ^ 2) / 2 ≤ -π * δ * ((n : ℝ) + 1) / 2 := harg
    _ = ↑(n + 1) * (-π * δ / 2) := by push_cast; ring

/-- мостик форм: «супремум-трюк» для членов sqTail: N²e^{−πδN²} ≤ (2/(πδ))·e^{−πδN²/2}. -/
lemma sqTerm_le_halfTerm (δ : ℝ) (hδ : 0 < δ) (n : ℕ) :
    ((n : ℝ) + 1) ^ 2 * rexp (-π * δ * (((n : ℝ) + 1) ^ 2)) ≤
      (2 / (π * δ)) * rexp (-π * δ * (((n : ℝ) + 1) ^ 2) / 2) := by
  have hb := mul_exp_neg_half_le (π * δ) (((n : ℝ) + 1) ^ 2) (by positivity) (sq_nonneg _)
  have h1 : rexp (-π * δ * (((n : ℝ) + 1) ^ 2)) =
      rexp (-((π * δ) * (((n : ℝ) + 1) ^ 2))) := by
    congr 1
    ring
  have h2 : rexp (-π * δ * (((n : ℝ) + 1) ^ 2) / 2) =
      rexp (-(((π * δ) * (((n : ℝ) + 1) ^ 2)) / 2)) := by
    congr 1
    ring
  calc
    ((n : ℝ) + 1) ^ 2 * rexp (-π * δ * (((n : ℝ) + 1) ^ 2))
        = ((n : ℝ) + 1) ^ 2 * rexp (-((π * δ) * (((n : ℝ) + 1) ^ 2))) := by rw [h1]
    _ ≤ (2 / (π * δ)) * rexp (-(((π * δ) * (((n : ℝ) + 1) ^ 2)) / 2)) := hb
    _ = (2 / (π * δ)) * rexp (-π * δ * (((n : ℝ) + 1) ^ 2) / 2) := by rw [h2]

/-- halfTail-ряд суммируем. -/
lemma halfTail_term_summable (δ : ℝ) (hδ : 0 < δ) :
    Summable (fun n : ℕ => rexp (-π * δ * (((n : ℝ) + 1) ^ 2) / 2)) := by
  have hx0 : 0 ≤ rexp (-π * δ / 2) := (Real.exp_pos _).le
  have hx1 : rexp (-π * δ / 2) < 1 := exp_lt_one_iff.mpr
    (div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_lt_zero.mpr pi_pos) hδ) (by norm_num))
  have hgeom : Summable (fun n : ℕ => rexp (-π * δ / 2) ^ (n + 1)) :=
    (geom_succ_hasSum (rexp (-π * δ / 2)) hx0 hx1).summable
  exact Summable.of_nonneg_of_le (fun n => (Real.exp_pos _).le) (halfTail_term_le δ hδ) hgeom

/-- halfTail δ ≤ 2/(πδ): геометрическая сумма + e^{−y}/(1−e^{−y}) ≤ 1/y. -/
lemma halfTail_le (δ : ℝ) (hδ : 0 < δ) : halfTail δ ≤ 2 / (π * δ) := by
  have hx0 : 0 ≤ rexp (-π * δ / 2) := (Real.exp_pos _).le
  have hx1 : rexp (-π * δ / 2) < 1 := exp_lt_one_iff.mpr
    (div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_lt_zero.mpr pi_pos) hδ) (by norm_num))
  have hg : HasSum (fun n : ℕ => rexp (-π * δ / 2) ^ (n + 1))
      (rexp (-π * δ / 2) / (1 - rexp (-π * δ / 2))) :=
    geom_succ_hasSum (rexp (-π * δ / 2)) hx0 hx1
  have hle : (∑' n : ℕ, rexp (-π * δ * (((n : ℝ) + 1) ^ 2) / 2)) ≤
      ∑' n : ℕ, rexp (-π * δ / 2) ^ (n + 1) :=
    Summable.tsum_mono (halfTail_term_summable δ hδ) hg.summable (halfTail_term_le δ hδ)
  have hy : 0 < π * δ / 2 := by positivity
  have hr := exp_neg_ratio_le_one_div (π * δ / 2) hy
  have he : rexp (-π * δ / 2) = rexp (-(π * δ / 2)) := by
    congr 1
    ring
  calc
    halfTail δ ≤ ∑' n : ℕ, rexp (-π * δ / 2) ^ (n + 1) := by simpa [halfTail] using hle
    _ = rexp (-π * δ / 2) / (1 - rexp (-π * δ / 2)) := hg.tsum_eq
    _ ≤ 1 / (π * δ / 2) := by
      rw [he]
      exact hr
    _ = 2 / (π * δ) := by field_simp [show π * δ ≠ 0 by positivity]

/-- sqTail-члены суммируемы. -/
lemma sqTail_term_summable (δ : ℝ) (hδ : 0 < δ) :
    Summable (fun n : ℕ => ((n : ℝ) + 1) ^ 2 * rexp (-π * δ * (((n : ℝ) + 1) ^ 2))) := by
  have hb : Summable (fun n : ℕ => (2 / (π * δ)) * rexp (-π * δ * (((n : ℝ) + 1) ^ 2) / 2)) :=
    Summable.mul_left (2 / (π * δ)) (halfTail_term_summable δ hδ)
  exact Summable.of_nonneg_of_le (fun n => by positivity) (sqTerm_le_halfTerm δ hδ) hb

/-- sqTail δ ≤ (2/(πδ))²: супремум-трюк + halfTail-граница. -/
lemma sqTail_le (δ : ℝ) (hδ : 0 < δ) : sqTail δ ≤ (2 / (π * δ)) * (2 / (π * δ)) := by
  have hb : Summable (fun n : ℕ => (2 / (π * δ)) * rexp (-π * δ * (((n : ℝ) + 1) ^ 2) / 2)) :=
    Summable.mul_left (2 / (π * δ)) (halfTail_term_summable δ hδ)
  have hle : sqTail δ ≤ ∑' n : ℕ, (2 / (π * δ)) * rexp (-π * δ * (((n : ℝ) + 1) ^ 2) / 2) := by
    have hm := Summable.tsum_mono (sqTail_term_summable δ hδ) hb (sqTerm_le_halfTerm δ hδ)
    simpa [sqTail] using hm
  calc
    sqTail δ ≤ ∑' n : ℕ, (2 / (π * δ)) * rexp (-π * δ * (((n : ℝ) + 1) ^ 2) / 2) := hle
    _ = (2 / (π * δ)) * halfTail δ := by rw [tsum_mul_left]; rfl
    _ ≤ (2 / (π * δ)) * (2 / (π * δ)) := by
      exact mul_le_mul_of_nonneg_left (halfTail_le δ hδ) (by positivity)

/-! ## §5. Горизонтальная поправка: ‖θ(u+c) − θ(u)‖ ≤ (4π)·c·sqTail(im u) -/

/-- ‖θ(u+c) − θ(u)‖ ≤ (4π)·c·sqTail(im u) при c ≥ 0. -/
lemma jacobiTheta_shift_norm_le {u : ℂ} {δ : ℝ} (hδ : 0 < δ) (hu : u.im = δ) (c : ℝ)
    (hc : 0 ≤ c) :
    ‖jacobiTheta (u + (c : ℂ)) - jacobiTheta u‖ ≤ (4 * π) * c * sqTail δ := by
  have hu1 : 0 < (u + (c : ℂ)).im := by
    rw [Complex.add_im, hu]
    simpa using hδ
  let t1 : ℕ → ℂ := fun n => cexp (π * I * (((n : ℂ) + 1) ^ 2) * (u + (c : ℂ)))
  let t2 : ℕ → ℂ := fun n => cexp (π * I * (((n : ℂ) + 1) ^ 2) * u)
  let d : ℕ → ℂ := fun n => (t1 n) - (t2 n)
  have h₁ : HasSum t1 ((jacobiTheta (u + (c : ℂ)) - 1) / 2) := by
    simpa [t1] using (hasSum_nat_jacobiTheta (τ := u + (c : ℂ)) hu1)
  have h₂ : HasSum t2 ((jacobiTheta u - 1) / 2) := by
    simpa [t2] using (hasSum_nat_jacobiTheta (τ := u) (by rw [hu]; exact hδ))
  have hsub : HasSum d
      (((jacobiTheta (u + (c : ℂ)) - 1) / 2) - ((jacobiTheta u - 1) / 2)) := by
    simpa [d] using h₁.sub h₂
  have hts := hsub.tsum_eq
  have hθ : jacobiTheta (u + (c : ℂ)) - jacobiTheta u =
      2 * (∑' n : ℕ, d n) := by
    calc
      jacobiTheta (u + (c : ℂ)) - jacobiTheta u
          = 2 * (((jacobiTheta (u + (c : ℂ)) - 1) / 2) - ((jacobiTheta u - 1) / 2)) := by ring_nf
      _ = 2 * (∑' n : ℕ, d n) := by
            rw [← hts]
  have hpt : ∀ n : ℕ, ‖d n‖ ≤
      (2 * π * c) * ((((n : ℝ) + 1) ^ 2) * rexp (-π * δ * (((n : ℝ) + 1) ^ 2))) := by
    intro n
    dsimp [d, t1, t2]
    exact natTerm_sub_norm_le (u := u) (δ := δ) hu c hc n
  let b : ℕ → ℝ := fun n => (2 * π * c) * ((((n : ℝ) + 1) ^ 2) * rexp (-π * δ * (((n : ℝ) + 1) ^ 2)))
  have hsb : Summable b := by
    have hsq : Summable (fun n : ℕ => (((n : ℝ) + 1) ^ 2) *
        rexp (-π * δ * (((n : ℝ) + 1) ^ 2))) := sqTail_term_summable δ hδ
    have h1 : Summable (fun n : ℕ => (2 * π * c) * ((((n : ℝ) + 1) ^ 2) *
        rexp (-π * δ * (((n : ℝ) + 1) ^ 2)))) := Summable.mul_left (2 * π * c) hsq
    simpa [b] using h1
  have hsnorm : Summable (fun n : ℕ => ‖d n‖) := by
    refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) hpt ?_
    simpa [b] using hsb
  calc
    ‖jacobiTheta (u + (c : ℂ)) - jacobiTheta u‖
        = ‖2 * (∑' n : ℕ, d n)‖ := by rw [hθ]
    _ = 2 * ‖∑' n : ℕ, d n‖ := by
          rw [norm_mul]
          norm_num
    _ ≤ 2 * (∑' n : ℕ, ‖d n‖) := by
          exact mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hsnorm) (by norm_num)
    _ ≤ 2 * (∑' n : ℕ, b n) := by
          have hm := Summable.tsum_mono hsnorm hsb hpt
          simpa [b] using hm
    _ = (4 * π) * c * sqTail δ := by
          have htsb : (∑' n : ℕ, b n) = (2 * π * c) * sqTail δ := by
            dsimp [b]
            rw [tsum_mul_left]
            rfl
          rw [htsb]
          ring

/-- уточнённая оценка: ‖θ(u+c) − θ(u)‖ ≤ (16/(π·δ²))·c (через sqTail δ ≤ (2/(πδ))²). -/
lemma jacobiTheta_shift_norm_le_δ {u : ℂ} {δ : ℝ} (hδ : 0 < δ) (hu : u.im = δ) (c : ℝ)
    (hc : 0 ≤ c) :
    ‖jacobiTheta (u + (c : ℂ)) - jacobiTheta u‖ ≤ (16 / (π * δ ^ 2)) * c := by
  have hsq := jacobiTheta_shift_norm_le (u := u) hδ hu c hc
  have hsqT := sqTail_le δ hδ
  have h1 : (4 * π) * c * sqTail δ ≤ (4 * π) * c * ((2 / (π * δ)) * (2 / (π * δ))) := by
    exact mul_le_mul_of_nonneg_left hsqT (by positivity)
  have h2 : (4 * π) * c * ((2 / (π * δ)) * (2 / (π * δ))) = (16 / (π * δ ^ 2)) * c := by
    field_simp [pi_ne_zero, ne_of_gt hδ]
    ring
  calc
    ‖jacobiTheta (u + (c : ℂ)) - jacobiTheta u‖ ≤ (4 * π) * c * sqTail δ := hsq
    _ ≤ (4 * π) * c * ((2 / (π * δ)) * (2 / (π * δ))) := h1
    _ = (16 / (π * δ ^ 2)) * c := h2

/-! ## §6. Горизонт: √t·(θ(η_t) − θ(w_t)) → 0 и √t·θ(η_t) → (1+e^{−iπp/2})/p -/

/-- поточечная оценка: ‖√t·(θ(η_t) − θ(w_t))‖ ≤ √t·(16/π)·(4+p²t²)/(2p). -/
lemma sqrtT_thetaDiff_norm_le (p : ℕ) (hp0 : 0 < p) {t : ℝ} (ht : 0 < t) :
    ‖(Real.sqrt t : ℂ) * (jacobiTheta (thetaTauS p t) - jacobiTheta (sPoint p t))‖ ≤
      Real.sqrt t * ((16 / π) * (4 + (p : ℝ) ^ 2 * t ^ 2) / (2 * (p : ℝ))) := by
  let δ : ℝ := delta p t
  have hδ : 0 < δ := by dsimp [δ]; exact delta_pos p hp0 ht
  have hident : thetaTauS p t = sPoint p t + (cVal p t : ℂ) := eta_eq_sPoint_add_cVal p hp0 t
  have hb : ‖jacobiTheta (sPoint p t + (cVal p t : ℂ)) - jacobiTheta (sPoint p t)‖ ≤
      (16 / (π * δ ^ 2)) * cVal p t := by
    exact jacobiTheta_shift_norm_le_δ (u := sPoint p t) hδ (sPoint_im p t) (cVal p t)
      (cVal_nonneg p hp0 t)
  have hb' : ‖jacobiTheta (thetaTauS p t) - jacobiTheta (sPoint p t)‖ ≤
      (16 / (π * δ ^ 2)) * cVal p t := by
    simpa [hident] using hb
  have hsq : (16 / (π * δ ^ 2)) * cVal p t =
      (16 / π) * (4 + (p : ℝ) ^ 2 * t ^ 2) / (2 * (p : ℝ)) := by
    have hc := cVal_eq_delta_sq_mul p hp0 t
    rw [hc]
    field_simp [pi_ne_zero, ne_of_gt hδ]
    ring
  have hnorm : ‖(Real.sqrt t : ℂ) * (jacobiTheta (thetaTauS p t) - jacobiTheta (sPoint p t))‖ =
      Real.sqrt t * ‖jacobiTheta (thetaTauS p t) - jacobiTheta (sPoint p t)‖ := by
    rw [norm_mul]
    have hs : ‖(Real.sqrt t : ℂ)‖ = Real.sqrt t := by
      rw [Complex.norm_real]
      rw [Real.norm_eq_abs]
      rw [abs_of_nonneg (Real.sqrt_nonneg t)]
    rw [hs]
  calc
    ‖(Real.sqrt t : ℂ) * (jacobiTheta (thetaTauS p t) - jacobiTheta (sPoint p t))‖
        = Real.sqrt t * ‖jacobiTheta (thetaTauS p t) - jacobiTheta (sPoint p t)‖ := hnorm
    _ ≤ Real.sqrt t * ((16 / (π * δ ^ 2)) * cVal p t) := by
          exact mul_le_mul_of_nonneg_left hb' (Real.sqrt_nonneg t)
    _ = Real.sqrt t * ((16 / π) * (4 + (p : ℝ) ^ 2 * t ^ 2) / (2 * (p : ℝ))) := by rw [hsq]

/-- √t·(θ(η_t) − θ(w_t)) → 0 при t → 0⁺ (squeeze по ‖·‖). -/
theorem sqrtT_thetaDiff_tendsto (p : ℕ) (hp0 : 0 < p) :
    Tendsto (fun t : ℝ => (Real.sqrt t : ℂ) * (jacobiTheta (thetaTauS p t) - jacobiTheta (sPoint p t)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  let u : ℝ → ℝ := fun t => Real.sqrt t * ((16 / π) * (4 + (p : ℝ) ^ 2 * t ^ 2) / (2 * (p : ℝ)))
  have hden : Tendsto (fun t : ℝ => 4 + (p : ℝ) ^ 2 * t ^ 2) (𝓝 (0 : ℝ)) (𝓝 (4 : ℝ)) := by
    have hsq : Tendsto (fun t : ℝ => t ^ 2) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      have hss : Tendsto (fun t : ℝ => t * t) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
        simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).mul (tendsto_id (x := 𝓝 (0 : ℝ)))
      simpa [pow_two] using hss
    have hm : Tendsto (fun t : ℝ => (p : ℝ) ^ 2 * t ^ 2) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      have hq : Tendsto (fun t : ℝ => t ^ 2 * (p : ℝ) ^ 2) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
        simpa using hsq.mul (tendsto_const_nhds (x := (p : ℝ) ^ 2))
      simpa [mul_comm] using hq
    simpa using (tendsto_const_nhds (x := (4 : ℝ))).add hm
  let C : ℝ := (16 / π) / (2 * (p : ℝ))
  have hA : Tendsto (fun t : ℝ => C * (4 + (p : ℝ) ^ 2 * t ^ 2)) (𝓝 (0 : ℝ)) (𝓝 (C * 4)) := by
    simpa using (tendsto_const_nhds (x := C)).mul hden
  have hmul : Tendsto (fun t : ℝ => Real.sqrt t * (C * (4 + (p : ℝ) ^ 2 * t ^ 2)))
      (𝓝 (0 : ℝ)) (𝓝 (0 * (C * 4))) := by
    have hsq0 : Tendsto (fun t : ℝ => Real.sqrt t) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      simpa using (Real.continuous_sqrt.tendsto (0 : ℝ))
    exact hsq0.mul hA
  have hmul' : Tendsto (fun t : ℝ => Real.sqrt t * (C * (4 + (p : ℝ) ^ 2 * t ^ 2)))
      (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    simpa using hmul.mono_left nhdsWithin_le_nhds
  have hu : Tendsto u (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    dsimp [u]
    refine Tendsto.congr' ?_ hmul'
    filter_upwards with t
    congr 1
    dsimp [C]
    field_simp [pi_ne_zero, hp0.ne']
  apply squeeze_zero'
  · filter_upwards with t
    exact norm_nonneg _
  · filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)) (a := (0 : ℝ))] with t ht
    have hb := sqrtT_thetaDiff_norm_le p hp0 ht
    simpa [u] using hb
  · exact hu

/-- w_t-композиция: √(δ_t)·θ(w_t) → (1 + e^{−iπp/2})/2. -/
lemma sqrtDelta_thetaS_tendsto (p : ℕ) (hp0 : 0 < p) :
    Tendsto (fun t : ℝ => (Real.sqrt (delta p t) : ℂ) * jacobiTheta (sPoint p t))
      (𝓝[>] (0 : ℝ)) (𝓝 ((1 + cexp (-π * I * (p : ℂ) / 2)) / 2)) := by
  simpa [sPoint, Function.comp_def] using (GaussSignTheta3.thetaModFourLimit_of_pos p hp0).comp
    (tendsto_delta_nhdsGT p hp0)

/-- √(t/δ_t) → 2/p при t → 0⁺ (точное t/δ_t = (4+p²t²)/p²). -/
lemma tendsto_sqrt_ratio_delta (p : ℕ) (hp0 : 0 < p) :
    Tendsto (fun t : ℝ => (Real.sqrt (t / delta p t) : ℂ))
      (𝓝[>] (0 : ℝ)) (𝓝 ((2 : ℂ) / (p : ℂ))) := by
  have htd : (fun t : ℝ => Real.sqrt (t / delta p t)) =ᶠ[𝓝[>] (0 : ℝ)]
      fun t : ℝ => Real.sqrt ((4 + (p : ℝ) ^ 2 * t ^ 2) / (p : ℝ) ^ 2) := by
    filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)) (a := (0 : ℝ))] with t ht
    have ht' : 0 < t := ht
    congr 1
    unfold delta
    field_simp [denom_ne_zero p t, ht'.ne', hp0.ne']
  have hden : Tendsto (fun t : ℝ => 4 + (p : ℝ) ^ 2 * t ^ 2) (𝓝 (0 : ℝ)) (𝓝 (4 : ℝ)) := by
    have hsq : Tendsto (fun t : ℝ => t ^ 2) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      have hss : Tendsto (fun t : ℝ => t * t) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
        simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).mul (tendsto_id (x := 𝓝 (0 : ℝ)))
      simpa [pow_two] using hss
    have hm : Tendsto (fun t : ℝ => (p : ℝ) ^ 2 * t ^ 2) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      have hq : Tendsto (fun t : ℝ => t ^ 2 * (p : ℝ) ^ 2) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
        simpa using hsq.mul (tendsto_const_nhds (x := (p : ℝ) ^ 2))
      simpa [mul_comm] using hq
    simpa using (tendsto_const_nhds (x := (4 : ℝ))).add hm
  have hinner : Tendsto (fun t : ℝ => (4 + (p : ℝ) ^ 2 * t ^ 2) / (p : ℝ) ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 ((4 : ℝ) / (p : ℝ) ^ 2)) := by
    have hd : Tendsto (fun t : ℝ => (4 + (p : ℝ) ^ 2 * t ^ 2) / (p : ℝ) ^ 2)
        (𝓝 (0 : ℝ)) (𝓝 ((4 : ℝ) / (p : ℝ) ^ 2)) := by
      exact hden.div (tendsto_const_nhds (x := (p : ℝ) ^ 2))
        (by positivity : (p : ℝ) ^ 2 ≠ 0)
    exact hd.mono_left nhdsWithin_le_nhds
  have hsqrt : Tendsto (fun t : ℝ => Real.sqrt ((4 + (p : ℝ) ^ 2 * t ^ 2) / (p : ℝ) ^ 2))
      (𝓝[>] (0 : ℝ)) (𝓝 (Real.sqrt ((4 : ℝ) / (p : ℝ) ^ 2))) :=
    (Real.continuous_sqrt.tendsto ((4 : ℝ) / (p : ℝ) ^ 2)).comp hinner
  have hv : Real.sqrt ((4 : ℝ) / (p : ℝ) ^ 2) = 2 / (p : ℝ) := by
    rw [show (4 : ℝ) / (p : ℝ) ^ 2 = (2 / (p : ℝ)) ^ 2 by field_simp [hp0.ne']; ring]
    exact Real.sqrt_sq (by positivity)
  have hratioR : Tendsto (fun t : ℝ => Real.sqrt (t / delta p t))
      (𝓝[>] (0 : ℝ)) (𝓝 (2 / (p : ℝ))) := by
    refine Tendsto.congr' htd.symm ?_
    simpa [hv] using hsqrt
  have hcast : Tendsto (fun t : ℝ => ((Real.sqrt (t / delta p t) : ℝ) : ℂ))
      (𝓝[>] (0 : ℝ)) (𝓝 (((2 / (p : ℝ)) : ℂ))) := by
    simpa [Function.comp_def] using
      ((Complex.continuous_ofReal.tendsto (2 / (p : ℝ))).comp hratioR)
  have hv' : (((2 / (p : ℝ)) : ℂ)) = ((2 : ℂ) / (p : ℂ)) := by rfl
  simpa [hv'] using hcast

/-! ## §7. Предел √t·θ(η_t) → (1+e^{−iπp/2})/p и ФУ-перенос -/

/-- **√t·θ(η_t) → (1 + e^{−iπp/2})/p при t → 0⁺** (поправка §6 + mod-4-предел). -/
theorem sqrtT_thetaEta_tendsto (p : ℕ) (hp0 : 0 < p) :
    Tendsto (fun t : ℝ => (Real.sqrt t : ℂ) * jacobiTheta (thetaTauS p t))
      (𝓝[>] (0 : ℝ)) (𝓝 ((1 + cexp (-π * I * (p : ℂ) / 2)) / (p : ℂ))) := by
  let V : ℂ := (1 + cexp (-π * I * (p : ℂ) / 2)) / 2
  have hw4 := sqrtDelta_thetaS_tendsto p hp0
  have hratio := tendsto_sqrt_ratio_delta p hp0
  have hprod : Tendsto (fun t : ℝ => (Real.sqrt (t / delta p t) : ℂ) *
      ((Real.sqrt (delta p t) : ℂ) * jacobiTheta (sPoint p t)))
      (𝓝[>] (0 : ℝ)) (𝓝 (((2 : ℂ) / (p : ℂ)) * V)) := by
    simpa [V] using hratio.mul hw4
  have hg : Tendsto (fun t : ℝ => (Real.sqrt t : ℂ) * jacobiTheta (sPoint p t))
      (𝓝[>] (0 : ℝ)) (𝓝 (((2 : ℂ) / (p : ℂ)) * V)) := by
    refine Tendsto.congr' ?_ hprod
    filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)) (a := (0 : ℝ))] with t ht
    have ht' : 0 < t := ht
    have hsq := sqrt_mul_ratio t (delta p t) (le_of_lt ht') (delta_pos p hp0 ht')
    have hc1 : ((Real.sqrt (t / delta p t) * Real.sqrt (delta p t) : ℝ) : ℂ) =
        (Real.sqrt (t / delta p t) : ℂ) * (Real.sqrt (delta p t) : ℂ) :=
      Complex.ofReal_mul (Real.sqrt (t / delta p t)) (Real.sqrt (delta p t))
    symm
    calc
      (Real.sqrt t : ℂ) * jacobiTheta (sPoint p t)
          = ((Real.sqrt (t / delta p t) * Real.sqrt (delta p t) : ℝ) : ℂ) *
              jacobiTheta (sPoint p t) := by
            have hc0 : ((Real.sqrt t : ℝ) : ℂ) =
                ((Real.sqrt (t / delta p t) * Real.sqrt (delta p t) : ℝ) : ℂ) := by rw [hsq]
            rw [hc0]
      _ = (Real.sqrt (t / delta p t) : ℂ) *
            ((Real.sqrt (delta p t) : ℂ) * jacobiTheta (sPoint p t)) := by
            rw [hc1]
            ring
  have hh := sqrtT_thetaDiff_tendsto p hp0
  have hmain : Tendsto (fun t : ℝ => (Real.sqrt t : ℂ) * jacobiTheta (sPoint p t) +
      (Real.sqrt t : ℂ) * (jacobiTheta (thetaTauS p t) - jacobiTheta (sPoint p t)))
      (𝓝[>] (0 : ℝ)) (𝓝 ((1 + cexp (-π * I * (p : ℂ) / 2)) / (p : ℂ))) := by
    have hadd := hg.add hh
    have hv : ((2 : ℂ) / (p : ℂ)) * V + 0 =
        (1 + cexp (-π * I * (p : ℂ) / 2)) / (p : ℂ) := by
      dsimp [V]
      field_simp [show (p : ℂ) ≠ 0 by exact_mod_cast (ne_of_gt hp0)]
      ring
    simpa [hv] using hadd
  refine Tendsto.congr' ?_ hmain
  filter_upwards with t
  ring

/-- ФУ-перенос (поточечно): √t·θ(τ_t) = (−i·τ_t)^{−1/2}·(√t·θ(η_t)). -/
lemma sqrtT_thetaTau_eq (p : ℕ) (t : ℝ) :
    (Real.sqrt t : ℂ) * jacobiTheta (thetaTau p t) =
      (-Complex.I * thetaTau p t) ^ (-(1 / 2 : ℂ)) *
        ((Real.sqrt t : ℂ) * jacobiTheta (thetaTauS p t)) := by
  have hfe := GaussSignTheta.jacobiTheta_functional_equation_complex (thetaTau p t)
  have h1 : jacobiTheta (thetaTau p t) = (-Complex.I * thetaTau p t) ^ (-(1 / 2 : ℂ)) *
      jacobiTheta (-1 / thetaTau p t) := by
    rw [hfe]
    congr 1
    rw [Complex.cpow_neg]
    rw [div_eq_mul_inv]
    simp
  have h1' : jacobiTheta (thetaTau p t) = (-Complex.I * thetaTau p t) ^ (-(1 / 2 : ℂ)) *
      jacobiTheta (thetaTauS p t) := by
    simpa [thetaTauS] using h1
  calc
    (Real.sqrt t : ℂ) * jacobiTheta (thetaTau p t)
        = (Real.sqrt t : ℂ) * ((-Complex.I * thetaTau p t) ^ (-(1 / 2 : ℂ)) *
            jacobiTheta (thetaTauS p t)) := by rw [h1']
    _ = (-Complex.I * thetaTau p t) ^ (-(1 / 2 : ℂ)) *
          ((Real.sqrt t : ℂ) * jacobiTheta (thetaTauS p t)) := by ring

/-- τ_t → 2/p: −i·τ_t → −i·(2/p). -/
lemma negI_thetaTau_lim (p : ℕ) :
    Tendsto (fun t : ℝ => -Complex.I * thetaTau p t) (𝓝[>] (0 : ℝ))
      (𝓝 (-Complex.I * ((2 : ℂ) / (p : ℂ)))) := by
  have ht0 : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℂ)) :=
    (Complex.continuous_ofReal.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have hc : Tendsto (fun t : ℝ => -Complex.I * ((2 : ℂ) / (p : ℂ)) + (t : ℂ))
      (𝓝[>] (0 : ℝ)) (𝓝 (-Complex.I * ((2 : ℂ) / (p : ℂ)))) := by
    simpa using (tendsto_const_nhds.add ht0)
  refine Tendsto.congr' ?_ hc
  filter_upwards with t
  unfold thetaTau
  have hi : (-Complex.I) * Complex.I = (1 : ℂ) := by
    rw [neg_mul, Complex.I_mul_I]
    norm_num
  symm
  calc
    -I * ((2 : ℂ) / (p : ℂ) + I * (t : ℂ))
        = -I * ((2 : ℂ) / (p : ℂ)) + (-I * I) * (t : ℂ) := by ring
    _ = -I * ((2 : ℂ) / (p : ℂ)) + (t : ℂ) := by rw [hi]; ring

/-- −i·(2/p) ∈ slitPlane (p > 0). -/
lemma negI_two_div_mem_slitPlane (p : ℕ) (hp0 : 0 < p) :
    -Complex.I * ((2 : ℂ) / (p : ℂ)) ∈ slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  right
  have hx : (2 / (p : ℝ)) ≠ 0 := by positivity
  have him : (-Complex.I * ((2 : ℂ) / (p : ℂ))).im = -(2 / (p : ℝ)) := by
    have hmul : -Complex.I * ((2 : ℂ) / (p : ℂ)) = -(Complex.I * ((2 : ℂ) / (p : ℂ))) := by ring
    rw [hmul]
    rw [Complex.neg_im]
    rw [mul_comm Complex.I ((2 : ℂ) / (p : ℂ)), Complex.mul_I_im]
    congr 1
    simp
  rw [him]
  exact neg_ne_zero.mpr hx

/-- префактор: (−i·τ_t)^{−1/2} → (−i·(2/p))^{−1/2} (непрерывность cpow в slitPlane). -/
lemma tendsto_cpow_prefactor (p : ℕ) (hp0 : 0 < p) :
    Tendsto (fun t : ℝ => (-Complex.I * thetaTau p t) ^ (-(1 / 2 : ℂ)))
      (𝓝[>] (0 : ℝ)) (𝓝 ((-Complex.I * ((2 : ℂ) / (p : ℂ))) ^ (-(1 / 2 : ℂ)))) := by
  exact (negI_thetaTau_lim p).cpow tendsto_const_nhds (negI_two_div_mem_slitPlane p hp0)

/-- **Сравнение пределов**: gaussSumZ p = (−i·(2/p))^{−1/2}·(1 + e^{−iπp/2}). -/
theorem gaussSumZ_formula (p : ℕ) (hp0 : 0 < p) :
    gaussSumZ p = (-Complex.I * ((2 : ℂ) / (p : ℂ))) ^ (-(1 / 2 : ℂ)) *
      (1 + cexp (-π * I * (p : ℂ) / 2)) := by
  let c₀ : ℂ := (-Complex.I * ((2 : ℂ) / (p : ℂ))) ^ (-(1 / 2 : ℂ))
  let e : ℂ := cexp (-π * I * (p : ℂ) / 2)
  have hL := GaussSignTheta2.thetaGaussLimit_of_pos p hp0
  have hEta := sqrtT_thetaEta_tendsto p hp0
  have hpre := tendsto_cpow_prefactor p hp0
  have hprod : Tendsto (fun t : ℝ => (-Complex.I * thetaTau p t) ^ (-(1 / 2 : ℂ)) *
      ((Real.sqrt t : ℂ) * jacobiTheta (thetaTauS p t)))
      (𝓝[>] (0 : ℝ)) (𝓝 (c₀ * ((1 + e) / (p : ℂ)))) := by
    simpa [c₀, e] using hpre.mul hEta
  have heq : (fun t : ℝ => (Real.sqrt t : ℂ) * jacobiTheta (thetaTau p t)) =ᶠ[𝓝[>] (0 : ℝ)]
      fun t : ℝ => (-Complex.I * thetaTau p t) ^ (-(1 / 2 : ℂ)) *
        ((Real.sqrt t : ℂ) * jacobiTheta (thetaTauS p t)) := by
    filter_upwards with t
    exact sqrtT_thetaTau_eq p t
  have hL' : Tendsto (fun t : ℝ => (-Complex.I * thetaTau p t) ^ (-(1 / 2 : ℂ)) *
        ((Real.sqrt t : ℂ) * jacobiTheta (thetaTauS p t)))
      (𝓝[>] (0 : ℝ)) (𝓝 (gaussSumZ p / (p : ℂ))) := by
    exact Tendsto.congr' heq hL
  have huni := tendsto_nhds_unique hprod hL'
  have hp0c : (p : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hp0)
  calc
    gaussSumZ p = (gaussSumZ p / (p : ℂ)) * (p : ℂ) := by field_simp [hp0c]
    _ = (c₀ * ((1 + e) / (p : ℂ))) * (p : ℂ) := by rw [huni.symm]
    _ = c₀ * (1 + e) := by
          dsimp [c₀, e]
          field_simp [hp0c]
    _ = (-Complex.I * ((2 : ℂ) / (p : ℂ))) ^ (-(1 / 2 : ℂ)) *
          (1 + cexp (-π * I * (p : ℂ) / 2)) := by rfl

/-! ## §8. Значение (−i·(2/p))^{−1/2} = √p·(1+i)/2 -/

/-- если квадраты равны и обе части имеют Re > 0, то равны. -/
lemma eq_of_sq_eq_of_re_pos {a b : ℂ} (h : a ^ 2 = b ^ 2) (ha : 0 < a.re) (hb : 0 < b.re) :
    a = b := by
  have hneq : a + b ≠ 0 := by
    intro hab
    have hpos : 0 < (a + b).re := by
      rw [Complex.add_re]
      linarith
    rw [hab] at hpos
    simp at hpos
  have hprod : (a - b) * (a + b) = 0 := by
    calc
      (a - b) * (a + b) = a ^ 2 - b ^ 2 := by ring
      _ = 0 := by rw [h]; ring
  have hd : a - b = 0 := (mul_eq_zero.mp hprod).resolve_right hneq
  exact sub_eq_zero.mp hd

/-- 2/p как ofReal. -/
lemma two_div_p_cast (p : ℕ) : (2 : ℂ) / (p : ℂ) = (((2 / (p : ℝ)) : ℂ)) := by
  rfl

/-- re((↑r : ℂ)·z) = r·re z. -/
lemma re_ofReal_mul (r : ℝ) (z : ℂ) : (((r : ℝ) : ℂ) * z).re = r * z.re := by
  rw [Complex.mul_re]
  simp

/-- log(−i·(2/p)) = ln(2/p) + log(−i). -/
lemma log_negI_two_div (p : ℕ) (hp0 : 0 < p) :
    Complex.log (-Complex.I * ((2 : ℂ) / (p : ℂ))) =
      (Real.log (2 / (p : ℝ)) : ℂ) + Complex.log (-I) := by
  have hc : (2 : ℂ) / (p : ℂ) = (((2 / (p : ℝ)) : ℂ)) := by rfl
  have hr : 0 < 2 / (p : ℝ) :=
    div_pos (by norm_num : (0 : ℝ) < 2) (by exact_mod_cast hp0 : (0 : ℝ) < (p : ℝ))
  have hI : (-I : ℂ) ≠ 0 := by
    intro h
    have hre := congrArg Complex.im h
    norm_num at hre
  -- сводим аргумент к (x·↑r)-виду:
  have harg : -Complex.I * ((2 : ℂ) / (p : ℂ)) = -Complex.I * (((2 / (p : ℝ)) : ℂ)) := by rw [hc]
  rw [harg]
  simpa using (Complex.log_mul_ofReal (2 / (p : ℝ)) hr (-I) hI)

/-- первый множитель: cexp(−(1/2)·ln(2/p)) = √(p/2). -/
lemma cexp_half_neg_log (p : ℕ) (hp0 : 0 < p) :
    cexp ((-(1 / 2 : ℂ)) * (Real.log (2 / (p : ℝ)) : ℂ)) =
      ((Real.sqrt (p / 2) : ℝ) : ℂ) := by
  have harg : (-(1 / 2 : ℂ)) * (Real.log (2 / (p : ℝ)) : ℂ) =
      (((-(1 / 2) * Real.log (2 / (p : ℝ))) : ℝ) : ℂ) := by
    norm_num [Complex.ofReal_mul]
  rw [harg]
  rw [← Complex.ofReal_exp]
  have hp : 0 < (p : ℝ) := by exact_mod_cast hp0
  have hl := log_two_div_neg hp
  have hhalf : rexp (-(1 / 2) * Real.log (2 / (p : ℝ))) = Real.sqrt (p / 2) := by
    have h2 : 0 < (p : ℝ) / 2 := by positivity
    calc
      rexp (-(1 / 2) * Real.log (2 / (p : ℝ))) = rexp ((1 / 2) * Real.log (p / 2)) := by
        congr 1
        rw [hl]
        ring
      _ = Real.sqrt (p / 2) := exp_log_half_sqrt h2
  exact_mod_cast hhalf

/-- e^{iπ/4} = (1+i)/√2. -/
lemma E_val : cexp (((π : ℂ) / 4) * I) = (1 + I) / (Real.sqrt 2 : ℂ) := by
  have hE2 : (cexp (((π : ℂ) / 4) * I)) ^ 2 = I := by
    rw [pow_two, ← Complex.exp_add]
    have harg : ((π : ℂ) / 4) * I + ((π : ℂ) / 4) * I = (π / 2 : ℂ) * I := by ring
    rw [harg]
    exact Complex.exp_pi_div_two_mul_I
  have hEre : 0 < (cexp (((π : ℂ) / 4) * I)).re := by
    rw [show ((π : ℂ) / 4) * I = (((π / 4 : ℝ) : ℂ) * I) by norm_num [Complex.ofReal_div]]
    rw [Complex.exp_ofReal_mul_I_re]
    have hcos : 0 < Real.cos (π / 4) := by
      apply Real.cos_pos_of_mem_Ioo
      constructor <;> nlinarith [Real.pi_pos]
    exact hcos
  let v : ℂ := (1 + I) / (Real.sqrt 2 : ℂ)
  have hv2 : v ^ 2 = I := by
    have h22 : (Real.sqrt 2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have hsq : (1 + I) ^ 2 = 2 * I := by
      rw [show (1 + I) ^ 2 = 1 + 2 * I + I * I by ring]
      rw [Complex.I_mul_I]
      ring
    dsimp [v]
    calc
      ((1 + I) / (Real.sqrt 2 : ℂ)) ^ 2 = (1 + I) ^ 2 / ((Real.sqrt 2 : ℂ) ^ 2) := by
        rw [div_pow]
      _ = (2 * I) / (2 : ℂ) := by
        rw [hsq]
        congr 1
        rw [← Complex.ofReal_pow, h22]
        norm_num
      _ = I := by
        field_simp
  have hvre : 0 < v.re := by
    dsimp [v]
    have hvform : (1 + I) / (Real.sqrt 2 : ℂ) = ((1 / Real.sqrt 2 : ℝ) : ℂ) * (1 + I) := by
      calc
        (1 + I) / (Real.sqrt 2 : ℂ) = (1 + I) * ((Real.sqrt 2 : ℂ)⁻¹) := by rw [div_eq_mul_inv]
        _ = (1 + I) * (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) := by
              congr 1
              rw [← Complex.ofReal_inv]
        _ = ((1 / Real.sqrt 2 : ℝ) : ℂ) * (1 + I) := by
              simp [mul_comm]
    rw [hvform]
    rw [re_ofReal_mul]
    have h1 : (1 / Real.sqrt 2 : ℝ) * (1 : ℝ) > 0 := by positivity
    simpa using h1
  have hsq : (cexp (((π : ℂ) / 4) * I)) ^ 2 = v ^ 2 := by
    rw [hE2, hv2]
  have heq : cexp (((π : ℂ) / 4) * I) = v := eq_of_sq_eq_of_re_pos hsq hEre hvre
  simpa [v] using heq

/-- **значение**: (−i·(2/p))^{−1/2} = √p·(1+i)/2. -/
lemma cpow_neg_half_base_value (p : ℕ) (hp0 : 0 < p) :
    (-Complex.I * ((2 : ℂ) / (p : ℂ))) ^ (-(1 / 2 : ℂ)) =
      (Real.sqrt (p : ℝ) : ℂ) * (1 + I) / 2 := by
  have hw0 : -Complex.I * ((2 : ℂ) / (p : ℂ)) ≠ 0 := by
    exact mul_ne_zero (neg_ne_zero.mpr I_ne_zero)
      (div_ne_zero (by norm_num : (2 : ℂ) ≠ 0) (by exact_mod_cast (ne_of_gt hp0) : (p : ℂ) ≠ 0))
  rw [Complex.cpow_def_of_ne_zero hw0]
  have hlog := log_negI_two_div p hp0
  rw [hlog]
  -- показатель: (↑L + log(−I))·(−1/2) → A + B:
  have harg : (((Real.log (2 / (p : ℝ)) : ℂ) + Complex.log (-I)) * (-(1 / 2 : ℂ))) =
      (-(1 / 2 : ℂ)) * (Real.log (2 / (p : ℝ)) : ℂ) + (((π : ℂ) / 4) * I) := by
    rw [Complex.log_neg_I]
    ring
  have hfirst := cexp_half_neg_log p hp0
  have hE := E_val
  -- c₀ = ↑√(p/2) · ((1+I)/↑√2) = ↑√p·(1+I)/2:
  have hcomb : (((Real.sqrt (p / 2) : ℝ) : ℂ)) * ((1 + I) / (Real.sqrt 2 : ℂ)) =
      (Real.sqrt (p : ℝ) : ℂ) * (1 + I) / 2 := by
    have h2c : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (Real.sqrt 2 : ℝ) ≠ 0)
    have h22 : (Real.sqrt 2 : ℝ) * Real.sqrt 2 = 2 := by
      rw [← sq]
      exact Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have hp : 0 ≤ (p : ℝ) := by exact_mod_cast (le_of_lt hp0)
    have hm2 : Real.sqrt (p / 2) = Real.sqrt p / Real.sqrt 2 := by
      simpa using (Real.sqrt_div hp (2 : ℝ))
    have hdivr : Real.sqrt (p / 2) / Real.sqrt 2 = Real.sqrt p / 2 := by
      calc
        Real.sqrt (p / 2) / Real.sqrt 2 = (Real.sqrt p / Real.sqrt 2) / Real.sqrt 2 := by rw [hm2]
        _ = Real.sqrt p / (Real.sqrt 2 * Real.sqrt 2) := by rw [div_div]
        _ = Real.sqrt p / 2 := by rw [h22]
    -- поле в ℂ со слиянием вещественных кастов:
    calc
      (((Real.sqrt (p / 2) : ℝ) : ℂ)) * ((1 + I) / (Real.sqrt 2 : ℂ))
          = ((1 + I) : ℂ) * (((Real.sqrt (p / 2) : ℂ)) / (Real.sqrt 2 : ℂ)) := by
            field_simp [h2c]
      _ = ((1 + I) : ℂ) * (((Real.sqrt (p / 2) / Real.sqrt 2 : ℝ) : ℂ)) := by
            simp
      _ = ((1 + I) : ℂ) * (((Real.sqrt p / 2 : ℝ) : ℂ)) := by rw [hdivr]
      _ = (Real.sqrt (p : ℝ) : ℂ) * (1 + I) / 2 := by
            have hsq2 : ((Real.sqrt p / 2 : ℝ) : ℂ) = ((Real.sqrt p : ℝ) : ℂ) / 2 := by
              simp
            rw [hsq2]
            field_simp [show (2 : ℂ) ≠ 0 by norm_num]
  calc
    cexp (((Real.log (2 / (p : ℝ)) : ℂ) + Complex.log (-I)) * (-(1 / 2 : ℂ)))
        = cexp ((-(1 / 2 : ℂ)) * (Real.log (2 / (p : ℝ)) : ℂ) + (((π : ℂ) / 4) * I)) := by
          rw [harg]
    _ = cexp ((-(1 / 2 : ℂ)) * (Real.log (2 / (p : ℝ)) : ℂ)) * cexp (((π : ℂ) / 4) * I) := by
          rw [Complex.exp_add]
    _ = (((Real.sqrt (p / 2) : ℝ) : ℂ)) * cexp (((π : ℂ) / 4) * I) := by rw [hfirst]
    _ = (((Real.sqrt (p / 2) : ℝ) : ℂ)) * ((1 + I) / (Real.sqrt 2 : ℂ)) := by rw [hE]
    _ = (Real.sqrt (p : ℝ) : ℂ) * (1 + I) / 2 := hcomb

/-! ## §9. mod-4 значения e^{−iπp/2} и финальные теоремы знака -/

/-- e^{−iπp/2} = −i при p ≡ 1 (mod 4). -/
lemma mod4exp_one (p : ℕ) (hp : p % 4 = 1) : cexp (-π * I * (p : ℂ) / 2) = -I := by
  let k : ℕ := p / 4
  have hp' : p = 4 * k + 1 := by dsimp [k]; omega
  rw [hp']
  have h1 : cexp (-(2 * π * I * (k : ℂ))) = 1 := by
    rw [Complex.exp_neg]
    have h2 : cexp (2 * π * I * (k : ℂ)) = 1 := by
      rw [show 2 * π * I * (k : ℂ) = (k : ℂ) * (2 * π * I) by ring]
      exact Complex.exp_nat_mul_two_pi_mul_I k
    rw [h2]
    simp
  have harg : -π * I * (((4 * k + 1 : ℕ) : ℂ)) / 2 =
      -(2 * π * I * (k : ℂ)) + -π * I / 2 := by
    push_cast
    ring
  rw [harg, Complex.exp_add, h1]
  have h3 : cexp (-π * I / 2) = -I := by
    rw [show -π * I / 2 = -π / 2 * I by ring]
    exact Complex.exp_neg_pi_div_two_mul_I
  rw [h3]
  norm_num

/-- e^{−iπp/2} = i при p ≡ 3 (mod 4). -/
lemma mod4exp_three (p : ℕ) (hp : p % 4 = 3) : cexp (-π * I * (p : ℂ) / 2) = I := by
  let k : ℕ := p / 4
  have hp' : p = 4 * k + 3 := by dsimp [k]; omega
  rw [hp']
  have h1 : cexp (-(2 * π * I * (k : ℂ))) = 1 := by
    rw [Complex.exp_neg]
    have h2 : cexp (2 * π * I * (k : ℂ)) = 1 := by
      rw [show 2 * π * I * (k : ℂ) = (k : ℂ) * (2 * π * I) by ring]
      exact Complex.exp_nat_mul_two_pi_mul_I k
    rw [h2]
    simp
  have harg : -π * I * (((4 * k + 3 : ℕ) : ℂ)) / 2 =
      -(2 * π * I * (k : ℂ)) + (-(π * I) + -π * I / 2) := by
    push_cast
    ring
  rw [harg]
  rw [Complex.exp_add]
  rw [h1]
  rw [Complex.exp_add]
  have hB : cexp (-(π * I)) = -1 := by simp
  have hC : cexp (-π * I / 2) = -I := by
    rw [show -π * I / 2 = -π / 2 * I by ring]
    exact Complex.exp_neg_pi_div_two_mul_I
  rw [hB, hC]
  norm_num

/-- gaussSumZ p = √p·(1+i)·(1+e^{−iπp/2})/2 (единая формула). -/
theorem gaussSumZ_half (p : ℕ) (hp0 : 0 < p) :
    gaussSumZ p = (Real.sqrt (p : ℝ) : ℂ) * (1 + I) *
      (1 + cexp (-π * I * (p : ℂ) / 2)) / 2 := by
  rw [gaussSumZ_formula p hp0]
  rw [cpow_neg_half_base_value p hp0]
  ring_nf

/-- gaussSumZ p = √p при p ≡ 1 (mod 4). -/
theorem gaussSumZ_mod_four_one (p : ℕ) (hp0 : 0 < p) (hp : p % 4 = 1) :
    gaussSumZ p = (Real.sqrt (p : ℝ) : ℂ) := by
  rw [gaussSumZ_half p hp0]
  rw [mod4exp_one p hp]
  have hii : I * I = -1 := Complex.I_mul_I
  have h12 : (1 + I) * (1 - I) = (2 : ℂ) := by
    rw [show (1 + I) * (1 - I) = 1 - I * I by ring]
    rw [hii]
    ring
  calc
    (Real.sqrt (p : ℝ) : ℂ) * (1 + I) * (1 - I) / 2
        = (Real.sqrt (p : ℝ) : ℂ) * ((1 + I) * (1 - I)) / 2 := by ring
    _ = (Real.sqrt (p : ℝ) : ℂ) * 2 / 2 := by rw [h12]
    _ = (Real.sqrt (p : ℝ) : ℂ) := by field_simp [show (2 : ℂ) ≠ 0 by norm_num]

/-- gaussSumZ p = i·√p при p ≡ 3 (mod 4). -/
theorem gaussSumZ_mod_four_three (p : ℕ) (hp0 : 0 < p) (hp : p % 4 = 3) :
    gaussSumZ p = Complex.I * (Real.sqrt (p : ℝ) : ℂ) := by
  rw [gaussSumZ_half p hp0]
  rw [mod4exp_three p hp]
  have hsq : (1 + I) ^ 2 = 2 * I := by
    rw [show (1 + I) ^ 2 = 1 + 2 * I + I * I by ring]
    rw [Complex.I_mul_I]
    ring
  calc
    (Real.sqrt (p : ℝ) : ℂ) * (1 + I) * (1 + I) / 2
        = (Real.sqrt (p : ℝ) : ℂ) * ((1 + I) * (1 + I)) / 2 := by ring
    _ = (Real.sqrt (p : ℝ) : ℂ) * (2 * I) / 2 := by
          rw [← pow_two]
          rw [hsq]
    _ = Complex.I * (Real.sqrt (p : ℝ) : ℂ) := by field_simp [show (2 : ℂ) ≠ 0 by norm_num]

/-- **Теорема Гаусса 1801, p ≡ 1 (mod 4): G(p) = √p.** -/
theorem signGoalG_oneModFour (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) :
    GaussSums.signGoalG_oneModFour p hp := by
  unfold GaussSums.signGoalG_oneModFour
  have hp0 : 0 < p := by omega
  have hp2 : p ≠ 2 := by omega
  have h1 := gaussSumZ_mod_four_one p hp0 hp
  rw [GaussSignTheta.quadraticGaussSum_eq_gaussSumZ p hp2]
  exact h1

/-- **Теорема Гаусса 1801, p ≡ 3 (mod 4): G(p) = i·√p.** -/
theorem signGoalG_threeModFour (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) :
    GaussSums.signGoalG_threeModFour p hp := by
  unfold GaussSums.signGoalG_threeModFour
  have hp0 : 0 < p := by omega
  have hp2 : p ≠ 2 := by omega
  have h1 := gaussSumZ_mod_four_three p hp0 hp
  rw [GaussSignTheta.quadraticGaussSum_eq_gaussSumZ p hp2]
  exact h1

/-- τ(χ_p) = √p при p ≡ 1 (mod 4) (мост к signGoal_oneModFour). -/
theorem signGoal_oneModFour (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) :
    GaussSums.signGoal_oneModFour p hp := by
  unfold GaussSums.signGoal_oneModFour
  have hp0 : 0 < p := by omega
  have hp2 : p ≠ 2 := by omega
  have h1 := gaussSumZ_mod_four_one p hp0 hp
  rw [GaussSignTheta.tau_eq_gaussSumZ p hp2]
  exact h1

/-- τ(χ_p) = i·√p при p ≡ 3 (mod 4) (мост к signGoal_threeModFour). -/
theorem signGoal_threeModFour (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) :
    GaussSums.signGoal_threeModFour p hp := by
  unfold GaussSums.signGoal_threeModFour
  have hp0 : 0 < p := by omega
  have hp2 : p ≠ 2 := by omega
  have h1 := gaussSumZ_mod_four_three p hp0 hp
  rw [GaussSignTheta.tau_eq_gaussSumZ p hp2]
  exact h1

end GaussSignTheta4
