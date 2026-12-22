import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import gauss_sums_probe

/-!
# gauss_sign_theta.lean — C3a: ЗНАК гауссовой суммы квадратичного характера ТЕТА-ПУТЁМ
(namespace `GaussSignTheta`)

## Цель (теорема Гаусса 1801 о знаке)
Для нечётного простого p, τ(χ_p) = Σ_{a mod p} χ_p(a)·e^{2πia/p} = Σ_{a} e^{2πia²/p} (мост —
`GaussSums.tau_eq_quadraticGaussSum`, доказан в gauss_sums_probe.lean):
* p ≡ 1 (mod 4): τ(χ_p) = +√p;
* p ≡ 3 (mod 4): τ(χ_p) = i·√p.
Здесь √p в ℂ = `(Real.sqrt (p : ℝ) : ℂ)` (положительная ветвь). Из `GaussSums.gauss_sq`/
`gauss_abs_sq` уже известно τ² = χ(−1)·p, |τ|² = p, т.е. остаётся ВЫБРАТЬ знак среди
{±√p} (p ≡ 1 mod 4) / {±i√p} (p ≡ 3 mod 4).

## Тета-инфраструктура mathlib (ВСЁ ПОДТВЕРЖДЕНО #check'ами ниже, rc = 0)
* `jacobiTheta (τ : ℂ) := ∑' n : ℤ, cexp (π * I * n ^ 2 * τ)` — ряд сходится при im τ > 0
  (`summable_jacobiTheta₂_term_iff`), при im τ ≤ 0 полагается 0 (`jacobiTheta₂_undef`);
* **модулярное преобразование** `jacobiTheta₂_functional_equation (z τ : ℂ)`:
  `jacobiTheta₂ z τ = 1 / (-I * τ) ^ (1/2 : ℂ) * cexp (-π * I * z ^ 2 / τ) *
   jacobiTheta₂ (z / τ) (-1 / τ)` (безусловное равенство в ℂ; для im τ ≤ 0 обе части 0);
  при z = 0 (связка `jacobiTheta_eq_jacobiTheta₂`) — одномерная форма
  `jacobiTheta τ = 1 / (-I * τ) ^ (1/2 : ℂ) * jacobiTheta (-1 / τ)` (доказана здесь как
  `jacobiTheta_functional_equation_complex`);
* один-переменная форма для τ ∈ ℍ: `jacobiTheta_S_smul (τ : ℍ)`:
  `jacobiTheta ↑(ModularGroup.S • τ) = (-I * τ) ^ (1/2 : ℂ) * jacobiTheta τ`;
* гауссово-пуассоново ядро `Complex.tsum_exp_neg_quadratic (a : ℂ) (ha : 0 < a.re) (b : ℂ)`:
  `∑' n, cexp (-π * a * n ^ 2 + 2 * π * b * n) = 1 / a ^ (1/2 : ℂ) *
   ∑' n, cexp (-π / a * (n + I * b) ^ 2)` — ПОЗВОЛЯЕТ вычислять суммы по сдвинутым
  гауссианам `Σ_m e^{-π·A·(m+s)²}` БЕЗ римановых сумм (см. §5, шаг 2);
* периодичность `exp`: `exp_two_pi_mul_I : exp (2 * π * I) = 1`, `exp_int_mul` и
  `exp_int_mul_two_pi_mul_I` — отсюда целочисленные фазовые тождества e^{2πi·k} = 1;
* границы: `norm_jacobiTheta_sub_one_le`, `isBigO_at_im_infty_jacobiTheta_sub_one` (не нужны
  для знака напрямую — знак идёт через предел t → 0⁺, см. §5);
* гауссов интеграл: `integral_gaussian (b : ℝ) : ∫ x, exp (-b * x ^ 2) = √(π / b)`,
  `integral_gaussian_complex` (для римановой альтернативы §5, не обязателен).

## Что доказано в этом файле (0 sorry/axiom/admit/unsafe; rc = 0)
§3: `cexp_two_pi_mul_int`, `cexp_two_pi_mul_nat` — целочисленная периодичность e^{2πi·k}=1;
     `jacobiTheta_functional_equation_complex` — одномерное ФУ θ(τ) = (−iτ)^{−1/2}·θ(−1/τ);
     `jacobiTheta_pureImag` — θ(i·t) = Σ'_n e^{−πtn²} (t : ℝ);
     `jacobiTheta_pureImag_conj` — θ(i·t) вещественно при t : ℝ;
     `jacobiTheta_im_fe` — вещественное ФУ θ(i·x) = x^{−1/2}·θ(i/x) (0 < x);
     `jacobiTheta_im_fe_sqrt` — та же формула в Real.sqrt: θ(i/x) = √x·θ(i·x);
     `theta_summand_decay`, `theta_phase_modp`, `theta_phase_mod4`,
     `theta_modp_term`, `theta_mod4_term` — ТОЧНЫЕ поточечные разложения членов ряда θ по
     вычетам mod p (в точке 2/p + it) и mod 4 (в точке −p/2 + it): фаза e^{2πi·a²/p}
     (соотв. e^{−iπpa²/2}) отделяется от затухания e^{−πt·n²};
§4: `stdAddChar_sq_eq_exp`, `sum_zmod_eq_sum_range`, `quadraticGaussSum_eq_gaussSumZ` —
     мост ZMod-суммы `GaussSums.quadraticGaussSum` к явной ℤ-форме
     `gaussSumZ p = Σ_{a < p} e^{2πi·a²/p}`; **`tau_eq_gaussSumZ`** — итоговый мост
     τ(χ_p) = gaussSumZ p (композиция с `GaussSums.tau_eq_quadraticGaussSum`).

## def-ЦЕЛИ ЗНАКА + строгий план продолжения (оценка объёма в конце)
Знаковые цели: `signGoal_threeModFour` (τ = i√p при p % 4 = 3), `signGoal_oneModFour`
(τ = √p при p % 4 = 1); аналитические цели шагов 3–5 вывода: `thetaGaussLimit`,
`thetaSqrtLimitRight`, `thetaModFourLimit` (все — Prop; см. §5). Полный вывод знака из
θ-ФУ = 6 шагов, см. §5: (1) разложение θ(2/p+it) по вычетам (точно — поточечная часть
`theta_modp_term` доказана; осталось: перестановка tsum Σ'_n = Σ_{a<p}Σ'_m);
(2) Пуассон для сдвинутых гауссиан (mathlib: `Complex.tsum_exp_neg_quadratic`):
√t·Σ_m e^{−πt(mp+a)²} = (1/p)·Σ_k e^{−πk²/(tp²)}·e^{−2πika/p} → 1/p при t → 0⁺;
(3) отсюда √t·θ(2/p + it) → G(p)/p (G(p) = `gaussSumZ p`, цель `thetaGaussLimit`);
(4) θ(2/p+it) = (1/(−iτ_t)^{1/2})·θ(η_t), η_t = −1/τ_t → −p/2 + i·0⁺ (ФУ
`jacobiTheta_functional_equation_complex`, цель `thetaSqrtLimitRight`);
(5) √δ·θ(−p/2 + iδ) → (1 + e^{−iπp/2})/2 (разложение mod 4 — поточечная часть
`theta_mod4_term` доказана — + Пуассон с p ↦ 4; цель `thetaModFourLimit`);
(6) сборка: G(p) = √p·(1 + e^{−iπp/2})/(1 − i) = √p (p ≡ 1 mod 4), i√p (p ≡ 3 mod 4).
Каждый шаг оставляет ровно один «аналитический» предел (сходимость √t·Σ_m e^{−πt(mp+a)²}
→ 1/p), который сводится к геометрической оценке хвоста Σ_{k≠0} e^{−πk²/(tp²)} ≤
2·e^{−π/(tp²)}/(1 − e^{−π/(tp²)}) — БЕЗ римановых сумм. Объём продолжения: ~600–900 строк
Lean (4–7 дней), см. §5 «Что осталось» в конце файла.
-/

noncomputable section

open Complex Real Filter Topology
open scoped Real BigOperators ComplexConjugate Topology

namespace GaussSignTheta

-- =====================================================================
-- §1. #CHECK-ОТЧЁТ: тета-API mathlib (сигнатуры подтверждены, rc = 0)
-- =====================================================================

#check jacobiTheta
#check jacobiTheta₂
#check jacobiTheta_eq_jacobiTheta₂
#check jacobiTheta₂_functional_equation
#check jacobiTheta_S_smul
#check jacobiTheta_two_add
#check norm_jacobiTheta_sub_one_le
#check continuousAt_jacobiTheta
#check differentiableAt_jacobiTheta
#check jacobiTheta₂_conj
#check hasSum_jacobiTheta₂_term
#check summable_jacobiTheta₂_term_iff
#check Complex.tsum_exp_neg_quadratic
#check Complex.tsum_exp_neg_mul_int_sq
#check Real.tsum_exp_neg_mul_int_sq
#check integral_gaussian
#check exp_two_pi_mul_I
#check exp_int_mul
#check exp_int_mul_two_pi_mul_I
#check Complex.ofReal_cpow
#check continuousAt_cpow_const
#check Complex.norm_exp
#check Equiv.tsum_eq
#check tsum_congr
#check tsum_mul_left
#check tsum_neg
#check conj_tsum
#check ofReal_tsum
#check Real.sqrt_eq_rpow
#check Real.sqrt_inv
#check Real.sq_sqrt
#check ZMod.intCast_zmod_eq_zero_iff_dvd
#check GaussSums.tau
#check GaussSums.quadraticGaussSum
#check GaussSums.tau_eq_quadraticGaussSum
#check GaussSums.gauss_sq
#check GaussSums.gauss_abs_sq
#check GaussSums.gauss_sq_of_mod_four
#check GaussSums.stdAddChar_exp

-- =====================================================================
-- §2. ОПРЕДЕЛЕНИЯ: объекты аналитического вывода знака
-- =====================================================================

/-- ЦЕЛЬ C3a, p ≡ 3 (mod 4): τ(χ_p) = i·√p. Тот же Prop, что
`GaussSums.signGoal_threeModFour` (определение знака в gauss_sums_probe.lean §4). -/
def signGoal_threeModFour (p : ℕ) [Fact p.Prime] (_hp : p % 4 = 3) : Prop :=
  GaussSums.tau p = Complex.I * (Real.sqrt (p : ℝ) : ℂ)

/-- ЦЕЛЬ C3a, p ≡ 1 (mod 4): τ(χ_p) = √p. Тот же Prop, что `GaussSums.signGoal_oneModFour`. -/
def signGoal_oneModFour (p : ℕ) [Fact p.Prime] (_hp : p % 4 = 1) : Prop :=
  GaussSums.tau p = (Real.sqrt (p : ℝ) : ℂ)

/-- Квадратичная гауссова сумма в ЯВНОЙ ℤ-форме (a = 0..p−1 целые):
G(p) = Σ_{a=0}^{p−1} e^{2πi·a²/p}. Эквивалентна `GaussSums.quadraticGaussSum`
(мост доказан в §4 как `quadraticGaussSum_eq_gaussSumZ`). Эта форма — естественный
объект аналитического (тета) вывода знака. -/
def gaussSumZ (p : ℕ) : ℂ :=
  (Finset.range p).sum (fun a : ℕ => cexp (2 * π * I * ((a : ℂ) ^ 2) / (p : ℂ)))

/-- Точка верхней полуплоскости, в которой θ имеет p-периодическую фазу:
τ_t = 2/p + i·t (t > 0); cexp (π·i·n²·τ_t) = e^{2πi·n²/p}·e^{−π·t·n²} — «фаза по mod p». -/
def thetaTau (p : ℕ) (t : ℝ) : ℂ :=
  (2 : ℂ) / (p : ℂ) + Complex.I * (t : ℂ)

/-- Образ точки `thetaTau p t` под действием S : τ ↦ −1/τ (аргумент θ в ФУ справа):
η_t = −1/τ_t → −p/2 + i·0⁺ при t → 0⁺. -/
def thetaTauS (p : ℕ) (t : ℝ) : ℂ :=
  -1 / thetaTau p t

/-- Фаза mod 4 (точка −p/2 на вещественной оси): c_a = e^{−i·π·p·a²/2}, a = 0..3
(при p ≡ 1 (mod 4): c = (1, −i, 1, −i); при p ≡ 3 (mod 4): c = (1, i, 1, i)). -/
def fourPhase (p a : ℕ) : ℂ :=
  cexp (-π * Complex.I * (p : ℂ) * ((a : ℂ) ^ 2) / 2)

/-- ШАГ 5 вывода (§5): предел √δ·θ(−p/2 + i·δ) при δ → 0⁺: разложение по вычетам
mod 4 (лемма `theta_mod4_term`) + Пуассон дают (1 + e^{−iπp/2})/2. Для p ≡ 1 (mod 4)
это (1 − i)/2, для p ≡ 3 (mod 4) — (1 + i)/2; знак входит через e^{−iπp/2} = −i / i. -/
def thetaModFourLimit (p : ℕ) : Prop :=
  Tendsto (fun δ : ℝ => (Real.sqrt δ : ℂ) * jacobiTheta
      (-(p : ℂ) / 2 + Complex.I * (δ : ℂ)))
    (𝓝[>] (0 : ℝ)) (𝓝 ((1 + cexp (-π * Complex.I * (p : ℂ) / 2)) / 2))

/-- ШАГ 3 вывода (§5): √t·θ(2/p + i·t) → G(p)/p при t → 0⁺, где G(p) = `gaussSumZ p`
(разложение θ(2/p + it) по вычетам mod p — лемма `theta_modp_term` — затем Пуассон
`Complex.tsum_exp_neg_quadratic` для каждого класса: √t·Σ_m e^{−πt(mp+a)²} → 1/p). -/
def thetaGaussLimit (p : ℕ) : Prop :=
  Tendsto (fun t : ℝ => (Real.sqrt t : ℂ) * jacobiTheta (thetaTau p t))
    (𝓝[>] (0 : ℝ)) (𝓝 (gaussSumZ p / (p : ℂ)))

/-- ШАГ 4 вывода (§5): перенос предела через ФУ. Из θ(τ_t) = (−i·τ_t)^{−1/2}·θ(η_t) и
шага 3: √t·θ(η_t) → (−2i/p)^{1/2}·G(p)/p; с другой стороны (шаги 5–6)
√t·θ(η_t) → (1 + e^{−iπp/2})/p (√t/√δ_t → 2/p, δ_t = im η_t; шаг 5 даёт
√δ·θ(−p/2+iδ) → (1+e^{−iπp/2})/2). Сборка шагов 3–6 даёт
G(p) = (1 + e^{−iπp/2})·(−2i/p)^{−1/2} = √p·(1+e^{−iπp/2})/(1−i): = √p при
p ≡ 1 (mod 4), = i·√p при p ≡ 3 (mod 4) — см. `signGoal_oneModFour`/`signGoal_threeModFour`.
Ниже — Prop-цель предела шага 4 (в форме, следующей из ФУ и шага 3). -/
def thetaSqrtLimitRight (p : ℕ) : Prop :=
  Tendsto (fun t : ℝ => (Real.sqrt t : ℂ) * jacobiTheta (thetaTauS p t))
    (𝓝[>] (0 : ℝ)) (𝓝 ((1 + cexp (-π * Complex.I * (p : ℂ) / 2)) / (p : ℂ)))

-- =====================================================================
-- §3. ДОКАЗАННЫЕ ЛЕММЫ: фундамент вывода
-- =====================================================================
-- §3. ДОКАЗАННЫЕ ЛЕММЫ: фундамент вывода
-- =====================================================================

/-- Целочисленная периодичность экспоненты: e^{2πi·k} = 1 для k : ℤ. -/
lemma cexp_two_pi_mul_int (k : ℤ) : cexp (2 * π * I * (k : ℂ)) = 1 := by
  rw [(by ring : (2 * π * I * (k : ℂ) : ℂ) = (k : ℂ) * (2 * π * I))]
  rw [exp_int_mul, exp_two_pi_mul_I, one_zpow]

/-- e^{2πi·k} = 1 для k : ℕ (следствие). -/
lemma cexp_two_pi_mul_nat (k : ℕ) : cexp (2 * π * I * (k : ℂ)) = 1 := by
  exact_mod_cast cexp_two_pi_mul_int (k : ℤ)

/-- **Одномерное функциональное уравнение Якоби** (безусловно в ℂ; при im τ ≤ 0
обе части равны 0 по соглашению `jacobiTheta₂_undef`):
θ(τ) = (−i·τ)^{−1/2}·θ(−1/τ). Следствие `jacobiTheta₂_functional_equation` при z = 0. -/
lemma jacobiTheta_functional_equation_complex (τ : ℂ) :
    jacobiTheta τ = 1 / (-Complex.I * τ) ^ (1 / 2 : ℂ) * jacobiTheta (-1 / τ) := by
  rw [jacobiTheta_eq_jacobiTheta₂ τ, jacobiTheta_eq_jacobiTheta₂ (-1 / τ)]
  rw [jacobiTheta₂_functional_equation 0 τ]
  simp

/-- Значение θ на мнимой оси как сумма вещественных затухающих экспонент:
θ(i·t) = Σ'_n e^{−π·t·n²} (t : ℝ; равенство рядов поточечно, без условий сходимости). -/
lemma jacobiTheta_pureImag (t : ℝ) :
    jacobiTheta (Complex.I * (t : ℂ)) = ∑' n : ℤ, cexp (-π * (t : ℂ) * ((n : ℂ) ^ 2)) := by
  unfold jacobiTheta
  apply tsum_congr
  intro n
  have h : π * I * (n : ℂ) ^ 2 * (I * (t : ℂ)) = -π * (t : ℂ) * (n : ℂ) ^ 2 := by
    calc
      π * I * (n : ℂ) ^ 2 * (I * (t : ℂ)) = (π * (t : ℂ) * (n : ℂ) ^ 2) * (I * I) := by ring
      _ = (π * (t : ℂ) * (n : ℂ) ^ 2) * (-1 : ℂ) := by rw [Complex.I_mul_I]
      _ = -π * (t : ℂ) * (n : ℂ) ^ 2 := by ring
  rw [h]

/-- θ(i·t) вещественно для вещественного t: conj (θ(i·t)) = θ(i·t).
(Следствие `jacobiTheta₂_conj`; понадобится при сравнении ветвей √ в ФУ.) -/
lemma jacobiTheta_pureImag_conj (t : ℝ) :
    conj (jacobiTheta (Complex.I * (t : ℂ))) = jacobiTheta (Complex.I * (t : ℂ)) := by
  rw [jacobiTheta_eq_jacobiTheta₂]
  rw [jacobiTheta₂_conj]
  simp

/-- **Вещественная тета-модулярность** (Пуассон для гауссовой на мнимой оси):
для 0 < x: θ(i·x) = x^{−1/2}·θ(i/x). Частный случай ФУ при τ = i·x. -/
lemma jacobiTheta_im_fe (x : ℝ) (hx : 0 < x) :
    jacobiTheta (Complex.I * (x : ℂ)) =
      1 / (x : ℂ) ^ (1 / 2 : ℂ) * jacobiTheta (Complex.I / (x : ℂ)) := by
  have hfe := jacobiTheta_functional_equation_complex (Complex.I * (x : ℂ))
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hx
  have h₁ : -1 / (Complex.I * (x : ℂ)) = Complex.I / (x : ℂ) := by
    calc
      -1 / (Complex.I * (x : ℂ)) = -1 * (Complex.I * (x : ℂ))⁻¹ := by rw [div_eq_mul_inv]
      _ = -1 * ((x : ℂ)⁻¹ * (Complex.I)⁻¹) := by rw [mul_inv_rev]
      _ = -1 * ((x : ℂ)⁻¹ * -Complex.I) := by rw [Complex.inv_I]
      _ = Complex.I / (x : ℂ) := by
        rw [div_eq_mul_inv]
        ring
  have h₂ : -Complex.I * (Complex.I * (x : ℂ)) = (x : ℂ) := by
    calc
      -Complex.I * (Complex.I * (x : ℂ)) = (-(Complex.I * Complex.I)) * (x : ℂ) := by ring
      _ = -(-1 : ℂ) * (x : ℂ) := by rw [Complex.I_mul_I]
      _ = (x : ℂ) := by ring
  rw [h₁] at hfe
  rwa [h₂] at hfe

/-- Та же формула через `Real.sqrt`: θ(i/x) = √x·θ(i·x) для 0 < x
(эквивалентная перестановка `jacobiTheta_im_fe`, умноженная на √x ≠ 0). -/
lemma jacobiTheta_im_fe_sqrt (x : ℝ) (hx : 0 < x) :
    jacobiTheta (Complex.I / (x : ℂ)) = (Real.sqrt x : ℂ) * jacobiTheta (Complex.I * (x : ℂ)) := by
  have hfe := jacobiTheta_im_fe x hx
  have hhalf : (1 / 2 : ℂ) = (((1 / 2 : ℝ)) : ℂ) := by
    exact (Complex.ofReal_div (1 : ℝ) (2 : ℝ)).symm
  have hsq : (x : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt x : ℂ) := by
    rw [hhalf, ← Complex.ofReal_cpow (le_of_lt hx) (1 / 2 : ℝ)]
    congr 1
    exact (Real.sqrt_eq_rpow x).symm
  have hs0 : (Real.sqrt x : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (Real.sqrt_pos.2 hx))
  have hfe' : (1 / (Real.sqrt x : ℂ)) * jacobiTheta (Complex.I / (x : ℂ)) =
      jacobiTheta (Complex.I * (x : ℂ)) := by
    rw [hsq] at hfe
    exact hfe.symm
  calc
    jacobiTheta (Complex.I / (x : ℂ)) =
        (Real.sqrt x : ℂ) * ((1 / (Real.sqrt x : ℂ)) * jacobiTheta (Complex.I / (x : ℂ))) := by
          rw [← mul_assoc, one_div, mul_inv_cancel₀ hs0, one_mul]
    _ = (Real.sqrt x : ℂ) * jacobiTheta (Complex.I * (x : ℂ)) := by rw [hfe']

/-- Общий шаг разложения члена θ-ряда: затухание отделяется от фазы:
cexp (π·i·n²·(u + i·t)) = cexp (π·i·n²·u) · cexp (−π·t·n²)  (n, u : ℂ; t : ℝ). -/
lemma theta_summand_decay (u n : ℂ) (t : ℝ) :
    cexp (π * I * n ^ 2 * (u + I * (t : ℂ))) =
      cexp (π * I * n ^ 2 * u) * cexp (-π * (t : ℂ) * n ^ 2) := by
  have hIt : π * I * n ^ 2 * (I * (t : ℂ)) = -π * (t : ℂ) * n ^ 2 := by
    calc π * I * n ^ 2 * (I * (t : ℂ)) = (π * (t : ℂ) * n ^ 2) * (I * I) := by ring
      _ = (π * (t : ℂ) * n ^ 2) * (-1 : ℂ) := by rw [Complex.I_mul_I]
      _ = -π * (t : ℂ) * n ^ 2 := by ring
  calc
    cexp (π * I * n ^ 2 * (u + I * (t : ℂ)))
        = cexp (π * I * n ^ 2 * u + π * I * n ^ 2 * (I * (t : ℂ))) := by
          congr 1
          rw [mul_add]
    _ = cexp (π * I * n ^ 2 * u) * cexp (π * I * n ^ 2 * (I * (t : ℂ))) := by
          rw [Complex.exp_add]
    _ = cexp (π * I * n ^ 2 * u) * cexp (-π * (t : ℂ) * n ^ 2) := by rw [hIt]

/-- **Фаза mod p** (поточечно, n = a + p·m): e^{π·i·n²·(2/p)} = e^{2πi·a²/p}:
разность показателей 2πi·(2am + pm²) ∈ 2πi·ℤ. (a, m, p : ℤ; p ≠ 0.) -/
lemma theta_phase_modp (p a m : ℤ) (hp : (p : ℂ) ≠ 0) :
    cexp (π * I * (((a + p * m : ℤ) : ℂ) ^ 2) * ((2 : ℂ) / (p : ℂ))) =
      cexp (2 * π * I * ((a : ℂ) ^ 2) / (p : ℂ)) := by
  let n : ℤ := a + p * m
  let j : ℤ := 2 * a * m + m * m * p
  have hx : (((n : ℂ) ^ 2) - (a : ℂ) ^ 2) = (p : ℂ) * (j : ℂ) := by
    dsimp [n, j]
    push_cast
    ring
  have hx' : (n : ℂ) ^ 2 = (a : ℂ) ^ 2 + (p : ℂ) * (j : ℂ) := by
    calc
      (n : ℂ) ^ 2 = (a : ℂ) ^ 2 + ((n : ℂ) ^ 2 - (a : ℂ) ^ 2) := by ring
      _ = (a : ℂ) ^ 2 + (p : ℂ) * (j : ℂ) := by rw [hx]
  have hphase : π * I * (n : ℂ) ^ 2 * ((2 : ℂ) / (p : ℂ)) =
      2 * π * I * ((a : ℂ) ^ 2) / (p : ℂ) + 2 * π * I * (j : ℂ) := by
    calc
      π * I * (n : ℂ) ^ 2 * ((2 : ℂ) / (p : ℂ)) = (2 * π * I * (n : ℂ) ^ 2) / (p : ℂ) := by ring
      _ = (2 * π * I * ((a : ℂ) ^ 2 + (p : ℂ) * (j : ℂ))) / (p : ℂ) := by rw [hx']
      _ = (2 * π * I * (a : ℂ) ^ 2) / (p : ℂ) + 2 * π * I * (j : ℂ) := by
        field_simp [hp]
  calc
    cexp (π * I * (n : ℂ) ^ 2 * ((2 : ℂ) / (p : ℂ)))
        = cexp (2 * π * I * ((a : ℂ) ^ 2) / (p : ℂ) + 2 * π * I * (j : ℂ)) := by
          rw [hphase]
    _ = cexp (2 * π * I * ((a : ℂ) ^ 2) / (p : ℂ)) * cexp (2 * π * I * (j : ℂ)) := by
          rw [Complex.exp_add]
    _ = cexp (2 * π * I * ((a : ℂ) ^ 2) / (p : ℂ)) := by
          rw [cexp_two_pi_mul_int j, mul_one]

/-- Поточечное разложение члена ряда θ в точке τ_t = 2/p + i·t по вычету mod p
(n = a + p·m): e^{π·i·n²·τ_t} = e^{2πi·a²/p} · e^{−π·t·n²}. -/
lemma theta_modp_term (p a m : ℤ) (t : ℝ) (hp : (p : ℂ) ≠ 0) :
    cexp (π * I * (((a + p * m : ℤ) : ℂ) ^ 2) *
        ((2 : ℂ) / (p : ℂ) + I * (t : ℂ))) =
      cexp (2 * π * I * ((a : ℂ) ^ 2) / (p : ℂ)) *
        cexp (-π * (t : ℂ) * (((a + p * m : ℤ) : ℂ) ^ 2)) := by
  rw [theta_summand_decay ((2 : ℂ) / (p : ℂ)) ((a + p * m : ℤ) : ℂ) t]
  congr 1
  exact theta_phase_modp p a m hp

/-- **Фаза mod 4** (поточечно, n = a + 4·m): e^{π·i·n²·(−p/2)} = e^{−i·π·p·a²/2}:
разность показателей −2πi·p·(2am + 4m²) ∈ 2πi·ℤ. (a, m, p : ℤ; p ≠ 0.) -/
lemma theta_phase_mod4 (p m a : ℤ) (hp : (p : ℂ) ≠ 0) :
    cexp (π * I * (((a + 4 * m : ℤ) : ℂ) ^ 2) * (-(p : ℂ) / 2)) =
      cexp (-π * I * (p : ℂ) * ((a : ℂ) ^ 2) / 2) := by
  let n : ℤ := a + 4 * m
  let j : ℤ := -(p * (2 * a * m + 4 * m * m))
  have hx : (((n : ℂ) ^ 2) - (a : ℂ) ^ 2) = (4 : ℂ) * (2 * (a : ℂ) * (m : ℂ) + 4 * (m : ℂ) ^ 2) := by
    dsimp [n]
    push_cast
    ring
  have hj : (j : ℂ) = -(p : ℂ) * (2 * (a : ℂ) * (m : ℂ) + 4 * (m : ℂ) ^ 2) := by
    dsimp [j]
    push_cast
    ring
  have hphase : π * I * (n : ℂ) ^ 2 * (-(p : ℂ) / 2) =
      -π * I * (p : ℂ) * ((a : ℂ) ^ 2) / 2 + 2 * π * I * (j : ℂ) := by
    calc
      π * I * (n : ℂ) ^ 2 * (-(p : ℂ) / 2) = -π * I * (p : ℂ) * (n : ℂ) ^ 2 / 2 := by ring
      _ = -π * I * (p : ℂ) * ((a : ℂ) ^ 2 + ((n : ℂ) ^ 2 - (a : ℂ) ^ 2)) / 2 := by
        congr 2
        ring
      _ = -π * I * (p : ℂ) * ((a : ℂ) ^ 2 + (4 : ℂ) * (2 * (a : ℂ) * (m : ℂ) + 4 * (m : ℂ) ^ 2)) / 2 := by
        rw [hx]
      _ = -π * I * (p : ℂ) * ((a : ℂ) ^ 2) / 2 + 2 * π * I * (j : ℂ) := by
        rw [hj]
        field_simp
        ring
  calc
    cexp (π * I * (n : ℂ) ^ 2 * (-(p : ℂ) / 2))
        = cexp (-π * I * (p : ℂ) * ((a : ℂ) ^ 2) / 2 + 2 * π * I * (j : ℂ)) := by
          rw [hphase]
    _ = cexp (-π * I * (p : ℂ) * ((a : ℂ) ^ 2) / 2) * cexp (2 * π * I * (j : ℂ)) := by
          rw [Complex.exp_add]
    _ = cexp (-π * I * (p : ℂ) * ((a : ℂ) ^ 2) / 2) := by
          rw [cexp_two_pi_mul_int j, mul_one]

/-- Поточечное разложение члена ряда θ в точке −p/2 + i·t по вычету mod 4
(n = a + 4·m): e^{π·i·n²·(−p/2 + i·t)} = e^{−iπp·a²/2}·e^{−π·t·n²}. -/
lemma theta_mod4_term (p m a : ℤ) (t : ℝ) (hp : (p : ℂ) ≠ 0) :
    cexp (π * I * (((a + 4 * m : ℤ) : ℂ) ^ 2) *
        (-(p : ℂ) / 2 + I * (t : ℂ))) =
      cexp (-π * I * (p : ℂ) * ((a : ℂ) ^ 2) / 2) *
        cexp (-π * (t : ℂ) * (((a + 4 * m : ℤ) : ℂ) ^ 2)) := by
  rw [theta_summand_decay (-(p : ℂ) / 2) ((a + 4 * m : ℤ) : ℂ) t]
  congr 1
  exact theta_phase_mod4 p m a hp

-- =====================================================================
-- §4. МОСТ: `GaussSums.quadraticGaussSum p = gaussSumZ p` (ZMod-сумма ↔ ℤ-форма)
-- =====================================================================

/-- Поточечная фаза: stdAddChar(a²) = e^{2πi·(a.val)²/p} для a : ZMod p
(разность показателей 2πi·((a.val)² / p) ∈ 2πi·ℕ). -/
lemma stdAddChar_sq_eq_exp (p : ℕ) [Fact p.Prime] (a : ZMod p) :
    ZMod.stdAddChar (N := p) (a ^ 2) = cexp (2 * π * I * ((a.val : ℂ) ^ 2) / (p : ℂ)) := by
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Nat.Prime.ne_zero (Fact.out : Nat.Prime p))
  have hsq : (a : ZMod p) ^ 2 = ((a.val : ZMod p)) ^ 2 := by
    exact congrArg (fun x : ZMod p => x ^ 2) (ZMod.natCast_zmod_val a).symm
  have h1 : (a ^ 2 : ZMod p) = (((a.val ^ 2 : ℕ)) : ZMod p) := by
    rw [hsq, ← Nat.cast_pow]
  let q : ℕ := a.val ^ 2 / p
  have h2 : ((a ^ 2 : ZMod p).val) = a.val ^ 2 % p := by
    rw [h1, ZMod.val_natCast p (a.val ^ 2)]
  have hq : (a.val : ℂ) ^ 2 = (p : ℂ) * (q : ℂ) + ((a ^ 2 : ZMod p).val : ℂ) := by
    have hnat := Nat.div_add_mod (a.val ^ 2) p
    calc
      (a.val : ℂ) ^ 2 = ((a.val ^ 2 : ℕ) : ℂ) := by rw [← Nat.cast_pow]
      _ = ((p * (a.val ^ 2 / p) + a.val ^ 2 % p : ℕ) : ℂ) := by
            exact congrArg (fun z : ℕ => (z : ℂ)) hnat.symm
      _ = (p : ℂ) * ((a.val ^ 2 / p : ℕ) : ℂ) + ((a.val ^ 2 % p : ℕ) : ℂ) := by
            push_cast
            rfl
      _ = (p : ℂ) * (q : ℂ) + ((a ^ 2 : ZMod p).val : ℂ) := by
            simp [q, h2]
  have hexp : 2 * π * I * ((a.val : ℂ) ^ 2) / (p : ℂ) =
      2 * π * I * (((a ^ 2 : ZMod p).val : ℂ)) / (p : ℂ) + 2 * π * I * (q : ℂ) := by
    calc
      2 * π * I * ((a.val : ℂ) ^ 2) / (p : ℂ)
          = 2 * π * I * ((p : ℂ) * (q : ℂ) + ((a ^ 2 : ZMod p).val : ℂ)) / (p : ℂ) := by
            rw [hq]
      _ = 2 * π * I * (((a ^ 2 : ZMod p).val : ℂ)) / (p : ℂ) + 2 * π * I * (q : ℂ) := by
            field_simp [hp]
            ring
  rw [GaussSums.stdAddChar_exp p (a ^ 2)]
  calc
    cexp (2 * π * I * (((a ^ 2 : ZMod p).val : ℂ)) / (p : ℂ))
        = cexp (2 * π * I * ((a.val : ℂ) ^ 2) / (p : ℂ)) := by
          rw [hexp, Complex.exp_add, cexp_two_pi_mul_nat q, mul_one]

/-- Переход от суммы по `ZMod p` к сумме по представителям 0..p−1:
Σ_{a : ZMod p} f a = Σ_{n < p} f (n : ZMod p). -/
lemma sum_zmod_eq_sum_range (p : ℕ) [Fact p.Prime] (f : ZMod p → ℂ) :
    (∑ a : ZMod p, f a) = (Finset.range p).sum (fun n : ℕ => f (n : ZMod p)) := by
  classical
  refine Finset.sum_bij (s := Finset.univ) (t := Finset.range p)
    (fun a ha => a.val) ?_ ?_ ?_ ?_
  · intro a ha
    exact Finset.mem_range.mpr (ZMod.val_lt a)
  · intro a₁ ha₁ a₂ ha₂ h
    exact (ZMod.val_injective p) h
  · intro b hb
    refine ⟨(b : ZMod p), Finset.mem_univ _, ?_⟩
    exact ZMod.val_cast_of_lt (Finset.mem_range.mp hb)
  · intro a ha
    rw [ZMod.natCast_zmod_val a]

/-- **Мост**: квадратичная гауссова сумма (ZMod-форма, алгебраическая) равна явной
ℤ-форме `gaussSumZ`: Σ_{a : ZMod p} e^{2πi·a²/p} = Σ_{n=0}^{p−1} e^{2πi·n²/p}. -/
lemma quadraticGaussSum_eq_gaussSumZ (p : ℕ) [Fact p.Prime] (_hp2 : p ≠ 2) :
    GaussSums.quadraticGaussSum p = gaussSumZ p := by
  calc
    GaussSums.quadraticGaussSum p = ∑ a : ZMod p, ZMod.stdAddChar (N := p) (a ^ 2) := rfl
    _ = (Finset.range p).sum (fun n : ℕ => ZMod.stdAddChar (N := p) (((n : ZMod p) ^ 2))) := by
          rw [sum_zmod_eq_sum_range p]
    _ = (Finset.range p).sum (fun n : ℕ =>
          cexp (2 * π * I * ((n : ℂ) ^ 2) / (p : ℂ))) := by
          apply Finset.sum_congr rfl
          intro n hn
          rw [stdAddChar_sq_eq_exp p (n : ZMod p)]
          congr 1
          congr 1
          rw [ZMod.val_cast_of_lt (Finset.mem_range.mp hn)]
    _ = gaussSumZ p := rfl

/-- **Итоговый мост для знака**: τ(χ_p) = G(p) = Σ_{n=0}^{p−1} e^{2πi·n²/p}
(композиция `GaussSums.tau_eq_quadraticGaussSum` и `quadraticGaussSum_eq_gaussSumZ`). -/
theorem tau_eq_gaussSumZ (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    GaussSums.tau p = gaussSumZ p := by
  rw [GaussSums.tau_eq_quadraticGaussSum p hp2, quadraticGaussSum_eq_gaussSumZ p hp2]

/-!
# §5. «Что осталось»: точный вывод знака из θ-ФУ (оценка объёма)

Итог: G(p) = `gaussSumZ p` = Σ_{a=0}^{p−1} e^{2πi·a²/p} связан с θ-функцией
`jacobiTheta` через предел по t → 0⁺ в точке 2/p (фаза e^{2πi·n²/p} p-периодична по n).
Из уже доказанного `tau_eq_gaussSumZ` + `GaussSums.gauss_sq`/`gauss_abs_sq` следует
G(p) ∈ {±√p} (p ≡ 1 mod 4) / {±i√p} (p ≡ 3 mod 4); шаги ниже ВЫБИРАЮТ знак.

## Шаг 1 (перестановка ряда по вычетам; нужен Lean-«водопровод» для tsum)
Точное равенство (поточечная часть доказана: `theta_modp_term`):
θ(2/p + i·t) = Σ_{a=0}^{p−1} e^{2πi·a²/p} · Σ'_{m : ℤ} e^{−π·t·(a+pm)²},   t > 0.
В Lean: θ(2/p + it) = Σ'_{n:ℤ} f(n), f(n) = cexp(π·i·n²·τ_t); разбиение ℤ = ⊔_{a<p}(a + pℤ)
через (a, m) ↦ a + p·m. Инструменты mathlib: `Equiv.tsum_eq` (переиндексация tsum),
`hasSum_jacobiTheta₂_term`/`HasSum.int_rec`-стиль (Bounds.lean так режет ℤ на ℕ∪−ℕ).
Оценка: ~80–150 строк (эквивалентность ℤ ≃ Σ_{a:Fin p}×ℤ или путь через ZMod-классы,
`ZMod.val`/`ZMod.natCast_zmod_val` уже опробованы в §4).

## Шаг 2 (Пуассон для каждого класса; ГОТОВОЕ ядро в mathlib)
`Complex.tsum_exp_neg_quadratic (ha : 0 < a.re) (b)` даёт для A = t·p² > 0, s = a/p:
Σ'_{m:ℤ} cexp (−π·A·(m + s)²) = (1/A)^{1/2}·Σ'_{k:ℤ} cexp (−π·k²/A) · e^{−2πi·k·s}.
(вывод: подстановка a₀ := A⁻¹, b := −i·s в теорему; нужна лишь cpow-алгебра для
(1/A)^{1/2} = (A)^{−1/2}, `Complex.cpow_neg`/`Complex.ofReal_cpow`.)
Дальше — ЕДИНСТВЕННЫЙ нетривиальный аналитический предел (Лемма-рабочая лошадка):
для 0 ≤ s < 1: √t·Σ'_{m} e^{−π·t·p²·(m+s)²} → 1/p при t → 0⁺, т.е.
(1/p)·Σ'_{k} e^{−πk²/(tp²)}·e^{−2πiks} → 1/p. Доказательство: k = 0 член даёт 1/p;
хвост |Σ_{k≠0}·| ≤ (1/p)·2·e^{−π/(tp²)}/(1 − e^{−π/(tp²)}) → 0: поточечно
|e^{−πk²/(tp²)}| ≤ e^{−π|k|/(tp²)} (k² ≥ |k|, k:ℤ), геометрическая сумма
(шаблон: `norm_jacobiTheta_sub_one_le` в OneVariable.lean, `hasSum_geometric_of_lt_one`,
`tendsto_exp_atTop`/`tendsto_exp_comp_nhds_zero`). Оценка: ~80–150 строк.

## Шаг 3 (левый предел; цель `thetaGaussLimit`)
Шаги 1+2: √t·θ(2/p + i·t) = Σ_a e^{2πia²/p}·(√t·T_a(t)) → (1/p)·G(p). Lean: конечная
сумма по a < p из шага 1 (равномерная сходимость по a — оценка шага 2 не зависит от a),
`tendsto`-комбинаторика (Finset.sum внутри Tendsto). Оценка: ~60–100 строк.

## Шаг 4 (перенос через ФУ; цель `thetaSqrtLimitRight`)
θ(τ_t) = (1/(−iτ_t)^{1/2})·θ(η_t) (`jacobiTheta_functional_equation_complex`), так что
√t·θ(η_t) = (−i·τ_t)^{1/2}·√t·θ(τ_t) → (−2i/p)^{1/2}·G(p)/p. Детали: непрерывность
cpow в slitPlane (`continuousAt_cpow_const`, −2i/p ∈ slitPlane: `Complex.mem_slitPlane_iff`),
предел τ_t → 2/p, асимптотика √t/√δ_t → 2/p, где δ_t = im η_t = p²t/(4+p²t²).
Оценка: ~100–150 строк.

## Шаг 5 (правый предел; цель `thetaModFourLimit`)
Разложение по mod 4 в точке −p/2 (поточечно доказано: `theta_mod4_term`): для
n = a+4m: e^{π·i·n²·(−p/2+iδ)} = e^{−iπ·p·a²/2}·e^{−πδ·n²}, коэффициенты a = 0..3:
(1, e^{−iπp/2}, 1, e^{−iπp/2}). Шаг 2 с (p, t) ↦ (4, δ): √δ·θ(−p/2 + iδ) →
(1 + e^{−iπp/2})/2. Затем «поправка на re»: |θ(η_t) − θ(−p/2 + iδ_t)| ≤
Σ_n π·|u_t|·n²·e^{−πδ_t n²} с u_t = re η_t + p/2 = O(t²), δ_t = Θ(t); оценка
Σ_n n²·e^{−πδ n²} ≤ C·δ^{−3/2} (шаблон: `summable_pow_mul_jacobiTheta₂_term_bound` +
геометрическая оценка, как в HurwitzKernelBounds), даёт √t·|θ(η_t) − θ(−p/2+iδ_t)| → 0.
Оценка: ~150–250 строк.

## Шаг 6 (сборка знака; def-цели)
Шаги 3–5: G(p)/p·(−2i/p)^{1/2} = (1 + e^{−iπp/2})/p, т.е.
G(p) = (1 + e^{−iπp/2})·(−2i/p)^{−1/2}. Вычисление константы: (−2i/p)^{1/2} = (1−i)/√p
((−i)^{1/2} = e^{−iπ/4} = (1−i)/√2), e^{−iπp/2}: p ≡ 1 (mod 4) ⟹ −i; p ≡ 3 (mod 4) ⟹ i
(разложение p = 4k + r, `cexp (−π·I/2) = −I`, `cexp (π·I/2) = I`-леммы из exp-свойств
`exp_int_mul`/`exp_two_pi_mul_I`), отсюда G(p) = √p / i√p, и через `tau_eq_gaussSumZ` +
`gauss_sq`/`gauss_abs_sq` — `signGoal_oneModFour`/`signGoal_threeModFour` (τ = √p / i√p).
Оценка: ~100–150 строк (чистая алгебра ℂ/√, тригонометрические значения cexp).

## Сводная оценка продолжения
~600–900 строк Lean, 4–7 дней экспертной работы. Главный риск — шаги 1 (перестановка
tsum по вычетам) и 5 (равномерная оценка хвоста с n²); шаги 2, 6 опираются на готовые
машинные результаты (`Complex.tsum_exp_neg_quadratic`, геометрические суммы).
Альтернатива (если шаг 1 окажется тяжёлым): доказать шаги 3–5 в «свёрнутой» форме через
двойной Пуассон и ZMod-Фурье (взвешивание w(n) = stdAddChar((n:ZMod p)²) периодично) —
поточечная фаза тогда уже доказана в форме, пригодной для `Equiv.tsum_eq` с конечным
множителем ZMod p.
-/

end GaussSignTheta
