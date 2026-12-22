import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import gauss_sign_theta
import gauss_sign_steps

/-!
# gauss_sign_theta2.lean — C3a-ПРОДОЛЖЕНИЕ: аналитическое ядро знака гауссовой суммы через тета

Реализация §5-плана из `gauss_sign_theta.lean` (namespace `GaussSignTheta`):
цель — `GaussSums.signGoalG_threeModFour` / `signGoalG_oneModFour`
(G = Σ_a e^{2πia²/p} = √p при p % 4 = 1, G = i·√p при p % 4 = 3), т.е. по мосту
`GaussSignTheta.tau_eq_gaussSumZ` те же равенства для `GaussSums.tau p`.

Путь (тета-анализ, θ(τ) = Σ'_n e^{πin²τ}):
* ШАГ 1–3 (левая часть): θ(2/p + i·t) разлагается по вычетам mod p
  (`theta_modp_term` + перестановка tsum, лемма `theta_tsum_decomp_mod`), каждый класс
  суммируется формулой Пуассона `Complex.tsum_exp_neg_quadratic` (сдвиг + фаза):
  √t·θ(2/p+i·t) → G(p)/p при t → 0⁺ (цель `thetaGaussLimit`);
* ШАГ 5 (правая часть): θ(−p/2 + i·δ) разлагается по вычетам mod 4
  (`theta_mod4_term` + та же перестановка при m = 4), тот же Пуассон:
  √δ·θ(−p/2+i·δ) → (1 + e^{−iπp/2})/2 (цель `thetaModFourLimit`);
* ШАГ 4/6: ФУ `jacobiTheta_functional_equation_complex` связывает две стороны
  (η_t = −1/τ_t → −p/2 + i·0⁺), из чего G = √p·(1+e^{−iπp/2})/(1−i), и по
  mod-4-случаю p: G = √p (p ≡ 1) / i·√p (p ≡ 3).

Все леммы файла доказаны (0 sorry/axiom/admit/unsafe). rc = 0.
-/

noncomputable section

open Complex Real Filter Topology Finset
open scoped Real BigOperators ComplexConjugate Topology

namespace GaussSignTheta2

open GaussSignTheta

/-! ## §1. Перестановка tsum по вычетам mod m: ℤ ≃ (Fin m) × ℤ, n = a + m·q -/

/-- Биекция `(Fin m) × ℤ ≃ ℤ`: (a, q) ↦ a.val + m·q; обратная — евклидово деление
n = (n mod m) + m·(n div m) (в ℤ: `Int.emod`/`ediv`, остаток в [0, m)). -/
def modProdEquiv (m : ℕ) (hm : 0 < m) : (Fin m × ℤ) ≃ ℤ where
  toFun aq := (aq.1.val : ℤ) + (m : ℤ) * aq.2
  invFun n :=
    (⟨(n % (m : ℤ)).toNat, by
        rw [Int.toNat_lt (Int.emod_nonneg n (by exact_mod_cast (ne_of_gt hm)))]
        exact Int.emod_lt_of_pos n (by exact_mod_cast hm)⟩,
      (n - ((n % (m : ℤ)).toNat : ℤ)) / (m : ℤ))
  left_inv := by
    intro aq
    rcases aq with ⟨a, q⟩
    have hmz : (m : ℤ) ≠ 0 := by exact_mod_cast (ne_of_gt hm)
    have hr : ((a.val : ℤ) + (m : ℤ) * q) % (m : ℤ) = (a.val : ℤ) := by
      calc
        ((a.val : ℤ) + (m : ℤ) * q) % (m : ℤ)
            = (((a.val : ℤ) % (m : ℤ)) + (((m : ℤ) * q) % (m : ℤ))) % (m : ℤ) := by
              rw [Int.add_emod]
        _ = (((a.val : ℤ) % (m : ℤ)) + 0) % (m : ℤ) := by rw [Int.mul_emod_right]
        _ = (a.val : ℤ) % (m : ℤ) := by rw [add_zero, Int.emod_emod]
        _ = (a.val : ℤ) := by
          exact Int.emod_eq_of_lt (by exact_mod_cast Nat.zero_le a.val)
            (by exact_mod_cast a.isLt)
    have hto : ((((a.val : ℤ) + (m : ℤ) * q) % (m : ℤ)).toNat : ℤ) = (a.val : ℤ) := by
      rw [hr]
      exact Int.toNat_of_nonneg (by exact_mod_cast Nat.zero_le a.val)
    apply Prod.ext
    · apply Fin.ext
      exact_mod_cast hto
    · change ((((a.val : ℤ) + (m : ℤ) * q) -
          ((((a.val : ℤ) + (m : ℤ) * q) % (m : ℤ)).toNat : ℤ)) / (m : ℤ)) = q
      rw [hto]
      calc
        ((a.val : ℤ) + (m : ℤ) * q - (a.val : ℤ)) / (m : ℤ) = ((m : ℤ) * q) / (m : ℤ) := by
          congr 1
          ring
        _ = q := by exact Int.mul_ediv_cancel_left q hmz
  right_inv := by
    intro n
    have hmz : (m : ℤ) ≠ 0 := by exact_mod_cast (ne_of_gt hm)
    have hr : ((n % (m : ℤ)).toNat : ℤ) = n % (m : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg n hmz)
    have hsub : n - (n % (m : ℤ)) = (m : ℤ) * (n / (m : ℤ)) := by
      have h := Int.emod_add_mul_ediv n (m : ℤ)
      omega
    calc
      ((n % (m : ℤ)).toNat : ℤ) + (m : ℤ) *
          ((n - ((n % (m : ℤ)).toNat : ℤ)) / (m : ℤ))
          = n % (m : ℤ) + (m : ℤ) * ((n - (n % (m : ℤ))) / (m : ℤ)) := by rw [hr]
      _ = n % (m : ℤ) + (m : ℤ) * (n / (m : ℤ)) := by
        have hdiv : (n - (n % (m : ℤ))) / (m : ℤ) = n / (m : ℤ) := by
          calc
            (n - (n % (m : ℤ))) / (m : ℤ) = ((m : ℤ) * (n / (m : ℤ))) / (m : ℤ) := by rw [hsub]
            _ = n / (m : ℤ) := by exact Int.mul_ediv_cancel_left (n / (m : ℤ)) hmz
        rw [hdiv]
      _ = n := Int.emod_add_mul_ediv n (m : ℤ)
/-- Перестановка tsum по классам вычетов mod m (m > 0): для суммируемого f:
Σ'_n f(n) = Σ'_{a< m} Σ'_q f(a + m·q). -/
lemma tsum_sum_mod (m : ℕ) (hm : 0 < m) (f : ℤ → ℂ) (hf : Summable f) :
    (∑' n : ℤ, f n) = ∑' a : Fin m, ∑' q : ℤ, f ((a.val : ℤ) + (m : ℤ) * q) := by
  let e : (Fin m × ℤ) ≃ ℤ := modProdEquiv m hm
  have h1 : (∑' aq : Fin m × ℤ, f (e aq)) = ∑' n : ℤ, f n := Equiv.tsum_eq e f
  rw [← h1]
  have hpairs : Summable (fun aq : Fin m × ℤ => f (e aq)) :=
    (Equiv.summable_iff e).mpr hf
  have hfib (a : Fin m) : Summable (fun q : ℤ => f (e (a, q))) := by
    have hinj : Function.Injective (fun q : ℤ => (a.val : ℤ) + (m : ℤ) * q) := by
      intro q₁ q₂ hq
      have hmq : (m : ℤ) * q₁ = (m : ℤ) * q₂ := by
        have hq' := congrArg (fun z : ℤ => z - (a.val : ℤ)) hq
        ring_nf at hq'
        exact hq'
      exact mul_left_cancel₀ (by exact_mod_cast (ne_of_gt hm)) hmq
    simpa [Function.comp_def, e, modProdEquiv] using (Summable.comp_injective hf hinj)
  -- Fubini по Fin m × ℤ
  have h2 : (∑' aq : Fin m × ℤ, f (e aq)) =
      ∑' a : Fin m, ∑' q : ℤ, f (e (a, q)) := by
    exact Summable.tsum_prod_uncurry (f := fun (a : Fin m) (q : ℤ) => f (e (a, q)))
      hpairs hfib
  rw [h2]
  refine tsum_congr (fun a => tsum_congr (fun q => ?_))
  rfl

/-- Разложение θ-ряда по классам вычетов mod m: для im τ > 0
θ(τ) = Σ'_{a< m} Σ'_q e^{πi·(a+m·q)²·τ}. -/
theorem theta_tsum_decomp_mod (m : ℕ) (hm : 0 < m) {τ : ℂ} (hτ : 0 < τ.im) :
    jacobiTheta τ =
      ∑' a : Fin m, ∑' q : ℤ,
        cexp (π * I * ((((a.val : ℤ) + (m : ℤ) * q : ℤ) : ℂ) ^ 2) * τ) := by
  let f : ℤ → ℂ := fun n => cexp (π * I * (n : ℂ) ^ 2 * τ)
  have hf : Summable f := by
    have hsum := (summable_jacobiTheta₂_term_iff (0 : ℂ) τ).mpr hτ
    -- jacobiTheta₂_term n 0 τ = cexp (π * I * n ^ 2 * τ)
    simpa [f, jacobiTheta₂_term] using hsum
  calc
    jacobiTheta τ = ∑' n : ℤ, cexp (π * I * (n : ℂ) ^ 2 * τ) := rfl
    _ = ∑' a : Fin m, ∑' q : ℤ, f ((a.val : ℤ) + (m : ℤ) * q) :=
          tsum_sum_mod m hm f hf
    _ = ∑' a : Fin m, ∑' q : ℤ,
          cexp (π * I * ((((a.val : ℤ) + (m : ℤ) * q : ℤ) : ℂ) ^ 2) * τ) := by
          apply tsum_congr
          intro a
          apply tsum_congr
          intro q
          rfl

/-! ## §2. Алгебра cpow/√ и значения экспонент -/

/-- (x : ℂ)^{1/2} = √x для 0 ≤ x. -/
lemma cpow_half_ofReal (x : ℝ) (hx : 0 ≤ x) : (x : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt x : ℂ) := by
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num]
  rw [← Complex.ofReal_cpow hx (1 / 2 : ℝ)]
  congr 1
  exact (Real.sqrt_eq_rpow x).symm

/-- (x : ℂ)^{−1/2} = (√x)⁻¹ для 0 ≤ x. -/
lemma cpow_neg_half_ofReal (x : ℝ) (hx : 0 ≤ x) :
    (x : ℂ) ^ (-(1 / 2 : ℂ)) = ((Real.sqrt x : ℂ)⁻¹) := by
  rw [Complex.cpow_neg]
  rw [cpow_half_ofReal x hx]

/-- x^{1/2}·x^{−1/2} = 1 при x ≠ 0. -/
lemma cpow_half_mul_neg_half (x : ℂ) (hx : x ≠ 0) :
    x ^ (1 / 2 : ℂ) * x ^ (-(1 / 2 : ℂ)) = 1 := by
  rw [← Complex.cpow_add (x := x) (1 / 2 : ℂ) (-(1 / 2 : ℂ)) hx]
  have h : (1 / 2 : ℂ) + -(1 / 2 : ℂ) = 0 := by ring
  rw [h, Complex.cpow_zero]

/-- √(t·p²) = √t·p при t ≥ 0, p ≥ 0. -/
lemma sqrt_mul_sq {t : ℝ} (ht : 0 ≤ t) (p : ℝ) (hp : 0 ≤ p) :
    Real.sqrt (t * p ^ 2) = Real.sqrt t * p := by
  calc
    Real.sqrt (t * p ^ 2) = Real.sqrt t * Real.sqrt (p ^ 2) := Real.sqrt_mul ht _
    _ = Real.sqrt t * |p| := by rw [Real.sqrt_sq_eq_abs]
    _ = Real.sqrt t * p := by rw [abs_of_nonneg hp]

/-- √t ≠ 0 при 0 < t. -/
lemma sqrt_ne_zero_of_pos {t : ℝ} (ht : 0 < t) : Real.sqrt t ≠ 0 :=
  ne_of_gt (Real.sqrt_pos_of_pos ht)

/-! ## §3. Формула Пуассона для сдвинутых гауссиан -/

/-- Сдвинутая гауссова сумма: S(x,s) = Σ'_m e^{−πx(m+s)²} (x > 0, s : ℝ). -/
def shiftedThetaSum (x s : ℝ) : ℂ :=
  ∑' m : ℤ, cexp (-π * (x : ℂ) * (((m : ℂ) + (s : ℂ)) ^ 2))

/-- Пуассонова сумма (со сдвигом-фазой): P(x,s) = Σ'_k e^{−πk²/x}·e^{2πIks}. -/
def gaussPoissonSum (x s : ℝ) : ℂ :=
  ∑' k : ℤ, cexp (-π * (k : ℂ) ^ 2 / (x : ℂ)) * cexp (2 * π * I * (k : ℂ) * (s : ℂ))

/-- **Пуассон**: √x·S(x,s) = P(x,s) для 0 < x (следствие
`Complex.tsum_exp_neg_quadratic` при a := 1/x, b := I·s). -/
lemma gaussPoisson_shift_mul_sqrt (x s : ℝ) (hx : 0 < x) :
    (Real.sqrt x : ℂ) * shiftedThetaSum x s = gaussPoissonSum x s := by
  have hxz : (x : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hx)
  have ha : 0 < ((x : ℂ)⁻¹).re := by
    rw [Complex.inv_re]
    rw [Complex.ofReal_re, Complex.normSq_ofReal]
    exact div_pos hx (mul_pos hx hx)
  have h := Complex.tsum_exp_neg_quadratic (a := (x : ℂ)⁻¹) (b := I * (s : ℂ)) ha
  -- левая часть теоремы = P(x,s)
  have hL : (∑' n : ℤ, cexp (-π * (x : ℂ)⁻¹ * (n : ℂ) ^ 2 + 2 * π * (I * (s : ℂ)) * (n : ℂ))) =
      gaussPoissonSum x s := by
    rw [gaussPoissonSum]
    apply tsum_congr
    intro n
    rw [← Complex.exp_add]
    congr 1
    field_simp [hxz]
  -- правая часть: показатель −π/(1/x)·(n − s)², переиндексация n ↦ −n
  have hII : I * (I * (s : ℂ)) = -(s : ℂ) := by
    rw [← mul_assoc, Complex.I_mul_I]
    ring
  have harg (n : ℤ) : -π / (x : ℂ)⁻¹ * (((n : ℂ) + I * (I * (s : ℂ))) ^ 2) =
      -π * (x : ℂ) * (((n : ℂ) - (s : ℂ)) ^ 2) := by
    calc
      -π / (x : ℂ)⁻¹ * (((n : ℂ) + I * (I * (s : ℂ))) ^ 2)
          = -π / (x : ℂ)⁻¹ * (((n : ℂ) + -(s : ℂ)) ^ 2) := by rw [hII]
      _ = -π * (x : ℂ) * (((n : ℂ) + -(s : ℂ)) ^ 2) := by
            field_simp [hxz]
      _ = -π * (x : ℂ) * (((n : ℂ) - (s : ℂ)) ^ 2) := by ring
  have hRsum : (∑' n : ℤ, cexp (-π / (x : ℂ)⁻¹ * (((n : ℂ) + I * (I * (s : ℂ))) ^ 2))) =
      shiftedThetaSum x s := by
    calc
      (∑' n : ℤ, cexp (-π / (x : ℂ)⁻¹ * (((n : ℂ) + I * (I * (s : ℂ))) ^ 2)))
          = ∑' n : ℤ, cexp (-π * (x : ℂ) * (((n : ℂ) - (s : ℂ)) ^ 2)) := by
            apply tsum_congr
            intro n
            rw [harg n]
      _ = shiftedThetaSum x s := by
        -- B-сторона: Σ'_n e^{−πx(n−s)²} = Σ'_m e^{−πx(m+s)²} (переиндексация n ↦ −n)
        rw [shiftedThetaSum]
        rw [← (Equiv.neg ℤ).tsum_eq (fun m : ℤ =>
          cexp (-π * (x : ℂ) * (((m : ℂ) + (s : ℂ)) ^ 2)))]
        apply tsum_congr
        intro n
        rw [show (Equiv.neg ℤ) n = -n by rfl]
        rw [Int.cast_neg]
        congr 1
        congr 1
        ring_nf
  -- собираем
  rw [hL, hRsum] at h
  have hcpow : ((x : ℂ)⁻¹) ^ (1 / 2 : ℂ) = (Real.sqrt x : ℂ)⁻¹ := by
    rw [← Complex.ofReal_inv]
    rw [cpow_half_ofReal (x⁻¹) (inv_nonneg.mpr hx.le)]
    exact_mod_cast (Real.sqrt_inv x)
  have hfact : 1 / ((x : ℂ)⁻¹ ^ (1 / 2 : ℂ)) = (Real.sqrt x : ℂ) := by
    rw [hcpow, one_div]
    exact inv_inv _
  rw [← hfact, ← h]
/-! ## §4. Хвост пуассоновой суммы: ‖P(x,s) − 1‖ ≤ 2·e^{−π/x}/(1 − e^{−π/x}) -/

/-- Вещественный «хвост»: T(x) = Σ'_{k≠0} e^{−πk²/x} (0 < x). -/
def gaussTailSum (x : ℝ) : ℝ :=
  ∑' k : ℤ, if k = 0 then 0 else rexp (-π * (k : ℝ) ^ 2 / x)

/-- Геометрическая граница хвоста: B(x) = 2·e^{−π/x}/(1 − e^{−π/x}) (x > 0). -/
def gaussBound (x : ℝ) : ℝ := (2 / (1 - rexp (-(π / x)))) * rexp (-(π / x))

/-- Члены P(x,s): норма ‖cexp(−πk²/x)·e^{2πIks}‖ = e^{−πk²/x}. -/
lemma gaussPoissonSum_term_norm (x s : ℝ) (k : ℤ) :
    ‖cexp (-π * (k : ℂ) ^ 2 / (x : ℂ)) * cexp (2 * π * I * (k : ℂ) * (s : ℂ))‖ =
      rexp (-π * (k : ℝ) ^ 2 / x) := by
  have hk : (k : ℂ) = ((k : ℝ) : ℂ) := by rw [← Complex.ofReal_intCast]
  have hA : (-π * (k : ℂ) ^ 2 / (x : ℂ)) = ((-π * (k : ℝ) ^ 2 / x : ℝ) : ℂ) := by
    rw [← Complex.ofReal_intCast, ← Complex.ofReal_pow, ← Complex.ofReal_neg]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_div]
  have hphase : (2 * π * I * (k : ℂ) * (s : ℂ)) = (↑(2 * π * (k : ℝ) * (s : ℝ)) : ℂ) * I := by
    calc
      2 * π * I * (k : ℂ) * (s : ℂ) = (2 * π * (k : ℂ) * (s : ℂ)) * I := by ring
      _ = (2 * π * ((k : ℝ) : ℂ) * (s : ℂ)) * I := by rw [hk]
      _ = (↑(2 * π * (k : ℝ) * (s : ℝ)) : ℂ) * I := by
            congr 1
            rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num]
            rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  calc
    ‖cexp (-π * (k : ℂ) ^ 2 / (x : ℂ)) * cexp (2 * π * I * (k : ℂ) * (s : ℂ))‖
        = ‖cexp ((-π * (k : ℝ) ^ 2 / x : ℝ) : ℂ) * cexp (2 * π * I * (k : ℂ) * (s : ℂ))‖ := by
          rw [hA]
    _ = rexp (-π * (k : ℝ) ^ 2 / x) * 1 := by
          rw [hphase]
          rw [norm_mul, ← Complex.ofReal_exp, Complex.norm_real, Complex.norm_exp_ofReal_mul_I]
          rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    _ = rexp (-π * (k : ℝ) ^ 2 / x) := by rw [mul_one]

/-- P(x,s)-ряд суммируем при 0 < x (θ₂-представление). -/
lemma gaussPoissonSum_summable (x s : ℝ) (hx : 0 < x) :
    Summable (fun k : ℤ => cexp (-π * (k : ℂ) ^ 2 / (x : ℂ)) *
      cexp (2 * π * I * (k : ℂ) * (s : ℂ))) := by
  have hxz : (x : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hx)
  have hτ : 0 < (((x : ℂ)⁻¹ * I)).im := by
    rw [Complex.mul_I_im]
    rw [Complex.inv_re]
    rw [Complex.ofReal_re, Complex.normSq_ofReal]
    exact div_pos hx (mul_pos hx hx)
  have hsum := (summable_jacobiTheta₂_term_iff ((s : ℂ)) ((x : ℂ)⁻¹ * I)).mpr hτ
  have hterm (k : ℤ) : jacobiTheta₂_term k (s : ℂ) ((x : ℂ)⁻¹ * I) =
      cexp (-π * (k : ℂ) ^ 2 / (x : ℂ)) * cexp (2 * π * I * (k : ℂ) * (s : ℂ)) := by
    rw [jacobiTheta₂_term]
    rw [← Complex.exp_add]
    congr 1
    have hI2 : I * I = -1 := Complex.I_mul_I
    calc
      2 * π * I * (k : ℂ) * (s : ℂ) + π * I * (k : ℂ) ^ 2 * ((x : ℂ)⁻¹ * I)
          = 2 * π * I * (k : ℂ) * (s : ℂ) + π * (k : ℂ) ^ 2 * (x : ℂ)⁻¹ * (I * I) := by
            ring
      _ = 2 * π * I * (k : ℂ) * (s : ℂ) - π * (k : ℂ) ^ 2 * (x : ℂ)⁻¹ := by
            rw [hI2]
            ring
      _ = -π * (k : ℂ) ^ 2 / (x : ℂ) + 2 * π * I * (k : ℂ) * (s : ℂ) := by
            field_simp [hxz]
            ring
  have hfeq : (fun k : ℤ => cexp (-π * (k : ℂ) ^ 2 / (x : ℂ)) *
      cexp (2 * π * I * (k : ℂ) * (s : ℂ))) =
      fun k : ℤ => jacobiTheta₂_term k (s : ℂ) ((x : ℂ)⁻¹ * I) := by
    funext k
    exact (hterm k).symm
  rw [hfeq]
  exact hsum

/-- Разность P(x,s) − 1 есть сумма членов k ≠ 0. -/
lemma gaussPoissonSum_sub_one_eq (x s : ℝ) (hx : 0 < x) :
    gaussPoissonSum x s - 1 =
      (∑' k : ℤ, if k = 0 then 0 else
        cexp (-π * (k : ℂ) ^ 2 / (x : ℂ)) * cexp (2 * π * I * (k : ℂ) * (s : ℂ))) := by
  let g : ℤ → ℂ := fun k => cexp (-π * (k : ℂ) ^ 2 / (x : ℂ)) *
    cexp (2 * π * I * (k : ℂ) * (s : ℂ))
  have hsum : Summable g := by
    simpa [g] using gaussPoissonSum_summable x s hx
  have hsplit := hsum.tsum_eq_add_tsum_ite (0 : ℤ)
  have hg0 : g 0 = 1 := by simp [g]
  calc
    gaussPoissonSum x s - 1 = (∑' k : ℤ, g k) - 1 := by rfl
    _ = g 0 + (∑' k : ℤ, if k = 0 then 0 else g k) - 1 := by rw [hsplit]
    _ = ∑' k : ℤ, if k = 0 then 0 else g k := by rw [hg0]; simp
    _ = ∑' k : ℤ, if k = 0 then 0 else
          cexp (-π * (k : ℂ) ^ 2 / (x : ℂ)) * cexp (2 * π * I * (k : ℂ) * (s : ℂ)) := by
          apply tsum_congr
          intro k
          by_cases hk : k = 0 <;> simp [hk, g]

/-- Хвост θ(i/x) − 1 (в комплексной форме) равен вещественной сумме T(x). -/
lemma theta_pureImag_sub_one_eq (x : ℝ) (hx : 0 < x) :
    jacobiTheta (Complex.I * (1 / x : ℝ)) - 1 = (gaussTailSum x : ℂ) := by
  have hxz : (x : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hx)
  have hθ := GaussSignTheta.jacobiTheta_pureImag (1 / x : ℝ)
  have hsum : Summable (fun k : ℤ => cexp (-π * (k : ℂ) ^ 2 / (x : ℂ))) := by
    simpa using gaussPoissonSum_summable x 0 hx
  have hsplit := hsum.tsum_eq_add_tsum_ite (0 : ℤ)
  have hθ' : jacobiTheta (Complex.I * (1 / x : ℝ)) =
      ∑' k : ℤ, cexp (-π * (k : ℂ) ^ 2 / (x : ℂ)) := by
    rw [hθ]
    apply tsum_congr
    intro k
    congr 1
    have harg : -π * ((1 / x : ℝ) : ℂ) * (k : ℂ) ^ 2 = -π * (k : ℂ) ^ 2 / (x : ℂ) := by
      rw [one_div, Complex.ofReal_inv]
      ring_nf
    rw [harg]
  calc
    jacobiTheta (Complex.I * (1 / x : ℝ)) - 1
        = (∑' k : ℤ, cexp (-π * (k : ℂ) ^ 2 / (x : ℂ))) - 1 := by rw [hθ']
    _ = (∑' k : ℤ, if k = 0 then 0 else cexp (-π * (k : ℂ) ^ 2 / (x : ℂ))) := by
          rw [hsplit]
          simp
    _ = (gaussTailSum x : ℂ) := by
          rw [gaussTailSum]
          rw [Complex.ofReal_tsum]
          apply tsum_congr
          intro k
          by_cases hk : k = 0
          · simp [hk]
          · have harg : (-π * (k : ℂ) ^ 2 / (x : ℂ)) =
                ((-π * (k : ℝ) ^ 2 / x : ℝ) : ℂ) := by
              rw [← Complex.ofReal_intCast, ← Complex.ofReal_pow, ← Complex.ofReal_neg]
              rw [← Complex.ofReal_mul, ← Complex.ofReal_div]
            rw [if_neg hk, if_neg hk]
            rw [harg, ← Complex.ofReal_exp]

/-- Вещественный хвост θ(i/x) − 1 неотрицателен, и его норма равна T(x). -/
lemma theta_pureImag_tail_norm (x : ℝ) (hx : 0 < x) :
    ‖jacobiTheta (Complex.I * (1 / x : ℝ)) - 1‖ = gaussTailSum x := by
  have hnonneg : 0 ≤ gaussTailSum x := by
    rw [gaussTailSum]
    exact tsum_nonneg (fun k => by
      by_cases hk : k = 0
      · simp [hk]
      · simp [hk]
        exact (Real.exp_pos _).le)
  calc
    ‖jacobiTheta (Complex.I * (1 / x : ℝ)) - 1‖ = ‖(gaussTailSum x : ℂ)‖ := by
          rw [theta_pureImag_sub_one_eq x hx]
    _ = gaussTailSum x := by
          rw [Complex.norm_real]
          exact Real.norm_of_nonneg hnonneg

/-- Оценка хвоста: ‖P(x,s) − 1‖ ≤ ‖θ(i/x) − 1‖ (0 < x; не зависит от s). -/
lemma gaussPoissonSum_norm_sub_one_le_theta (x s : ℝ) (hx : 0 < x) :
    ‖gaussPoissonSum x s - 1‖ ≤ ‖jacobiTheta (Complex.I * (1 / x : ℝ)) - 1‖ := by
  have hnorm : Summable (fun k : ℤ => ‖if k = 0 then 0 else
        cexp (-π * (k : ℂ) ^ 2 / (x : ℂ)) *
          cexp (2 * π * I * (k : ℂ) * (s : ℂ))‖) := by
    have hnormg : Summable (fun k : ℤ => ‖cexp (-π * (k : ℂ) ^ 2 / (x : ℂ)) *
        cexp (2 * π * I * (k : ℂ) * (s : ℂ))‖) :=
      (summable_norm_iff (E := ℂ)).mpr (gaussPoissonSum_summable x s hx)
    exact Summable.of_norm_bounded hnormg (fun k => by
      by_cases hk : k = 0 <;> simp [hk])
  calc
    ‖gaussPoissonSum x s - 1‖
        = ‖∑' k : ℤ, if k = 0 then 0 else
            cexp (-π * (k : ℂ) ^ 2 / (x : ℂ)) * cexp (2 * π * I * (k : ℂ) * (s : ℂ))‖ := by
          rw [gaussPoissonSum_sub_one_eq x s hx]
    _ ≤ gaussTailSum x := by
          calc
            ‖∑' k : ℤ, if k = 0 then 0 else
                cexp (-π * (k : ℂ) ^ 2 / (x : ℂ)) * cexp (2 * π * I * (k : ℂ) * (s : ℂ))‖
                ≤ ∑' k : ℤ, ‖if k = 0 then 0 else
                    cexp (-π * (k : ℂ) ^ 2 / (x : ℂ)) *
                      cexp (2 * π * I * (k : ℂ) * (s : ℂ))‖ := by
                  exact norm_tsum_le_tsum_norm hnorm
            _ = gaussTailSum x := by
                  rw [gaussTailSum]
                  apply tsum_congr
                  intro k
                  by_cases hk : k = 0
                  · simp [hk]
                  · have hsummand : (if k = 0 then 0 else
                        cexp (-π * (k : ℂ) ^ 2 / (x : ℂ)) * cexp (2 * π * I * (k : ℂ) * (s : ℂ))) =
                        cexp (-π * (k : ℂ) ^ 2 / (x : ℂ)) * cexp (2 * π * I * (k : ℂ) * (s : ℂ)) := by
                        simp [hk]
                    rw [hsummand, gaussPoissonSum_term_norm x s k]
                    simp [hk]
    _ = ‖jacobiTheta (Complex.I * (1 / x : ℝ)) - 1‖ := by
          exact (theta_pureImag_tail_norm x hx).symm

/-- Оценка хвоста: ‖P(x,s) − 1‖ ≤ B(x) (0 < x; не зависит от s). -/
lemma gaussPoissonSum_norm_sub_one_le (x s : ℝ) (hx : 0 < x) :
    ‖gaussPoissonSum x s - 1‖ ≤ gaussBound x := by
  calc
    ‖gaussPoissonSum x s - 1‖ ≤ ‖jacobiTheta (Complex.I * (1 / x : ℝ)) - 1‖ :=
      gaussPoissonSum_norm_sub_one_le_theta x s hx
    _ ≤ gaussBound x := by
          -- norm_jacobiTheta_sub_one_le с τ := I/x: (I·(1/x)).im = 1/x
          have hτx : 0 < (Complex.I * ((1 / x : ℝ) : ℂ)).im := by
            simpa [Complex.mul_I_im, mul_comm] using hx
          have hθb := norm_jacobiTheta_sub_one_le (τ := Complex.I * ((1 / x : ℝ) : ℂ)) hτx
          have him : (Complex.I * ((1 / x : ℝ) : ℂ)).im = 1 / x := by
            simp [Complex.mul_I_im, mul_comm]
          calc
            ‖jacobiTheta (Complex.I * ((1 / x : ℝ) : ℂ)) - 1‖
                ≤ (2 / (1 - rexp (-π * (Complex.I * ((1 / x : ℝ) : ℂ)).im))) *
                    rexp (-π * (Complex.I * ((1 / x : ℝ) : ℂ)).im) := hθb
            _ = gaussBound x := by
                  have hArg : -π * (1 / x : ℝ) = -(π / x) := by ring_nf
                  rw [him, gaussBound, hArg]

/-! ## §5. Предел P(x,s) → 1 при x → 0⁺ (главная «рабочая лошадка» шагов 2 и 5) -/

/-- e^{−π/x} → 0 при x → 0⁺. -/
lemma tendsto_exp_neg_pi_div :
    Tendsto (fun x : ℝ => rexp (-(π / x))) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
  rw [Real.tendsto_exp_comp_nhds_zero]
  have h : Tendsto (fun x : ℝ => x⁻¹) (𝓝[>] (0 : ℝ)) atTop := tendsto_inv_nhdsGT_zero
  have hneg : Tendsto (fun x : ℝ => -(x⁻¹)) (𝓝[>] (0 : ℝ)) atBot := by
    simpa using (tendsto_neg_atTop_iff (f := fun x : ℝ => -(x⁻¹))).mp (by simpa using h)
  have hconst : Tendsto (fun x : ℝ => π * -(x⁻¹)) (𝓝[>] (0 : ℝ)) atBot :=
    hneg.const_mul_atBot pi_pos
  convert hconst using 1
  ext x
  ring_nf

/-- B(x) → 0 при x → 0⁺. -/
lemma tendsto_gaussBound : Tendsto gaussBound (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
  have he := tendsto_exp_neg_pi_div
  have hc1 : Tendsto (fun _ : ℝ => (1 : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℝ)) := tendsto_const_nhds
  have h1 : Tendsto (fun x : ℝ => 1 - rexp (-(π / x))) (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℝ)) := by
    simpa using hc1.sub he
  have h2 : Tendsto (fun x : ℝ => 2 / (1 - rexp (-(π / x)))) (𝓝[>] (0 : ℝ)) (𝓝 (2 : ℝ)) := by
    have hd := (tendsto_const_nhds (x := (2 : ℝ))).div h1 (by norm_num : (1 : ℝ) ≠ 0)
    have hval : (2 / 1 : ℝ) = 2 := by norm_num
    rw [hval] at hd
    exact Tendsto.congr' (Eventually.of_forall (fun x => by rfl)) hd
  change Tendsto (fun x : ℝ => (2 / (1 - rexp (-(π / x)))) * rexp (-(π / x)))
      (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ))
  simpa using h2.mul he

/-- **P(x,s) → 1 при x → 0⁺** (равномерно по s — оценка от s не зависит). -/
lemma gaussPoisson_tendsto_one (s : ℝ) :
    Tendsto (fun x : ℝ => gaussPoissonSum x s) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero'
  · filter_upwards with x
    exact norm_nonneg _
  · filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)) (a := (0 : ℝ))] with x hx
    exact gaussPoissonSum_norm_sub_one_le x s hx
  · exact tendsto_gaussBound
/-! ## §6. ШАГИ 1–3: разложение θ(2/p + it) по mod p и предел √t·θ → G/p -/

/-- Σ_{a < p} e^{2πi·a²/p} (по Fin p) = gaussSumZ p. -/
lemma sum_fin_phase_eq_gaussSumZ (p : ℕ) :
    (∑ a : Fin p, cexp (2 * π * I * ((a.val : ℂ) ^ 2) / (p : ℂ))) = gaussSumZ p := by
  rw [gaussSumZ]
  rw [Finset.sum_fin_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i hi
  simp [Finset.mem_range.mp hi]

/-- Точное mod-p-разложение: θ(2/p + it) = Σ_{a<p} e^{2πia²/p}·Σ'_m e^{−πt(a+pm)²}. -/
lemma theta_modp_decomp (p : ℕ) (hp0 : 0 < p) (t : ℝ) (ht : 0 < t) :
    jacobiTheta (thetaTau p t) = ∑' a : Fin p,
      cexp (2 * π * I * ((a.val : ℂ) ^ 2) / (p : ℂ)) *
        (∑' m : ℤ, cexp (-π * (t : ℂ) * (((a.val : ℤ) + (p : ℤ) * m : ℤ) : ℂ) ^ 2)) := by
  have hpℂ : (p : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hp0)
  have hτ : 0 < (thetaTau p t).im := by
    simp [thetaTau, ht]
  have hdec := theta_tsum_decomp_mod p hp0 (τ := thetaTau p t) hτ
  rw [hdec]
  apply tsum_congr
  intro a
  calc
    (∑' m : ℤ, cexp (π * I * ((((a.val : ℤ) + (p : ℤ) * m : ℤ) : ℂ) ^ 2) * thetaTau p t))
        = ∑' m : ℤ, cexp (2 * π * I * ((a.val : ℂ) ^ 2) / (p : ℂ)) *
            cexp (-π * (t : ℂ) * ((((a.val : ℤ) + (p : ℤ) * m : ℤ) : ℂ) ^ 2)) := by
          apply tsum_congr
          intro m
          exact theta_modp_term p (a.val : ℤ) m t hpℂ
    _ = cexp (2 * π * I * ((a.val : ℂ) ^ 2) / (p : ℂ)) *
          (∑' m : ℤ, cexp (-π * (t : ℂ) * ((((a.val : ℤ) + (p : ℤ) * m : ℤ) : ℂ) ^ 2))) := by
          rw [tsum_mul_left]

/-- Класс mod p как сдвинутая гауссова сумма S(t·p², a.val/p). -/
lemma shift_modp_inner_eq (p : ℕ) (hp0 : 0 < p) (a : Fin p) (t : ℝ) :
    (∑' m : ℤ, cexp (-π * (t : ℂ) * (((a.val : ℤ) + (p : ℤ) * m : ℤ) : ℂ) ^ 2)) =
      shiftedThetaSum (t * (p : ℝ) ^ 2) ((a.val : ℝ) / (p : ℝ)) := by
  rw [shiftedThetaSum]
  apply tsum_congr
  intro m
  congr 1
  rw [Complex.ofReal_div]
  field_simp [show (p : ℂ) ≠ 0 by exact_mod_cast (ne_of_gt hp0)]
  push_cast
  ring_nf

/-- √t = (1/p)·√(t·p²) в ℂ (0 < t, 0 < p). -/
lemma sqrt_t_eq_modp (p : ℕ) (hp0 : 0 < p) (t : ℝ) (ht : 0 < t) :
    (Real.sqrt t : ℂ) = (1 / (p : ℂ)) * (Real.sqrt (t * (p : ℝ) ^ 2) : ℂ) := by
  have hpz : (p : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hp0)
  have hreal : Real.sqrt (t * (p : ℝ) ^ 2) = Real.sqrt t * (p : ℝ) := by
    rw [Real.sqrt_mul (le_of_lt ht)]
    rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (le_of_lt (by exact_mod_cast hp0))]
  have hcast := congrArg (fun z : ℝ => (z : ℂ)) hreal
  have hsqrt : (Real.sqrt (t * (p : ℝ) ^ 2) : ℂ) = (Real.sqrt t : ℂ) * (p : ℂ) := by
    simpa [Complex.ofReal_mul, Complex.ofReal_natCast] using hcast
  calc
    (Real.sqrt t : ℂ) = (Real.sqrt t : ℂ) * 1 := by rw [mul_one]
    _ = (Real.sqrt t : ℂ) * ((p : ℂ)⁻¹ * (p : ℂ)) := by rw [inv_mul_cancel₀ hpz]
    _ = ((Real.sqrt t : ℂ) * (p : ℂ)) * (p : ℂ)⁻¹ := by ring
    _ = (Real.sqrt (t * (p : ℝ) ^ 2) : ℂ) * (p : ℂ)⁻¹ := by rw [hsqrt]
    _ = (1 / (p : ℂ)) * (Real.sqrt (t * (p : ℝ) ^ 2) : ℂ) := by
          rw [one_div]
          ring

/-- √t·(mod-p-внутренняя сумма) = (1/p)·P(t·p², a.val/p) (0 < t). -/
lemma sqrt_mul_shift_modp (p : ℕ) (hp0 : 0 < p) (a : Fin p) (t : ℝ) (ht : 0 < t) :
    (Real.sqrt t : ℂ) *
        (∑' m : ℤ, cexp (-π * (t : ℂ) * (((a.val : ℤ) + (p : ℤ) * m : ℤ) : ℂ) ^ 2)) =
      (1 / (p : ℂ)) * gaussPoissonSum (t * (p : ℝ) ^ 2) ((a.val : ℝ) / (p : ℝ)) := by
  have htpos : 0 < t * (p : ℝ) ^ 2 :=
    mul_pos ht (sq_pos_of_ne_zero (by exact_mod_cast (ne_of_gt hp0)))
  calc
    (Real.sqrt t : ℂ) *
        (∑' m : ℤ, cexp (-π * (t : ℂ) * (((a.val : ℤ) + (p : ℤ) * m : ℤ) : ℂ) ^ 2))
        = (Real.sqrt t : ℂ) * shiftedThetaSum (t * (p : ℝ) ^ 2) ((a.val : ℝ) / (p : ℝ)) := by
          rw [shift_modp_inner_eq p hp0 a t]
    _ = ((1 / (p : ℂ)) * (Real.sqrt (t * (p : ℝ) ^ 2) : ℂ)) *
          shiftedThetaSum (t * (p : ℝ) ^ 2) ((a.val : ℝ) / (p : ℝ)) := by
          rw [sqrt_t_eq_modp p hp0 t ht]
    _ = (1 / (p : ℂ)) * ((Real.sqrt (t * (p : ℝ) ^ 2) : ℂ) *
          shiftedThetaSum (t * (p : ℝ) ^ 2) ((a.val : ℝ) / (p : ℝ))) := by ring
    _ = (1 / (p : ℂ)) * gaussPoissonSum (t * (p : ℝ) ^ 2) ((a.val : ℝ) / (p : ℝ)) := by
          rw [gaussPoisson_shift_mul_sqrt (t * (p : ℝ) ^ 2) ((a.val : ℝ) / (p : ℝ)) htpos]

/-- √t·(mod-p-внутренняя сумма) → 1/p при t → 0⁺ (ШАГ 2). -/
lemma sqrt_shift_modp_tendsto (p : ℕ) (hp0 : 0 < p) (a : Fin p) :
    Tendsto (fun t : ℝ => (Real.sqrt t : ℂ) *
        (∑' m : ℤ, cexp (-π * (t : ℂ) * (((a.val : ℤ) + (p : ℤ) * m : ℤ) : ℂ) ^ 2)))
      (𝓝[>] (0 : ℝ)) (𝓝 (1 / (p : ℂ))) := by
  have heq : (fun t : ℝ => (Real.sqrt t : ℂ) *
        (∑' m : ℤ, cexp (-π * (t : ℂ) * (((a.val : ℤ) + (p : ℤ) * m : ℤ) : ℂ) ^ 2))) =ᶠ[𝓝[>] (0 : ℝ)]
      fun t : ℝ => (1 / (p : ℂ)) * gaussPoissonSum (t * (p : ℝ) ^ 2) ((a.val : ℝ) / (p : ℝ)) := by
    filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)) (a := (0 : ℝ))] with t ht
    exact sqrt_mul_shift_modp p hp0 a t ht
  refine Tendsto.congr' heq.symm ?_
  -- g → (1/p): композиция t ↦ t·p² с P(·,s) → 1
  have hpos2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t * (p : ℝ) ^ 2 := by
    filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)) (a := (0 : ℝ))] with t ht
    exact mul_pos ht (sq_pos_of_ne_zero (by exact_mod_cast (ne_of_gt hp0)))
  have hmap0 : Tendsto (fun t : ℝ => t * (p : ℝ) ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    have h0 : Tendsto (fun t : ℝ => t * (p : ℝ) ^ 2) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).mul (tendsto_const_nhds (x := (p : ℝ) ^ 2))
    exact h0.mono_left nhdsWithin_le_nhds
  have hwithin : Tendsto (fun t : ℝ => t * (p : ℝ) ^ 2) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨hmap0, hpos2⟩
  have hP : Tendsto (fun t : ℝ => gaussPoissonSum (t * (p : ℝ) ^ 2) ((a.val : ℝ) / (p : ℝ)))
      (𝓝[>] (0 : ℝ)) (𝓝 1) :=
    (gaussPoisson_tendsto_one ((a.val : ℝ) / (p : ℝ))).comp hwithin
  have hc : Tendsto (fun t : ℝ => (1 / (p : ℂ)) *
        gaussPoissonSum (t * (p : ℝ) ^ 2) ((a.val : ℝ) / (p : ℝ)))
      (𝓝[>] (0 : ℝ)) (𝓝 ((1 / (p : ℂ)) * 1)) :=
    (tendsto_const_nhds (x := (1 / (p : ℂ)))).mul hP
  simpa [mul_one] using hc

/-- **ШАГ 3**: √t·θ(2/p + i·t) → gaussSumZ p / p при t → 0⁺. -/
theorem thetaGaussLimit_of_pos (p : ℕ) (hp0 : 0 < p) :
    Tendsto (fun t : ℝ => (Real.sqrt t : ℂ) * jacobiTheta (thetaTau p t))
      (𝓝[>] (0 : ℝ)) (𝓝 (gaussSumZ p / (p : ℂ))) := by
  let c : Fin p → ℂ := fun a => cexp (2 * π * I * ((a.val : ℂ) ^ 2) / (p : ℂ))
  let S := fun (t : ℝ) (a : Fin p) => (Real.sqrt t : ℂ) *
    (∑' m : ℤ, cexp (-π * (t : ℂ) * (((a.val : ℤ) + (p : ℤ) * m : ℤ) : ℂ) ^ 2))
  have heq : (fun t : ℝ => (Real.sqrt t : ℂ) * jacobiTheta (thetaTau p t)) =ᶠ[𝓝[>] (0 : ℝ)]
      fun t : ℝ => ∑ a : Fin p, c a * S t a := by
    filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)) (a := (0 : ℝ))] with t ht
    have hdec := theta_modp_decomp p hp0 t ht
    calc
      (Real.sqrt t : ℂ) * jacobiTheta (thetaTau p t)
          = (Real.sqrt t : ℂ) * (∑' a : Fin p, c a *
              (∑' m : ℤ, cexp (-π * (t : ℂ) * (((a.val : ℤ) + (p : ℤ) * m : ℤ) : ℂ) ^ 2))) := by
            rw [hdec]
      _ = (∑ a : Fin p, c a * ((Real.sqrt t : ℂ) *
              (∑' m : ℤ, cexp (-π * (t : ℂ) * (((a.val : ℤ) + (p : ℤ) * m : ℤ) : ℂ) ^ 2)))) := by
            rw [tsum_fintype]
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro a ha
            ring
  have hlim : Tendsto (fun t : ℝ => ∑ a : Fin p, c a * S t a) (𝓝[>] (0 : ℝ))
      (𝓝 (gaussSumZ p / (p : ℂ))) := by
    have hper (a : Fin p) : Tendsto (fun t : ℝ => c a * S t a) (𝓝[>] (0 : ℝ))
        (𝓝 (c a * (1 / (p : ℂ)))) :=
      (tendsto_const_nhds (x := c a)).mul (sqrt_shift_modp_tendsto p hp0 a)
    have hfinsum : Tendsto (fun t : ℝ => ∑ a : Fin p, c a * S t a) (𝓝[>] (0 : ℝ))
        (𝓝 (∑ a : Fin p, c a * (1 / (p : ℂ)))) := by
      simpa using (tendsto_finset_sum (s := Finset.univ) (f := fun a : Fin p => fun t : ℝ => c a * S t a)
        (a := fun a : Fin p => c a * (1 / (p : ℂ)))) (fun a ha => hper a)
    have hval : (∑ a : Fin p, c a * (1 / (p : ℂ))) = gaussSumZ p / (p : ℂ) := by
      calc
        (∑ a : Fin p, c a * (1 / (p : ℂ)))
            = (∑ a : Fin p, c a) * (1 / (p : ℂ)) := by
              rw [← Finset.sum_mul]
        _ = gaussSumZ p / (p : ℂ) := by
              rw [sum_fin_phase_eq_gaussSumZ p]
              rw [one_div, div_eq_mul_inv]
    convert hfinsum using 1
    rw [hval]
  exact Tendsto.congr' heq.symm hlim

end GaussSignTheta2

/-!
# gauss_sign_theta2.lean — C3a-ФИНАЛ, шаги 4–6 (§7–§13): завершение знака гауссовой суммы

Продолжение (добавлено в конец файла, namespace GaussSignTheta2, 0 sorry/axiom/admit/unsafe).
Математика (τ_t = 2/p + i·t, η_t = −1/τ_t, δ_t = im η_t = p²t/(4+p²t²), w_t = −p/2 + i·δ_t):

* §7 (ШАГ 5): точное mod-4-разложение θ(−p/2+iδ) = Σ_{a:Fin 4} c_a·Σ'_m e^{−πδ(a.val+4m)²}
  (`theta_mod4_decomp`, `phase4_of_even`/`phase4_of_odd`, `sum_phase4_fin`,
  `sum_phase4_div_four`) и предел **√δ·θ(−p/2+iδ) → (1+e^{−iπp/2})/2 при δ → 0⁺**
  (`thetaModFourLimit_of_pos`; механизм как ШАГИ 1–3 при m = 4: `sqrt_shift_modp_tendsto`);
* §8: re/im-формулы η_t (`thetaTau_im`, `thetaTau_re`, `normSq_thetaTau`,
  `thetaTauS_re_formula`, `thetaTauS_im_formula`), δ_t (`delta`), w_t (`sPoint`),
  c_t = Re η_t + p/2 (`cVal`), η_t = w_t + c_t;
* §9–§10 «горизонтальная поправка»: ‖θ(u+c) − θ(u)‖ ≤ (4π)·c·sqTail(im u), хвосты
  sqTail δ ≤ (2/(πδ))² (`sqTail_le`), откуда (16/(π·δ_t²))·c_t-оценка и
  **√t·(θ(η_t) − θ(w_t)) → 0** (`sqrtT_thetaDiff_tendsto`);
* §11: **√t·θ(η_t) → (1+e^{−iπp/2})/p** (`sqrtT_thetaEta_tendsto`: √t = √(t/δ_t)·√δ_t,
  √(t/δ_t) → 2/p, mod-4-предел + поправка);
* §12 (ШАГ 4, ФУ-перенос): √t·θ(τ_t) = (−i·τ_t)^{−1/2}·√t·θ(η_t)
  (`jacobiTheta_functional_equation_complex`); (−i·τ_t)^{−1/2} → (−i·(2/p))^{−1/2}
  (непрерывность cpow в slitPlane); сравнение пределов с `thetaGaussLimit_of_pos`
  даёт **gaussSumZ p = (−2i/p)^{−1/2}·(1+e^{−iπp/2})** (`gaussSumZ_formula`);
* §13 (ШАГ 6, сборка): (−2i/p)^{−1/2} = √p·(1+i)/2 (`cpow_neg_half_base_value` через
  `Complex.log_neg_I`/`log_mul_ofReal`), e^{−iπp/2} = −I (p ≡ 1 mod 4) / I (p ≡ 3 mod 4)
  (`mod4exp_one`/`mod4exp_three`), gaussSumZ p = √p (p≡1) / i·√p (p≡3)
  (`gaussSumZ_mod_four_one`/`gaussSumZ_mod_four_three`) и финальные теоремы Гаусса 1801:
  **`signGoalG_oneModFour`, `signGoalG_threeModFour`** (для `quadraticGaussSum p`) и
  **`signGoal_oneModFour`, `signGoal_threeModFour`** (для `GaussSums.tau p`).
-/

namespace GaussSignTheta2

open GaussSignTheta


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
  rw [thetaTauS_im_formula p hp0 t]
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
  rw [im_neg_nat_div_two p, zero_add, Complex.ofReal_re]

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
  · have hre := thetaTauS_re_formula p hp0 t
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
  simpa [sPoint, Function.comp_def] using (thetaModFourLimit_of_pos p hp0).comp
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



/-! ## §14. def-Prop цели шагов 3–5 из gauss_sign_theta.lean (главные аналитические пределы) -/

/-- def-Prop `GaussSignTheta.thetaGaussLimit p` (ШАГ 3) доказана:
√t·θ(2/p+i·t) → gaussSumZ p / p при t → 0⁺. -/
theorem thetaGaussLimit_goal (p : ℕ) (hp0 : 0 < p) : GaussSignTheta.thetaGaussLimit p := by
  unfold GaussSignTheta.thetaGaussLimit
  exact thetaGaussLimit_of_pos p hp0

/-- def-Prop `GaussSignTheta.thetaModFourLimit p` (ШАГ 5) доказана:
√δ·θ(−p/2+i·δ) → (1 + e^{−iπp/2})/2 при δ → 0⁺. -/
theorem thetaModFourLimit_goal (p : ℕ) (hp0 : 0 < p) : GaussSignTheta.thetaModFourLimit p := by
  unfold GaussSignTheta.thetaModFourLimit
  exact thetaModFourLimit_of_pos p hp0

/-- def-Prop `GaussSignTheta.thetaSqrtLimitRight p` (ШАГИ 4–6) доказана:
√t·θ(η_t) → (1 + e^{−iπp/2})/p при t → 0⁺ (η_t = −1/τ_t). -/
theorem thetaSqrtLimitRight_goal (p : ℕ) (hp0 : 0 < p) : GaussSignTheta.thetaSqrtLimitRight p := by
  unfold GaussSignTheta.thetaSqrtLimitRight
  exact sqrtT_thetaEta_tendsto p hp0

end GaussSignTheta2
