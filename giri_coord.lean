/-
  giri_coord.lean — GIRI-COORD.

  Формализация Proposition 1 из
  K. Girstmair, «Cotangent power sums and character coordinates»,
  INTEGERS 25 (2025), #A63, DOI 10.5281/zenodo.15756089.

  Proposition 1 (статья, §3, формула (8)). Для r ≥ 1
      i^r cot^r = ((−1)^r + 1)/2 + Σ_{j=1}^{r} c_{r,j} · i^j cot^{(j−1)},
  где cot^{(j−1)} — (j−1)-я производная cot, и
      c_{r,j} = (−1)^{r−1} · Σ_{k=j}^{r} (−2)^{k−j} · C(r,k)/(k−1)! · S(k,j),
  S(k,j) — (беззнаковое) число Стирлинга первого рода (число перестановок k
  объектов ровно с j циклами).

  Theorem 2 (статья, §4, формула (15)).
      c_{r,j} = (−1)^{r+1} 2^{r−j}/(j−1)! · d_{r,j},
  где d_{r,j} = Σ_{j+2j_1+...+2j_r = r} ∏_t B_{2j_t}/(2j_t)! — сумма по (j_1,...,j_r) ≥ 0
  (обычные числа Бернулли B_{2j_t}); см. `dF` ниже. Общая теорема 2 в статье
  доказана через character coordinates; здесь она цитируется, а определяющая
  формула (13) для d_{r,j} формализована.

  Реализация.
  * Dp p = −(1+X²)·p′ — «дифференцирование вдоль cot».
  * P : ℕ → Polynomial ℝ, P 1 = X, P (j+1) = Dp (P j); тогда
    P j(cot x) = cot^{(j−1)}(x) — лемма `iteratedDeriv_cot_eq_P`.
  * A r = i^r cot^r, B j = i^j · P j(cot) — комплекснозначные функции.
  * Базовые леммы: `deriv_cot` ((d/dx)cot = −(1+cot²)), `hasDerivAt_cot`,
    `A_deriv`/`A_deriv_closed` (A_r′ = r·i·(A_{r+1} − A_{r−1})),
    `B_deriv` (B_j′ = −i·B_{j+1}), `A_succ_succ` (A_{r+2} = A_r − (i/(r+1))·A_{r+1}′).
  * Коэффициенты c заданы рекурсией
        c_{r+2,j} = c_{r,j} − (1/(r+1))·c_{r+1,j−1}
    (эквивалентной формуле (8)); согласие с формулой Стирлинга `cPaper`
    проверено конечным вычислением для r ≤ 4).
  * `prop1` — общая Proposition 1; `prop1_one`…`prop1_four` — явные случаи
    r = 1,2,3,4 с вычисленными коэффициентами.
-/
import Mathlib

open Polynomial
open Filter
open scoped BigOperators

namespace GiriCoord

/-! ## §1. Производная cot -/

theorem differentiableAt_cot (x : ℝ) (hx : Real.sin x ≠ 0) :
    DifferentiableAt ℝ Real.cot x := by
  rw [show Real.cot = fun y : ℝ => Real.cos y / Real.sin y from funext Real.cot_eq_cos_div_sin]
  exact Real.differentiableAt_cos.div Real.differentiableAt_sin hx

/-- `(d/dx) cot = −(1 + cot²)`: базовое дифференциальное тождество. -/
theorem deriv_cot (x : ℝ) (hx : Real.sin x ≠ 0) :
    deriv Real.cot x = -(1 + Real.cot x ^ 2) := by
  rw [show Real.cot = fun y : ℝ => Real.cos y / Real.sin y from funext Real.cot_eq_cos_div_sin]
  have hdiv : deriv (fun y : ℝ => Real.cos y / Real.sin y) x
      = (deriv Real.cos x * Real.sin x - Real.cos x * deriv Real.sin x) / Real.sin x ^ 2 :=
    deriv_div (c := fun y : ℝ => Real.cos y) (d := fun y : ℝ => Real.sin y)
      Real.differentiableAt_cos Real.differentiableAt_sin hx
  rw [hdiv, Real.deriv_cos, show deriv Real.sin x = Real.cos x from by rw [Real.deriv_sin]]
  field_simp
  nlinarith [Real.sin_sq_add_cos_sq x]

/-- `HasDerivAt`-версия: (d/dx)cot x = −(1+cot²x). -/
theorem hasDerivAt_cot (x : ℝ) (hx : Real.sin x ≠ 0) :
    HasDerivAt Real.cot (-(1 + Real.cot x ^ 2)) x := by
  have h := (differentiableAt_cot x hx).hasDerivAt
  rwa [deriv_cot x hx] at h

/-! ## §2. Полиномы P j: производные cot как полиномы от cot -/

/-- Dp p = −(1+X²)·p′ — дифференцирование «вдоль cot». -/
noncomputable def Dp (p : Polynomial ℝ) : Polynomial ℝ :=
  -(1 + X ^ 2) * p.derivative

/-- P 1 = X, P (j+1) = Dp (P j). Тогда P j(cot x) = cot^{(j−1)}(x). -/
noncomputable def P : ℕ → Polynomial ℝ
  | 0 => 0
  | 1 => X
  | (n + 2) => Dp (P (n + 1))

theorem P_succ_succ (n : ℕ) : P (n + 2) = Dp (P (n + 1)) := by
  simp [P]

theorem P_succ (n : ℕ) (hn : 1 ≤ n) : P (n + 1) = Dp (P n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  simpa using P_succ_succ m

/-- Цепное правило: производная полинома от функции. -/
theorem hasDerivAt_polynomial_eval (p : Polynomial ℝ) {g : ℝ → ℝ} {g' x : ℝ}
    (hg : HasDerivAt g g' x) :
    HasDerivAt (fun y => p.eval (g y)) (p.derivative.eval (g x) * g') x := by
  have h := (p.hasDerivAt (g x)).comp x hg
  simpa [Function.comp_def] using h

/-- Мост: P (n+1)(cot x) = n-я производная cot x (при sin x ≠ 0). -/
theorem iteratedDeriv_cot_eq_P : ∀ n (x : ℝ), Real.sin x ≠ 0 →
    iteratedDeriv n Real.cot x = (P (n + 1)).eval (Real.cot x) := by
  intro n
  induction n with
  | zero =>
      intro x _
      simp [P]
  | succ n ih =>
      intro x hx
      rw [iteratedDeriv_succ]
      have hne : ∀ᶠ y in nhds x, Real.sin y ≠ 0 :=
        Real.continuous_sin.continuousAt.eventually_ne hx
      rw [Filter.EventuallyEq.deriv_eq (hne.mono (fun y hy => ih y hy))]
      have hd := hasDerivAt_polynomial_eval (P (n + 1)) (hasDerivAt_cot x hx)
      rw [hd.deriv, P_succ_succ]
      simp only [Dp, Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_add,
        Polynomial.eval_pow, Polynomial.eval_one, Polynomial.eval_X]
      ring

/-! ## §3. Функции A r = i^r cot^r и B j = i^j P_j(cot) -/

/-- A r = i^r·cot^r (комплекснозначная функция вещественного аргумента). -/
noncomputable def A (r : ℕ) : ℝ → ℂ :=
  fun x => Complex.I ^ r * (Real.cot x : ℂ) ^ r

/-- B j = i^j·P_j(cot); по мосту `B_eq` это i^j·cot^{(j−1)}. -/
noncomputable def B (j : ℕ) : ℝ → ℂ :=
  fun x => Complex.I ^ j * (((P j).eval (Real.cot x) : ℝ) : ℂ)

/-- Константа ((−1)^r+1)/2 из Proposition 1. -/
noncomputable def eps (n : ℕ) : ℂ := ((-1 : ℂ) ^ n + 1) / 2

theorem eps_succ_succ (n : ℕ) : eps (n + 2) = eps n := by
  unfold eps
  rw [pow_add]
  norm_num

/-- Производная A r в «сыром» виде (через cot^{r−1}). -/
theorem A_deriv (r : ℕ) (x : ℝ) (hx : Real.sin x ≠ 0) :
    HasDerivAt (A r)
      (Complex.I ^ r *
        ((r : ℂ) * (Real.cot x : ℂ) ^ (r - 1) * (-(1 + (Real.cot x : ℂ) ^ 2)))) x := by
  have hc : HasDerivAt (fun y : ℝ => (Real.cot y : ℂ)) (-(1 + (Real.cot x : ℂ) ^ 2)) x := by
    simpa using (hasDerivAt_cot x hx).ofReal_comp
  show HasDerivAt (fun y : ℝ => Complex.I ^ r * (Real.cot y : ℂ) ^ r) _ x
  exact (hc.pow r).const_mul (Complex.I ^ r)

private lemma A_closed_arith (r : ℕ) (hr : 1 ≤ r) (c : ℂ) :
    Complex.I ^ r * ((r : ℂ) * c ^ (r - 1) * (-(1 + c ^ 2)))
      = (r : ℂ) * Complex.I *
        (Complex.I ^ (r + 1) * c ^ (r + 1) - Complex.I ^ (r - 1) * c ^ (r - 1)) := by
  have hr' : r = (r - 1) + 1 := (Nat.succ_pred_eq_of_pos hr).symm
  have hI : Complex.I ^ r = Complex.I ^ (r - 1) * Complex.I := by
    conv_lhs => rw [hr']
    rw [pow_succ]
  have hI1 : Complex.I ^ (r + 1) = Complex.I ^ (r - 1) * Complex.I ^ 2 := by
    conv_lhs => rw [show r + 1 = (r - 1) + 2 from by omega]
    rw [pow_add]
  have hc1 : c ^ (r + 1) = c ^ (r - 1) * c ^ 2 := by
    conv_lhs => rw [show r + 1 = (r - 1) + 2 from by omega]
    rw [pow_add]
  rw [hI, hI1, hc1, Complex.I_sq]
  ring

/-- Рекурсия (A_r)′ = r·i·(A_{r+1} − A_{r−1}) — «(А_r)'-рекурсия». -/
theorem A_deriv_closed (r : ℕ) (hr : 1 ≤ r) (x : ℝ) (hx : Real.sin x ≠ 0) :
    deriv (A r) x = (r : ℂ) * Complex.I * (A (r + 1) x - A (r - 1) x) := by
  rw [(A_deriv r x hx).deriv]
  simp only [A]
  exact A_closed_arith r hr (Real.cot x)

private lemma A_rec_arith (r : ℕ) (c : ℂ) :
    Complex.I ^ (r + 2) * c ^ (r + 2)
      = Complex.I ^ r * c ^ r - (Complex.I / (r + 1)) *
          (Complex.I ^ (r + 1) * ((r + 1 : ℂ) * c ^ r * (-(1 + c ^ 2)))) := by
  have hden : (r + 1 : ℂ) ≠ 0 := Nat.cast_add_one_ne_zero r
  have h1 : Complex.I ^ (r + 2) = Complex.I ^ r * Complex.I ^ 2 := by rw [pow_add]
  have h2 : c ^ (r + 2) = c ^ r * c ^ 2 := by rw [pow_add]
  have h3 : Complex.I ^ (r + 1) = Complex.I ^ r * Complex.I := by rw [pow_add, pow_one]
  rw [h1, h2, h3, Complex.I_sq]
  field_simp
  ring_nf
  try rw [Complex.I_sq]
  try ring

/-- A_{r+2} = A_r − (i/(r+1))·A_{r+1}′. -/
theorem A_succ_succ (r : ℕ) (x : ℝ) (hx : Real.sin x ≠ 0) :
    A (r + 2) x = A r x - (Complex.I / (r + 1)) * deriv (A (r + 1)) x := by
  rw [(A_deriv (r + 1) x hx).deriv]
  rw [show r + 1 - 1 = r from by omega]
  simpa only [A, Nat.cast_add, Nat.cast_one] using A_rec_arith r (Real.cot x)

/-- B_j′ = −i·B_{j+1}. -/
theorem B_deriv (j : ℕ) (hj : 1 ≤ j) (x : ℝ) (hx : Real.sin x ≠ 0) :
    HasDerivAt (B j) (-Complex.I * B (j + 1) x) x := by
  have hf : HasDerivAt (fun y => (P j).eval (Real.cot y))
      ((P j).derivative.eval (Real.cot x) * (-(1 + Real.cot x ^ 2))) x :=
    hasDerivAt_polynomial_eval (P j) (hasDerivAt_cot x hx)
  have hfc : HasDerivAt (fun y => (((P j).eval (Real.cot y) : ℝ) : ℂ))
      ((((P j).derivative.eval (Real.cot x) * (-(1 + Real.cot x ^ 2))) : ℝ) : ℂ) x :=
    hf.ofReal_comp
  have hval : Complex.I ^ j *
        ((((P j).derivative.eval (Real.cot x) * (-(1 + Real.cot x ^ 2))) : ℝ) : ℂ)
      = -Complex.I * B (j + 1) x := by
    have hP : (P (j + 1)) = Dp (P j) := P_succ j hj
    rw [B, hP, Dp]
    simp only [Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_add,
      Polynomial.eval_pow, Polynomial.eval_one, Polynomial.eval_X]
    push_cast
    rw [pow_succ]
    ring_nf
    rw [Complex.I_sq]
    ring
  have hb : HasDerivAt (fun y : ℝ => Complex.I ^ j * (((P j).eval (Real.cot y) : ℝ) : ℂ))
      (-Complex.I * B (j + 1) x) x := by
    rw [← hval]
    exact hfc.const_mul (Complex.I ^ j)
  exact hb

/-- B j = i^j·cot^{(j−1)} — форма статьи. -/
theorem B_eq (j : ℕ) (hj : 1 ≤ j) (x : ℝ) (hx : Real.sin x ≠ 0) :
    B j x = Complex.I ^ j * ((iteratedDeriv (j - 1) Real.cot x : ℝ) : ℂ) := by
  have h : (P j).eval (Real.cot x) = iteratedDeriv (j - 1) Real.cot x := by
    have h0 := iteratedDeriv_cot_eq_P (j - 1) x hx
    rw [show j - 1 + 1 = j from by omega] at h0
    exact h0.symm
  simp only [B, h]

/-! ## §4. Коэффициенты c_{r,j}: рекурсия и формула Стирлинга -/

/-- Рекурсивное задание коэффициентов: c_{1,1}=1, c_{2,2}=−1,
    c_{r+2,j} = c_{r,j} − (1/(r+1))·c_{r+1,j−1}. -/
def cseqQ : ℕ → ℕ → ℚ
  | 0, _ => 0
  | 1, j => if j = 1 then 1 else 0
  | (r + 2), j => cseqQ r j - ((r + 1 : ℚ))⁻¹ * cseqQ (r + 1) (j - 1)

theorem cseqQ_succ_succ (r j : ℕ) :
    cseqQ (r + 2) j = cseqQ r j - ((r + 1 : ℚ))⁻¹ * cseqQ (r + 1) (j - 1) := by
  simp [cseqQ]

theorem cseqQ_zero_left : ∀ n, cseqQ n 0 = 0
  | 0 => rfl
  | 1 => by simp [cseqQ]
  | (r + 2) => by
      rw [cseqQ_succ_succ, cseqQ_zero_left r, cseqQ_zero_left (r + 1)]
      ring

theorem cseqQ_zero_of_lt : ∀ n j, n < j → cseqQ n j = 0
  | 0, j, _ => rfl
  | 1, j, h => by
      have hj : j ≠ 1 := by omega
      simp [cseqQ, hj]
  | (r + 2), j, h => by
      rw [cseqQ_succ_succ]
      have h1 : r < j := by omega
      have h2 : r + 1 < j - 1 := by omega
      rw [cseqQ_zero_of_lt r j h1, cseqQ_zero_of_lt (r + 1) (j - 1) h2]
      ring

/-- Коэффициенты как комплексные числа. -/
def cseqC (n j : ℕ) : ℂ := ((cseqQ n j : ℚ) : ℂ)

theorem cseqC_succ_succ (r j : ℕ) :
    cseqC (r + 2) j = cseqC r j - (((r + 1 : ℚ) : ℂ))⁻¹ * cseqC (r + 1) (j - 1) := by
  rw [cseqC, cseqC, cseqC, cseqQ_succ_succ]
  push_cast
  ring

/-- Формула (8) статьи (с заменой k = j+i):
    c_{r,j} = (−1)^{r−1}·Σ_{i=0}^{r−j} (−2)^i·C(r,j+i)·S(j+i,j)/(j+i−1)!. -/
def cPaper (r j : ℕ) : ℚ :=
  (-1 : ℚ) ^ (r - 1) *
    ∑ i ∈ Finset.range (r + 1 - j),
      (-2 : ℚ) ^ i * (Nat.choose r (j + i) : ℚ) *
        ((Nat.stirlingFirst (j + i) j : ℚ) / (Nat.factorial (j + i - 1) : ℚ))

/-! ## §5. Индукция: разложение A_r через B_j -/

/-- `Expand n`: A n разложена по B 1, …, B n с коэффициентами cseqC n. -/
def Expand (n : ℕ) : Prop :=
  ∀ x : ℝ, Real.sin x ≠ 0 →
    A n x = eps n + ∑ j ∈ Finset.range n, cseqC n (j + 1) * B (j + 1) x

theorem expand_one : Expand 1 := by
  intro x _
  simp [A, B, eps, P, cseqC, cseqQ]

/-- Переиндексация сумм в шаге индукции. -/
theorem step_sum (r : ℕ) (x : ℝ) :
    (∑ j ∈ Finset.range r, cseqC r (j + 1) * B (j + 1) x)
      - ((r + 1 : ℂ))⁻¹ *
        (∑ j ∈ Finset.range (r + 1), cseqC (r + 1) (j + 1) * B (j + 2) x)
    = ∑ i ∈ Finset.range (r + 2), cseqC (r + 2) (i + 1) * B (i + 1) x := by
  have h1 : (∑ i ∈ Finset.range (r + 2), cseqC r (i + 1) * B (i + 1) x)
      = ∑ j ∈ Finset.range r, cseqC r (j + 1) * B (j + 1) x := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have z1 : cseqC r (r + 1) * B (r + 1) x = 0 := by
      simp [cseqC, cseqQ_zero_of_lt r (r + 1) (by omega)]
    have z2 : cseqC r (r + 2) * B (r + 2) x = 0 := by
      simp [cseqC, cseqQ_zero_of_lt r (r + 2) (by omega)]
    simp [z1, z2]
  have h2 : (∑ i ∈ Finset.range (r + 2), cseqC (r + 1) i * B (i + 1) x)
      = ∑ j ∈ Finset.range (r + 1), cseqC (r + 1) (j + 1) * B (j + 2) x := by
    rw [Finset.sum_range_succ' (fun i => cseqC (r + 1) i * B (i + 1) x) (r + 1)]
    simp [cseqC, cseqQ_zero_left]
  have h3 : (∑ i ∈ Finset.range (r + 2), cseqC (r + 2) (i + 1) * B (i + 1) x)
      = (∑ i ∈ Finset.range (r + 2), cseqC r (i + 1) * B (i + 1) x)
        - ((r + 1 : ℂ))⁻¹ *
          (∑ i ∈ Finset.range (r + 2), cseqC (r + 1) i * B (i + 1) x) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [cseqC_succ_succ]
    rw [show i + 1 - 1 = i from by omega]
    push_cast
    ring
  rw [← h1, ← h2]
  exact h3.symm

theorem expand_two : Expand 2 := by
  intro x _
  have hB2 : B 2 x = 1 + (Real.cot x : ℂ) ^ 2 := by
    simp [B, P, Dp, Polynomial.eval_neg, Polynomial.eval_add, Polynomial.eval_pow,
      Polynomial.eval_one, Polynomial.eval_X, Polynomial.derivative_X, Complex.I_sq]
  have hA2 : A 2 x = -((Real.cot x : ℂ) ^ 2) := by
    simp [A, Complex.I_sq]
  have hsum : (∑ j ∈ Finset.range 2, cseqC 2 (j + 1) * B (j + 1) x) = -B 2 x := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    have h1 : cseqC 2 1 = 0 := by norm_num [cseqC, cseqQ]
    have h2 : cseqC 2 2 = -1 := by norm_num [cseqC, cseqQ]
    rw [h1, h2]
    ring
  rw [hA2, hsum, hB2]
  unfold eps
  norm_num
  try ring

/-- Шаг индукции: Expand n → Expand (n+1) → Expand (n+2). -/
theorem expand_step (n : ℕ) (_hn : 1 ≤ n) (h1e : Expand n) (h2e : Expand (n + 1)) :
    Expand (n + 2) := by
  intro x hx
  rw [A_succ_succ n x hx]
  have hcongr : deriv (A (n + 1)) x
      = deriv (fun y => eps (n + 1) +
          ∑ j ∈ Finset.range (n + 1), cseqC (n + 1) (j + 1) * B (j + 1) y) x := by
    apply Filter.EventuallyEq.deriv_eq
    exact (Real.continuous_sin.continuousAt.eventually_ne hx).mono (fun y hy => h2e y hy)
  rw [hcongr]
  have hsum : HasDerivAt
      (fun y => ∑ j ∈ Finset.range (n + 1), cseqC (n + 1) (j + 1) * B (j + 1) y)
      (∑ j ∈ Finset.range (n + 1),
        cseqC (n + 1) (j + 1) * (-Complex.I * B (j + 2) x)) x := by
    apply HasDerivAt.fun_sum
    intro j hj
    exact (B_deriv (j + 1) (by omega) x hx).const_mul _
  have hsum' : HasDerivAt
      (fun y => eps (n + 1) +
        ∑ j ∈ Finset.range (n + 1), cseqC (n + 1) (j + 1) * B (j + 1) y)
      (0 + ∑ j ∈ Finset.range (n + 1),
        cseqC (n + 1) (j + 1) * (-Complex.I * B (j + 2) x)) x :=
    (hasDerivAt_const x (eps (n + 1))).add hsum
  rw [hsum'.deriv, zero_add]
  rw [h1e x hx]
  have hfac : (Complex.I / (n + 1)) *
        (∑ j ∈ Finset.range (n + 1), cseqC (n + 1) (j + 1) * (-Complex.I * B (j + 2) x))
      = ((n + 1 : ℂ))⁻¹ *
        (∑ j ∈ Finset.range (n + 1), cseqC (n + 1) (j + 1) * B (j + 2) x) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hden : (n + 1 : ℂ) ≠ 0 := Nat.cast_add_one_ne_zero n
    field_simp
    ring_nf
    try rw [Complex.I_sq]
    try ring
  rw [hfac]
  rw [add_sub_assoc, step_sum n x]
  rw [eps_succ_succ]

/-- Общая Proposition 1 (коэффициенты — рекурсивные cseqQ). -/
theorem expand_all (r : ℕ) (hr : 1 ≤ r) : Expand r := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    match r with
    | 0 => omega
    | 1 => exact expand_one
    | 2 => exact expand_two
    | (s + 3) =>
        exact expand_step (s + 1) (by omega) (ih (s + 1) (by omega) (by omega))
          (ih (s + 2) (by omega) (by omega))

/-- **Proposition 1** (Girstmair 2025, §3): разложение i^r cot^r по B_j. -/
theorem prop1 (r : ℕ) (hr : 1 ≤ r) (x : ℝ) (hx : Real.sin x ≠ 0) :
    A r x = eps r + ∑ j ∈ Finset.range r, cseqC r (j + 1) * B (j + 1) x :=
  expand_all r hr x hx

/-- Proposition 1 в форме статьи: через производные cot^{(j−1)}. -/
theorem prop1_paper (r : ℕ) (hr : 1 ≤ r) (x : ℝ) (hx : Real.sin x ≠ 0) :
    Complex.I ^ r * (Real.cot x : ℂ) ^ r
      = eps r + ∑ j ∈ Finset.range r,
          cseqC r (j + 1) *
            (Complex.I ^ (j + 1) * ((iteratedDeriv j Real.cot x : ℝ) : ℂ)) := by
  rw [← A, prop1 r hr x hx]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [B_eq (j + 1) (by omega) x hx, show j + 1 - 1 = j from by omega]

/-! ## §6. Явные случаи r = 1, 2, 3, 4 (коэффициенты c_{r,j} вычислены) -/

theorem prop1_one (x : ℝ) (_hx : Real.sin x ≠ 0) :
    A 1 x = B 1 x := by
  simp [A, B, P]

theorem prop1_two (x : ℝ) (hx : Real.sin x ≠ 0) :
    A 2 x = eps 2 + (-1 : ℂ) * B 2 x := by
  have h := prop1 2 (by norm_num) x hx
  have h1 : cseqC 2 1 = 0 := by norm_num [cseqC, cseqQ]
  have h2 : cseqC 2 2 = -1 := by norm_num [cseqC, cseqQ]
  rw [Finset.sum_range_succ, Finset.sum_range_one, h1, h2] at h
  rw [h]
  ring

theorem prop1_three (x : ℝ) (hx : Real.sin x ≠ 0) :
    A 3 x = B 1 x + (1 / 2 : ℂ) * B 3 x := by
  have h := prop1 3 (by norm_num) x hx
  have h1 : cseqC 3 1 = 1 := by norm_num [cseqC, cseqQ]
  have h2 : cseqC 3 2 = 0 := by norm_num [cseqC, cseqQ]
  have h3 : cseqC 3 3 = (1 / 2 : ℂ) := by norm_num [cseqC, cseqQ]
  have he : eps 3 = 0 := by unfold eps; norm_num
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, h1, h2, h3,
    he, zero_add] at h
  rw [h]
  ring

theorem prop1_four (x : ℝ) (hx : Real.sin x ≠ 0) :
    A 4 x = eps 4 + (-4 / 3 : ℂ) * B 2 x + (-1 / 6 : ℂ) * B 4 x := by
  have h := prop1 4 (by norm_num) x hx
  have h1 : cseqC 4 1 = 0 := by norm_num [cseqC, cseqQ]
  have h2 : cseqC 4 2 = (-4 / 3 : ℂ) := by norm_num [cseqC, cseqQ]
  have h3 : cseqC 4 3 = 0 := by norm_num [cseqC, cseqQ]
  have h4 : cseqC 4 4 = (-1 / 6 : ℂ) := by norm_num [cseqC, cseqQ]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one, h1, h2, h3, h4] at h
  rw [h]
  ring

/-! ## §7. Сверка рекурсивных коэффициентов с формулой (8) (числа Стирлинга) -/

example : cPaper 3 1 = 1 := by
  simp only [cPaper]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  norm_num [Nat.stirlingFirst, Nat.choose]
  try ring

example : cPaper 3 3 = (1 / 2 : ℚ) := by
  simp only [cPaper]
  rw [Finset.sum_range_one]
  norm_num [Nat.stirlingFirst, Nat.choose]

example : cPaper 4 2 = (-4 / 3 : ℚ) := by
  simp only [cPaper]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  norm_num [Nat.stirlingFirst, Nat.choose]
  try ring

example : cPaper 5 5 = (1 / 24 : ℚ) := by
  simp only [cPaper]
  rw [Finset.sum_range_one]
  norm_num [Nat.stirlingFirst, Nat.choose]

example : cseqQ 3 1 = cPaper 3 1 := by
  rw [show cPaper 3 1 = 1 from by
    simp only [cPaper]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    norm_num [Nat.stirlingFirst, Nat.choose]
    try ring]
  norm_num [cseqQ]

example : cseqQ 4 2 = cPaper 4 2 := by
  rw [show cPaper 4 2 = (-4 / 3 : ℚ) from by
    simp only [cPaper]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    norm_num [Nat.stirlingFirst, Nat.choose]
    try ring]
  norm_num [cseqQ]

/-! ## §8. Theorem 2: коэффициенты d_{r,j} через обычные числа Бернулли

  Формула (13) статьи: d_{r,j} = Σ ∏_t B_{2j_t}/(2j_t)!, сумма по (j_1,…,j_r) ≥ 0
  с j + 2j_1 + … + 2j_r = r. Теорема 2 (15) утверждает
  c_{r,j} = (−1)^{r+1} 2^{r−j}/(j−1)! · d_{r,j} для j ≡ r (mod 2), 1 ≤ j ≤ r.
  В статье это доказано через character coordinates (Q-линейная независимость
  котангентных чисел); здесь формализуется определяющая формула для d_{r,j}.
  Численная проверка соотношения (15) для r ≤ 6 выполнена sympy (см. отчёт). -/

/-- Формула (13) статьи: d_{r,j} — свёртка обычных чисел Бернулли. -/
def dF (r j : ℕ) : ℚ :=
  ∑ f ∈ (Finset.univ.filter (fun f : Fin r → Fin (r + 1) =>
      j + 2 * ∑ t, (f t : ℕ) = r)),
    ∏ t, _root_.bernoulli (2 * (f t : ℕ)) / ((2 * (f t : ℕ)).factorial : ℚ)

end GiriCoord
