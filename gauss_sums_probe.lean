import Mathlib.Analysis.Fourier.ZMod
import analytic_L

/-!
# gauss_sums_probe.lean — КИРПИЧ 3: гауссовы суммы квадратичных характеров (namespace `GaussSums`)

Контекст: задача W-E5 / glueGoal (формула Дирихле L(1,χ) = −(π/(p√p))·Σχ(a)a для
χ_p = (·/p), p ≡ 3 mod 4) и E-B (rootNumber через τ(χ_p)). Файл — фундаментальная
разведка: какие куски «|τ|² = p», «τ² = χ(−1)·p», «знак τ» уже лежат в mathlib
(olean @5aedf732, собран в .lake), а какие надо доказывать руками.

КЛЮЧЕВОЕ ОТКРЫТИЕ: ядро теории гауссовых сумм над конечными полями в mathlib УЖЕ ЕСТЬ:
* `Mathlib/NumberTheory/GaussSum.lean`: `gaussSum (χ : MulChar R R') (ψ : AddChar R R') :=
  ∑ a, χ a * ψ a` + **`gaussSum_sq`** (квадратичный χ ⟹ gaussSum^2 = χ(−1)·#R),
  **`gaussSum_mul_gaussSum_eq_card`** (gaussSum χ ψ · gaussSum χ⁻¹ ψ⁻¹ = #R),
  `star_gaussSum_eq` (сопряжение инвертирует оба характера);
* `Mathlib/Analysis/SpecialFunctions/Complex/CircleAddChar.lean`: **`ZMod.stdAddChar`** —
  аддитивный характер a ↦ e^{2πi·a/p} : `AddChar (ZMod p) ℂ`, леммы `stdAddChar_coe`,
  `isPrimitive_stdAddChar` (примитивность для любого p > 0), инъективность;
* `Mathlib/NumberTheory/LegendreSymbol/QuadraticChar/Basic.lean`: `quadraticChar`,
  `quadraticChar_ne_one` (нетривиальность при нечётной характеристике),
  `quadraticChar_exists_neg_one'`, `quadraticChar_card_sqrts` (#{x | x² = a} = χ(a) + 1);
* `Mathlib/NumberTheory/LegendreSymbol/AddCharacter.lean`: `AddChar.sum_mulShift`
  (аддитивная ортогональность: ∑_x ψ(x·b) = #R·[b = 0] для примитивного ψ), `sum_eq_zero_of_ne_one`;
* χ_p уже построен в `AnalyticL.chi_p p : DirichletCharacter ℂ p` (= `MulChar (ZMod p) ℂ`,
  `DirichletCharacter` — abbrev!) с `chi_p_isQuadratic`, `chi_p_inv`, `chi_p_neg_one`.

СЛЕДСТВИЕ: (G1) |τ|² = p и (G2-первая половина) τ² = χ(−1)·p = (−1)^{(p−1)/2}·p — это
НЕ «5–10 дней формализации», а ~5 строк поверх `gaussSum_sq`/`gaussSum_mul_gaussSum_eq_card`
+ нетривиальность χ_p (одна новая лемма `chi_p_ne_one`, p ≠ 2).
ЗНАК же τ (теорема Гаусса 1801: τ = √p при p ≡ 1 mod 4, τ = i·√p при p ≡ 3 mod 4) в mathlib
НЕ формализован (нет лемм о Σ_a e^{2πia²/p} в ℂ); ниже — def-цели + честный план (§4).

## Содержание файла
§1 #check-отчёт: exp-инфраструктура (stdAddChar), gaussSum-теоремы, аддитивная/χ-ортогональность.
§2 def `tau` (= Σ_{a mod p} χ_p(a)·e^{2πia/p}, форма mathlib) + `quadraticGaussSum`
   (= Σ_a e^{2πia²/p}) + мостики к явным формулам через Complex.exp.
§3 ДОКАЗАННЫЕ теоремы (0 sorry/axiom/admit/unsafe):
   * `gauss_abs_sq`   — (G1) |τ|² = τ·conj(τ) = p;
   * `gauss_sq`       — (G2а) τ² = χ_p(−1)·p (χ_p(−1) = (−1)^{(p−1)/2} — Лежандр);
   * `gauss_sq_of_mod_four` — для p ≡ 3 (mod 4): **τ² = −p** (нужно в E-B/W-C1);
   * `chi_p_ne_one`, `sum_stdAddChar_mul_eq` (аддитивная ортогональность),
     `sum_stdAddChar_eq_zero`, `stdAddChar_exp`, `tau_eq_sum_exp`.
§4 def-ЦЕЛИ ЗНАКА (Prop-def'ы, типы проверены; доказательство — отдельная работа):
   `signGoal` (τ = i^{((p−1)/2)²}·√p), `signGoal_oneModFour`, `signGoal_threeModFour`
   + комментарий-план доказательства (мост τ = Σ_a e^{2πia²/p} доказан).
-/

noncomputable section

open scoped Real Topology
open Complex Finset

namespace GaussSums

-- =====================================================================
-- §1. #CHECK-ОТЧЁТ: что есть в mathlib (имена/сигнатуры подтверждены чтением
--      источников: NumberTheory/GaussSum.lean, Fourier/ZMod.lean,
--      SpecialFunctions/Complex/CircleAddChar.lean, LegendreSymbol/*)
-- =====================================================================

-- ---- аддитивный характер ZMod p → ℂ: a ↦ exp (2πI·a/p) (CircleAddChar.lean) ----
#check ZMod.stdAddChar
#check ZMod.stdAddChar_coe      -- stdAddChar (j : ZMod N) = exp (2 * π * I * j / N)
#check ZMod.toCircle_apply      -- toCircle j = exp (2 * π * I * j.val / N)  (в ℂ после coe)
#check ZMod.isPrimitive_stdAddChar
#check ZMod.injective_stdAddChar
-- ---- гауссовы суммы над конечными кольцами (NumberTheory/GaussSum.lean) ----
#check gaussSum
#check gaussSum_mul_gaussSum_eq_card
#check gaussSum_sq
#check star_gaussSum_eq
-- ---- суммы аддитивных характеров / ортогональность (LegendreSymbol/AddCharacter.lean) ----
#check AddChar.IsPrimitive
#check AddChar.sum_eq_zero_of_ne_one
#check AddChar.sum_mulShift
-- ---- квадратичный характер (LegendreSymbol/QuadraticChar/Basic.lean) ----
#check quadraticChar_ne_one
#check quadraticChar_exists_neg_one'
#check quadraticChar_card_sqrts  -- #{x : F | x^2 = a}.toFinset = quadraticChar F a + 1
#check quadraticChar_neg_one_iff_not_isSquare
-- ---- ZMod: кардинальность/характеристика ----
#check ZMod.card
#check ZMod.ringChar_zmod_n
#check ZMod.intCast_zmod_eq_zero_iff_dvd
-- ---- χ_p из analytic_L.lean (DirichletCharacter ℂ p = MulChar (ZMod p) ℂ — abbrev) ----
#check AnalyticL.chi_p
#check AnalyticL.chi_p_apply
#check AnalyticL.chi_p_isQuadratic
#check AnalyticL.chi_p_neg_one
#check MulChar.one_apply_coe    -- (1 : MulChar R R') a = 1 для a : Rˣ

-- =====================================================================
-- §2. ОПРЕДЕЛЕНИЯ
-- =====================================================================

variable {p : ℕ}

/-- Гауссова сумма квадратичного характера χ_p = (·/p) с комплексной экспонентой:
τ(χ_p) = Σ_{a mod p} χ_p(a)·e^{2πi·a/p} = `gaussSum (chi_p p) stdAddChar`.
Слагаемое a = 0 равно χ(0)·1 = 0, так что сумма фактически по a = 1..p−1, как в
формуле Дирихле. (χ : DirichletCharacter ℂ p — это в точности MulChar (ZMod p) ℂ.) -/
def tau (p : ℕ) [Fact p.Prime] : ℂ :=
  gaussSum (AnalyticL.chi_p p) (ZMod.stdAddChar (N := p))

/-- Квадратичная гауссова сумма (экспоненциальная): G(p) = Σ_{a mod p} e^{2πi·a²/p}.
Классика: для квадратичного χ_p выполнено τ(χ_p) = G(p) (обе стороны имеют квадрат
χ_p(−1)·p); знак-теорема Гаусса — это вычисление G(p) = √p·ε_p. -/
def quadraticGaussSum (p : ℕ) [NeZero p] : ℂ :=
  ∑ a : ZMod p, ZMod.stdAddChar (N := p) (a ^ 2)

/-- Нетривиальность χ_p = (·/p) как MulChar (ZMod p) ℂ при p ≠ 2: значение −1 на
неквадрате (существует при ringChar ≠ 2 — `quadraticChar_exists_neg_one'`). -/
lemma chi_p_ne_one (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) : AnalyticL.chi_p p ≠ 1 := by
  intro hχ
  have hrc : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n p]
    exact hp2
  rcases quadraticChar_exists_neg_one' (F := ZMod p) hrc with ⟨a, ha⟩
  have hχa₂ : AnalyticL.chi_p p (a : ZMod p) = (-1 : ℂ) := by
    rw [AnalyticL.chi_p_apply]
    exact_mod_cast ha
  have hχa₁ : AnalyticL.chi_p p (a : ZMod p) = 1 := by
    have hE := DFunLike.congr_fun hχ (a : ZMod p)
    -- hE : chi_p p (a) = (1 : MulChar (ZMod p) ℂ) (a)
    rw [hE]
    exact MulChar.one_apply_coe a
  rw [hχa₁] at hχa₂
  norm_num at hχa₂

/-- Аддитивная ортогональность на ZMod p (примитивность stdAddChar ⟹
`AddChar.sum_mulShift`): Σ_{x} e^{2πi·x·b/p} = p, если b = 0, и 0 иначе. -/
lemma sum_stdAddChar_mul_eq (p : ℕ) [Fact p.Prime] (b : ZMod p) :
    (∑ x : ZMod p, ZMod.stdAddChar (N := p) (x * b)) = if b = 0 then (p : ℂ) else 0 := by
  have hprim : (ZMod.stdAddChar (N := p)).IsPrimitive := ZMod.isPrimitive_stdAddChar p
  simpa [ZMod.card] using
    (AddChar.sum_mulShift (R := ZMod p) (R' := ℂ) (ψ := ZMod.stdAddChar (N := p)) b hprim)

/-- Σ_{a mod p} e^{2πi·a/p} = 0 (частный случай b = 1; нужно 1 ≠ 0 в ZMod p). -/
lemma sum_stdAddChar_eq_zero (p : ℕ) [Fact p.Prime] :
    (∑ x : ZMod p, ZMod.stdAddChar (N := p) x) = 0 := by
  have h1 : (1 : ZMod p) ≠ 0 := by
    intro hz
    simp at hz
  have h := sum_stdAddChar_mul_eq p (1 : ZMod p)
  simpa [h1] using h

/-- Явная формула stdAddChar через Complex.exp: ψ(a) = e^{2πi·a.val/p} (a.val —
представитель 0..p−1). Следствие `ZMod.toCircle_apply` + `stdAddChar_apply`. -/
lemma stdAddChar_exp (p : ℕ) [Fact p.Prime] (a : ZMod p) :
    ZMod.stdAddChar (N := p) a = Complex.exp (2 * Real.pi * Complex.I * (a.val : ℂ) / (p : ℂ)) := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]

/-- τ в явной форме Дирихле: τ(χ_p) = Σ_{a mod p} χ_p(a)·e^{2πi·a.val/p}
(слагаемое a = 0 равно нулю — χ_p(0) = 0). -/
lemma tau_eq_sum_exp (p : ℕ) [Fact p.Prime] :
    tau p = ∑ a : ZMod p, (AnalyticL.chi_p p) a *
      Complex.exp (2 * Real.pi * Complex.I * (a.val : ℂ) / (p : ℂ)) := by
  unfold tau
  rw [gaussSum]
  apply Finset.sum_congr rfl
  intro a ha
  rw [stdAddChar_exp]

-- =====================================================================
-- §3. ДОКАЗАННЫЕ ТЕОРЕМЫ: мост τ = Σψ(a²), (G1) |τ|² = p, (G2а) τ² = χ(−1)·p
-- =====================================================================

/-- **Мост**: τ(χ_p) = Σ_{a mod p} e^{2πi·a²/p} (τ — гауссова сумма χ_p, правая
часть — квадратичная экспоненциальная сумма G(p) = `quadraticGaussSum`).
Доказательство: (1) `quadraticChar_card_sqrts` — # {x | x² = b} = χ(b) + 1 (в ℤ),
перенос в ℂ + `Finset.sum_boole` дают коэффициентное тождество для индикатора;
(2) двойной пересчёт Σ_x ψ(x²) = Σ_b ψ(b)·(1 + χ(b)); (3) Σ_b ψ(b) = 0
(`sum_stdAddChar_eq_zero`); (4) коммутативность ⟹ gaussSum. -/
theorem tau_eq_quadraticGaussSum (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    tau p = quadraticGaussSum p := by
  classical
  have hrc : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n p]
    exact hp2
  -- (1) коэффициентное тождество: ∑_x [x² = b] = 1 + χ(b)  (в ℂ)
  have hcb : ∀ b : ZMod p,
      (∑ x : ZMod p, if x ^ 2 = b then (1 : ℂ) else 0) = 1 + (AnalyticL.chi_p p) b := by
    intro b
    have hz := quadraticChar_card_sqrts (F := ZMod p) hrc b
    have hzℂ : ((#{x : ZMod p | x ^ 2 = b}.toFinset : ℕ) : ℂ) =
        ((quadraticChar (ZMod p) b : ℤ) : ℂ) + 1 := by
      have h := congrArg (fun z : ℤ => (z : ℂ)) hz
      simpa using h
    have hsum : (∑ x : ZMod p, if x ^ 2 = b then (1 : ℂ) else 0) =
        ((#{x : ZMod p | x ^ 2 = b}.toFinset : ℕ) : ℂ) := by
      have h1 : (∑ x : ZMod p, if x ^ 2 = b then (1 : ℂ) else 0) =
          (((Finset.univ.filter (fun x : ZMod p => x ^ 2 = b)).card : ℕ) : ℂ) := by
        exact (Finset.sum_boole (s := Finset.univ)
          (p := fun x : ZMod p => x ^ 2 = b))
      have hf : Finset.univ.filter (fun x : ZMod p => x ^ 2 = b) =
          {x : ZMod p | x ^ 2 = b}.toFinset := by
        ext x
        simp
      rw [h1, hf]
    rw [hsum, hzℂ, AnalyticL.chi_p_apply]
    simp [add_comm]
  -- (2) двойной пересчёт
  have hdc : (∑ x : ZMod p, ZMod.stdAddChar (N := p) (x ^ 2)) =
      ∑ b : ZMod p, ZMod.stdAddChar (N := p) b * (1 + (AnalyticL.chi_p p) b) := by
    calc
      (∑ x : ZMod p, ZMod.stdAddChar (N := p) (x ^ 2))
          = ∑ x : ZMod p, ∑ b : ZMod p,
              (if b = x ^ 2 then ZMod.stdAddChar (N := p) b else 0) := by
              apply Finset.sum_congr rfl
              intro x hx
              simp [Finset.sum_ite_eq']
      _ = ∑ b : ZMod p, ∑ x : ZMod p,
              (if b = x ^ 2 then ZMod.stdAddChar (N := p) b else 0) := by
              rw [Finset.sum_comm]
      _ = ∑ b : ZMod p, ZMod.stdAddChar (N := p) b *
              (∑ x : ZMod p, if x ^ 2 = b then (1 : ℂ) else 0) := by
              apply Finset.sum_congr rfl
              intro b hb
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro x hx
              by_cases h : x ^ 2 = b
              · simp [h]
              · have hb : b ≠ x ^ 2 := by
                  intro hb
                  exact h hb.symm
                simp [h, hb]
      _ = ∑ b : ZMod p, ZMod.stdAddChar (N := p) b * (1 + (AnalyticL.chi_p p) b) := by
              simp_rw [hcb]
  -- (3)+(4) сборка
  have hG : quadraticGaussSum p = tau p := by
    unfold quadraticGaussSum tau
    rw [gaussSum]
    calc
      (∑ x : ZMod p, ZMod.stdAddChar (N := p) (x ^ 2))
          = ∑ b : ZMod p, ZMod.stdAddChar (N := p) b * (1 + (AnalyticL.chi_p p) b) := hdc
      _ = (∑ b : ZMod p, ZMod.stdAddChar (N := p) b) +
            (∑ b : ZMod p, ZMod.stdAddChar (N := p) b * (AnalyticL.chi_p p) b) := by
              simp_rw [mul_add, mul_one]
              rw [Finset.sum_add_distrib]
      _ = ∑ b : ZMod p, ZMod.stdAddChar (N := p) b * (AnalyticL.chi_p p) b := by
              rw [show (∑ b : ZMod p, ZMod.stdAddChar (N := p) b) = 0 from
                sum_stdAddChar_eq_zero p]
              simp
      _ = ∑ b : ZMod p, (AnalyticL.chi_p p) b * ZMod.stdAddChar (N := p) b := by
              apply Finset.sum_congr rfl
              intro b hb
              rw [mul_comm]
      _ = gaussSum (AnalyticL.chi_p p) (ZMod.stdAddChar (N := p)) := rfl
  exact hG.symm

-- =====================================================================
-- §3b. ДОКАЗАННЫЕ ТЕОРЕМЫ: (G1) |τ|² = p и (G2а) τ² = χ(−1)·p
-- =====================================================================

/-- **(G1) |τ(χ_p)|² = p** (ортогональность): τ·conj(τ) = p в ℂ.
Доказательство: `star_gaussSum_eq` даёт conj(τ) = gaussSum χ⁻¹ ψ⁻¹, а
`gaussSum_mul_gaussSum_eq_card` (χ нетривиален, ψ = stdAddChar примитивен) —
произведение τ·conj(τ) = #(ZMod p) = p. -/
theorem gauss_abs_sq (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    tau p * star (tau p) = (p : ℂ) := by
  unfold tau
  rw [star_gaussSum_eq]
  simpa [ZMod.card] using
    (gaussSum_mul_gaussSum_eq_card (R := ZMod p) (R' := ℂ) (χ := AnalyticL.chi_p p)
      (ψ := ZMod.stdAddChar (N := p)) (chi_p_ne_one p hp2) (ZMod.isPrimitive_stdAddChar p))

/-- **(G2а) τ(χ_p)² = χ_p(−1)·p** для квадратичного χ_p (χ_p(−1) = (−1/p) =
(−1)^{(p−1)/2} — значение Лежандра). Готовый mathlib-результат `gaussSum_sq`
(квадратичность + нетривиальность χ_p + примитивность stdAddChar). -/
theorem gauss_sq (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    tau p ^ 2 = (AnalyticL.chi_p p (-1 : ZMod p)) * (p : ℂ) := by
  unfold tau
  rw [gaussSum_sq (χ := AnalyticL.chi_p p) (ψ := ZMod.stdAddChar (N := p))
    (chi_p_ne_one p hp2) (AnalyticL.chi_p_isQuadratic p) (ZMod.isPrimitive_stdAddChar p)]
  simp [ZMod.card]

/-- **Следствие для glueGoal (p ≡ 3 mod 4): τ(χ_p)² = −p** — ровно W-C1 из
дорожной карты E-B (разложение rootNumber: |rootNumber|² = 1, rootNumber = τ/√p-комбинация). -/
theorem gauss_sq_of_mod_four (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) :
    tau p ^ 2 = -(p : ℂ) := by
  have hp2 : p ≠ 2 := by
    intro hp2
    subst p
    norm_num at hp
  rw [gauss_sq p hp2]
  rw [AnalyticL.chi_p_neg_one p hp]
  simp

-- =====================================================================
-- §4. def-ЦЕЛИ ЗНАКА (теорема Гаусса 1801; Prop-def'ы — типы проверены Lean'ом,
--      доказательства НЕ включены) + план
-- =====================================================================

/-- **Знак гауссовой суммы (теорема Гаусса 1801)** в единой формуле:
τ(χ_p) = i^{((p−1)/2)²}·√p, где ε_p = i^{((p−1)/2)²} равно 1 при p ≡ 1 (mod 4)
((p−1)/2 чётно ⟹ ((p−1)/2)² ≡ 0 mod 4) и равно i при p ≡ 3 (mod 4)
((p−1)/2 нечётно ⟹ ((p−1)/2)² ≡ 1 mod 4). В ℂ: √p = (Real.sqrt (p : ℝ) : ℂ). -/
def signGoal (p : ℕ) [Fact p.Prime] : Prop :=
  tau p = Complex.I ^ (((p - 1) / 2) ^ 2) * (Real.sqrt (p : ℝ) : ℂ)

/-- Знак для p ≡ 1 (mod 4): τ(χ_p) = +√p (частный случай `signGoal`). -/
def signGoal_oneModFour (p : ℕ) [Fact p.Prime] (_hp : p % 4 = 1) : Prop :=
  tau p = (Real.sqrt (p : ℝ) : ℂ)

/-- Знак для p ≡ 3 (mod 4) — именно этот случай нужен glueGoal (K = ℚ(√−p)):
τ(χ_p) = i·√p. Вместе с `gauss_sq_of_mod_four` это выделяет τ среди двух корней
уравнения z² = −p (второй — −i√p). -/
def signGoal_threeModFour (p : ℕ) [Fact p.Prime] (_hp : p % 4 = 3) : Prop :=
  tau p = Complex.I * (Real.sqrt (p : ℝ) : ℂ)

-- (Мост τ ↔ квадратичная экспоненциальная сумма ДОКАЗАН как теорема
-- `tau_eq_quadraticGaussSum` в §3: τ(χ_p) = Σ_{a mod p} e^{2πi·a²/p}.
-- По `quadraticChar_card_sqrts` (#{x | x² = a} = χ(a) + 1) двойной пересчёт даёт
-- Σ_a ψ(a²) = Σ_b ψ(b)·(1 + χ(b)) = Σ_b ψ(b) + τ = τ (Σ_b ψ(b) = 0 — аддитивная
-- ортогональность). Мост — вход в знак: |G(p)|² = p считается той же
-- ортогональностью после замены (a,b) ↦ (u,v) = (a+b, a−b), а сам знак
-- G(p) = √p·ε_p — теорема Гаусса.)

/-!
# ИТОГ РАЗВЕДКИ и ЧЕСТНЫЙ ПЛАН ЗНАКА (что достроить для signGoal)

## Уже доказано здесь (rc = 0, 0 sorry/axiom/admit/unsafe)
* **Мост**: `tau_eq_quadraticGaussSum p hp2 : tau p = quadraticGaussSum p` —
  τ(χ_p) = Σ_{a mod p} e^{2πi·a²/p} (через `quadraticChar_card_sqrts` +
  `Finset.sum_boole` + `sum_stdAddChar_eq_zero`);
* `gauss_abs_sq p hp2 : tau p * star (tau p) = (p : ℂ)` — (G1) |τ|² = p;
* `gauss_sq p hp2 : tau p ^ 2 = chi_p p (-1) * (p : ℂ)` — (G2а) τ² = χ(−1)·p;
* `gauss_sq_of_mod_four p hp : tau p ^ 2 = -(p : ℂ)` при p % 4 = 3 (нужно W-C1/E-B);
* `chi_p_ne_one`, `sum_stdAddChar_mul_eq`, `sum_stdAddChar_eq_zero` (аддитивная
  ортогональность: Σ_x ψ(xb) = p·[b=0], Σ_x ψ(x) = 0), `stdAddChar_exp`,
  `tau_eq_sum_exp` (явная форма τ через Complex.exp (2πI·a.val/p)).

## Что в mathlib есть / чего НЕТ для знака
* ЕСТЬ: `gaussSum_sq`, `gaussSum_mul_gaussSum_eq_card`, `star_gaussSum_eq`,
  `AddChar.sum_mulShift`, `quadraticChar_card_sqrts`, `quadraticChar_ne_one`,
  примитивность/явный вид `ZMod.stdAddChar`. Из них (G1) и τ² = χ(−1)p — прямые
  следствия (доказаны выше, ~40 строк новых лемм всего).
* НЕТ: комплексных лемм о Σ_a e^{2πia²/p} (значения, знак), `Complex.exp`-версий
  exp (2πi·k/p) ≠ 1 для p ∤ k, p > 1 (примитивность корня) — пришлось бы строить
  из `exp_eq_one_iff`-аппарата; в signGoal-доказательстве они не нужны, если идти
  через мост (доказан!) + квадратичную сумму (ниже).

## План (оценка объёма для signGoal): ~3–6 дней Lean-работы, 2 шага
Шаг A (мост, СДЕЛАН): `tau_eq_quadraticGaussSum p hp2 : tau p = quadraticGaussSum p`
— τ = G(p), G(p) := Σ_a ψ(a²): двойной пересчёт по `quadraticChar_card_sqrts`
(ℤ-форма # {x | x² = a} = χ(a)+1, перенос в ℂ) + `Finset.sum_boole` +
`sum_stdAddChar_eq_zero`.

Шаг B (|G|² = p, ~0.5–1 день): |G(p)|² = Σ_{a,b} ψ(a² − b²): замена (a,b) ↦
(u, v) = (a+b, a−b) (биекция ZMod p² при p ≠ 2 — 2 обратим), a² − b² = uv, и
Σ_{u,v} ψ(uv) = Σ_u (Σ_v ψ(uv)) = p (аддитивная ортогональность, `sum_stdAddChar_mul_eq`).
Это даёт |G|² = p — согласованность с (G1); знак всё ещё не выделен.

Шаг C (ЗНАК, 2–4 дня — самая трудная часть): нужно показать, что G(p)/√p ∈ {±1, ±i}
и выбрать ветку. Классические пути:
  (i) разбиение по чётности a (p нечётно): 2b ↦ 4b², 2b+1 ↦ (2b+1)²; свести к
      суммам по b < p с ψ-сдвигами; требует тригонометрических тождеств
      Σ_b ψ((2b+1)²) через полусуммы — в Lean тяжело (оценка 2–4 дня).
  (ii) аналитический (Фурье на ZMod p уже есть — `ZMod.dft`, inversion!):
      G(p)²-счёт через свёртки на ZMod p и сравнение с τ² = χ(−1)p + |τ|² = p
      (оба доказаны) выделяет G(p) ∈ {±√(χ(−1)p)}; остаётся отбросить «−»: для
      этого нужно хоть какое-то неравенство/монотонность (например,
      G(p) = 1 + 2Σ_{QR}ψ(a), вещественная/мнимая части, Re-оценки) — Lean-средства
      для Σ Re ψ(a) = Σ cos(2πa/p) по QR-классам; трудоёмко.
  (iii) для ОТДЕЛЬНЫХ p (7, 11, 19, 23 — рабочие witness-файлы проекта) знак можно
      проверить вычислением (ψ(a) = e^{2πi·a/p} через `Complex.exp` численно не
      считается — нужен ring-подход к корням, напр. через zmodChar с ζ := e^{2πi/p}
      как алгебраическим корнем; в общем виде это ровно шаг C).

## Что осталось для glueGoal (W-E5), помимо знака
Самой формуле Дирихле L(1,χ_p) = −(π/(p√p))·Σχ(a)a знак τ нужен при выводе
L(1,χ)-значения из ФУ/рядов Фурье; |τ|² = p и τ² = χ(−1)p уже дают модуль и
квадрат rootNumber. Ветка signGoal_threeModFour (τ = i√p при p ≡ 3 mod 4) — та,
что нужна для K = ℚ(√−p) (χ_p(−1) = −1 ⟹ τ² = −p ⟹ τ = ±i√p; положительная
мнимая ветвь — следствие шага C).
-/

end GaussSums
