import gauss_sums_probe

/-!
# gauss_sign_cyclotomic.lean — КИРПИЧ C3b: ЗНАК гауссовой суммы, p ≡ 3 (mod 4)

Контекст: для glueGoal (формула Дирихле L(1,χ_p) = −(π/(p√p))·Σχ(a)a, p ≡ 3 mod 4)
нужна ветвь знака τ(χ_p) = i·√p (теорема Гаусса 1801). В `gauss_sums_probe.lean` уже
доказаны: мост `tau_eq_quadraticGaussSum` (τ = G := Σ_a e^{2πia²/p}), (G1) |τ|² = p,
(G2) τ² = χ(−1)·p и τ² = −p при p % 4 = 3, и объявлены def-цели знака
(`signGoal`, `signGoal_oneModFour`, `signGoal_threeModFour`).

НАСТОЯЩИЙ ФАЙЛ — кирпич C3b «знак модулярным путём»: что удалось формализовать
(0 sorry/axiom/admit/unsafe, rc = 0) и честный отчёт о том, что осталось.

## Содержание
§1 #check-отчёт: инвентаризация mathlib по теме «знак гауссовых сумм» (именование и
   сигнатуры подтверждены компиляцией #check в этом файле); вывод: ЗНАК в mathlib НЕ
   формализован; есть все ингредиенты модулярного сведения.
§2 ДОКАЗАННЫЕ теоремы (все 0 sorry):
   * `chi_p_one_of_one_mod_four` — χ_p(−1) = 1 при p % 4 = 1 (дополнение к
     `AnalyticL.chi_p_neg_one`, симметричный случай);
   * `tau_star_general` — **ядро модулярного подхода**: conj(τ) = χ_p(−1)·τ для
     ЛЮБОГО нечётного простого p. Доказательство: `star_gaussSum_eq` +
     `chi_p_inv` (χ⁻¹ = χ, квадратичность) + `AddChar.inv_mulShift`
     (ψ⁻¹ = mulShift ψ (−1)) + `gaussSum_mulShift` (сдвиг ψ на −1 умножает
     гауссову сумму на χ(−1)). НИКАКОЙ тригонометрии: чистая ортогональность.
   * `tau_star_neg_of_mod_four` / `tau_star_self_of_one_mod_four` — частные случаи
     (χ(−1) = −1 / +1): при p ≡ 3 τ чисто мнимое (conj τ = −τ); при p ≡ 1 —
     вещественное (conj τ = τ);
   * `quadraticGaussSum_star_neg` / `_self` — те же утверждения для квадратичной
     суммы G (через мост);
   * `tau_re_zero_of_mod_four` — Re(τ) = 0 при p % 4 = 3;
   * `tau_eq_I_mul_im_of_mod_four` — τ = I·Im(τ) при p % 4 = 3;
   * `tau_im_sq_of_mod_four` — Im(τ)² = p (в ℝ): τ² = −p + чистая мнимость;
   * `signGoal_threeModFour_of_im_pos` — **сведение знака к ОДНОМУ неравенству**:
     p ≡ 3 ∧ Im(τ) > 0 ⟹ τ = i·√p (= `signGoal_threeModFour`). Вся теорема Гаусса
     о знаке для p ≡ 3 (mod 4) сведена к положительности Im(τ);
   * `tau_three` — **свидетель p = 3**: τ(3) = i·√3 (вычисление: мост, перечисление
     ZMod 3, точные значения cos(2π/3) = −1/2, sin(2π/3) = √3/2).
§3 def-ЦЕЛИ (Prop, типы проверены; доказательства — отдельная работа):
   `imPositiveGoal_threeModFour` (Im(τ) > 0), `imSinPositiveGoal` (эквивалентная
   тригонометрическая форма: 0 < Σ_a sin(2πa²/p)) + комментарии о циклотомическом
   (∏-произведения) пути.
§4 ЧЕСТНЫЙ ОТЧЁТ и оценка объёма: что нужно, чтобы закрыть Im(τ) > 0; сравнение
   путей (sin-суммы / произведения / θ-функция).

### Что означает «модулярный» результат §2 для знака
Классическая редукция Гаусса (p ≡ 3 mod 4): G² = −p (gauss_sq_of_mod_four) и
conj(G) = −G (ниже, `quadraticGaussSum_star_neg`) ⟹ G = i·x, x ∈ ℝ, x² = p ⟹
G = ±i√p. ЗНАК = «+» ровно тогда, когда x = Im(τ) > 0. Ниже доказано всё, кроме
`Im(τ) > 0`; этот последний шаг — тригонометрическое/циклотомическое неравенство
(см. §4), в mathlib отсутствует и требует ~2–4 дня Lean-работы (оценка в §4).
-/

noncomputable section

open scoped Real
open Complex Finset

namespace GaussSums

-- =====================================================================
-- §1. #CHECK-ОТЧЁТ: что ЕСТЬ в mathlib для знака (сигнатуры — из вывода #check)
-- =====================================================================

-- ---- (a) гауссовы суммы над конечными кольцами: квадрат, |τ|², сопряжение ----
#check gaussSum
#check gaussSum_sq
#check gaussSum_mul_gaussSum_eq_card
#check star_gaussSum_eq
#check gaussSum_mulShift          -- χ a * gaussSum χ (mulShift ψ a) = gaussSum χ ψ
#check gaussSum_mulShift_eq
-- Вывод: КВАДРАТ и МОДУЛЬ τ — в mathlib; ЗНАКА (τ = √p / i√p) НЕТ:
-- ни в NumberTheory/GaussSum.lean, ни в LegendreSymbol/*, ни в JacobiSum/*
-- (там только gaussSum_pow_eq_prod_jacobiSum — произведение сумм Якоби, что даёт
-- τ^n для нечётных порядков характеров, но НЕ выделяет корень для квадратичного χ).

-- ---- (b) аддитивные характеры: инверсия = сдвиг на −1 ----
#check AddChar.inv_mulShift      -- ψ⁻¹ = ψ.mulShift (-1)
#check AddChar.inv_apply         -- ψ⁻¹ a = ψ (-a)
#check AddChar.mulShift_apply    -- (ψ.mulShift r) x = ψ (r * x)
#check AddChar.map_neg_eq_inv    -- ψ (-a) = (ψ a)⁻¹
-- Ключ модулярного сопряжения: conj(τ) = Σ χ(a)·conj(ψ(a)) = Σ χ(a)·ψ(−a) —
-- выражается через готовые леммы, см. доказательство `tau_star_general`.

-- ---- (c) χ_p = (·/p) (analytic_L.lean): квадратичность, самосопряжённость ----
#check AnalyticL.chi_p
#check AnalyticL.chi_p_apply      -- χ_p(a) = ↑(quadraticChar (ZMod p) a)
#check AnalyticL.chi_p_isQuadratic
#check AnalyticL.chi_p_inv        -- (χ_p)⁻¹ = χ_p
#check AnalyticL.chi_p_neg_one    -- p % 4 = 3 ⟹ χ_p(−1) = −1
-- (недостающая половина χ_p(−1) = 1 при p % 4 = 1 доказана ниже:
-- `chi_p_one_of_one_mod_four`; ингредиенты mathlib: `quadraticChar_neg_one`,
-- `ZMod.χ₄_nat_one_mod_four`)

-- ---- (d) тригонометрия (точные значения; нужны для свидетеля p = 3) ----
#check Real.cos_pi_div_three     -- cos (π/3) = 1/2
#check Real.sin_pi_div_three     -- sin (π/3) = √3/2
#check Real.cos_pi_sub
#check Real.sin_pi_sub
#check Complex.exp_mul_I         -- exp (x * I) = cos x + sin x * I
#check Complex.ofReal_cos
#check Complex.ofReal_sin
#check Complex.I_mul_I           -- I * I = -1
-- Точных значений для cos(2π/5), sin(2π/7) и т.п. в mathlib НЕТ (проверено поиском
-- по Trigonometric/): свидетели p ≥ 5 потребовали бы новых тригонометрических
-- лемм — см. §4.

-- ---- (e) ZMod: val-представители, перечисление малых колец ----
#check ZMod.natCast_zmod_val     -- (a.val : ZMod n) = a
#check ZMod.val_lt
#check ZMod.natCast_self
#check Fin.sum_univ_three
-- ZMod 3 = Fin 3 (Defs.lean: ZMod (n+1) = Fin (n+1)) ⟹ суммы по ZMod 3
-- сводятся к `Fin.sum_univ_three`; равенства в ZMod 3 решаются `decide`.

-- =====================================================================
-- §2. ДОКАЗАННЫЕ ТЕОРЕМЫ (0 sorry/axiom/admit/unsafe)
-- =====================================================================

/-- χ_p(−1) = 1 при p ≡ 1 (mod 4) — дополнение к `AnalyticL.chi_p_neg_one`
(p ≡ 3 ⟹ −1). Доказательство симметрично: (−1/p) = χ₄(p) (`quadraticChar_neg_one`),
а χ₄(p) = 1 при p % 4 = 1 (`ZMod.χ₄_nat_one_mod_four`). -/
lemma chi_p_one_of_one_mod_four (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) :
    AnalyticL.chi_p p (-1 : ZMod p) = (1 : ℂ) := by
  rw [AnalyticL.chi_p_apply]
  have hp2 : p ≠ 2 := by
    intro hp2
    subst p
    norm_num at hp
  have hrc : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n p]
    exact hp2
  have hqc := quadraticChar_neg_one (F := ZMod p) hrc
  rw [ZMod.card p] at hqc
  rw [hqc, ZMod.χ₄_nat_one_mod_four hp]
  norm_num

/-- **Ядро модулярного сведения знака**: star(τ) = conj(τ) = χ_p(−1)·τ для любого
нечётного простого p (здесь p — любое простое; при p = 2 утверждение тоже верно,
но не нужно). Доказательство (вся ортогональность уже в mathlib):
1) `star_gaussSum_eq`: conj(τ) = gaussSum χ⁻¹ ψ⁻¹;
2) `AnalyticL.chi_p_inv`: χ⁻¹ = χ (χ квадратичен);
3) `AddChar.inv_mulShift`: ψ⁻¹ = mulShift ψ (−1), т.е. conj(τ) = gaussSum χ (ψ·(−1));
4) `gaussSum_mulShift` c a = −1: χ(−1)·conj(τ) = τ; умножение на χ(−1)
   (χ(−1)² = 1) даёт conj(τ) = χ(−1)·τ.

Следствия: p ≡ 3 (mod 4) ⟹ conj(τ) = −τ (τ чисто мнимое); p ≡ 1 (mod 4) ⟹
conj(τ) = τ (τ вещественное). Это ровно «половина» теоремы Гаусса о знаке:
остаётся выбрать ±√p / ±i√p (см. `signGoal_threeModFour_of_im_pos`). -/
theorem tau_star_general (p : ℕ) [Fact p.Prime] :
    star (tau p) = (AnalyticL.chi_p p (-1 : ZMod p)) * tau p := by
  classical
  unfold tau
  let χ := AnalyticL.chi_p p
  let ψ : AddChar (ZMod p) ℂ := ZMod.stdAddChar (N := p)
  have hψ : ψ⁻¹ = ψ.mulShift (-1) := AddChar.inv_mulShift ψ
  let u : (ZMod p)ˣ := ⟨-1, -1, by ring, by ring⟩
  have hm := gaussSum_mulShift (R := ZMod p) (R' := ℂ) (χ := χ) (ψ := ψ) u
  have hm1 : χ (-1 : ZMod p) * gaussSum χ (ψ.mulShift (-1)) = gaussSum χ ψ := by
    simpa [u] using hm
  have hsq : χ (-1 : ZMod p) * χ (-1 : ZMod p) = 1 := by
    rw [← map_mul χ (-1 : ZMod p) (-1 : ZMod p)]
    have h : (-1 : ZMod p) * (-1 : ZMod p) = 1 := by ring
    rw [h]
    exact map_one χ
  calc
    star (gaussSum χ ψ) = gaussSum χ⁻¹ ψ⁻¹ := by rw [star_gaussSum_eq]
    _ = gaussSum χ ψ⁻¹ := by rw [AnalyticL.chi_p_inv p]
    _ = gaussSum χ (ψ.mulShift (-1)) := by rw [hψ]
    _ = χ (-1 : ZMod p) * gaussSum χ ψ := by
      calc
        gaussSum χ (ψ.mulShift (-1)) = (χ (-1 : ZMod p) * χ (-1 : ZMod p)) *
            gaussSum χ (ψ.mulShift (-1)) := by
              rw [hsq]
              simp
        _ = χ (-1 : ZMod p) * (χ (-1 : ZMod p) * gaussSum χ (ψ.mulShift (-1))) := by ring
        _ = χ (-1 : ZMod p) * gaussSum χ ψ := by rw [hm1]

/-- **p ≡ 3 (mod 4): τ чисто мнимое** — conj(τ) = −τ. (Вместе с τ² = −p это даёт
τ = ±i√p; знак — `signGoal_threeModFour_of_im_pos`.) -/
theorem tau_star_neg_of_mod_four (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) :
    star (tau p) = -tau p := by
  rw [tau_star_general p, AnalyticL.chi_p_neg_one p hp]
  simp

/-- **p ≡ 1 (mod 4): τ вещественное** — conj(τ) = τ. (Вместе с τ² = p это даёт
τ = ±√p.) -/
theorem tau_star_self_of_one_mod_four (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) :
    star (tau p) = tau p := by
  rw [tau_star_general p, chi_p_one_of_one_mod_four p hp]
  simp

/-- Версия `tau_star_general` для квадратичной суммы G = Σ_a e^{2πia²/p} = τ
(через мост `tau_eq_quadraticGaussSum`): conj(G) = χ_p(−1)·G. -/
theorem quadraticGaussSum_star_general (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    star (quadraticGaussSum p) = (AnalyticL.chi_p p (-1 : ZMod p)) * quadraticGaussSum p := by
  calc
    star (quadraticGaussSum p) = star (tau p) := by
      rw [tau_eq_quadraticGaussSum p hp2]
    _ = (AnalyticL.chi_p p (-1 : ZMod p)) * tau p := tau_star_general p
    _ = (AnalyticL.chi_p p (-1 : ZMod p)) * quadraticGaussSum p := by
      rw [tau_eq_quadraticGaussSum p hp2]

/-- p ≡ 3 (mod 4): conj(G) = −G (G чисто мнимое). -/
theorem quadraticGaussSum_star_neg (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) :
    star (quadraticGaussSum p) = -quadraticGaussSum p := by
  have hp2 : p ≠ 2 := by
    intro hp2
    subst p
    norm_num at hp
  rw [quadraticGaussSum_star_general p hp2, AnalyticL.chi_p_neg_one p hp]
  simp

/-- p ≡ 1 (mod 4): conj(G) = G (G вещественное). -/
theorem quadraticGaussSum_star_self (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) :
    star (quadraticGaussSum p) = quadraticGaussSum p := by
  have hp2 : p ≠ 2 := by
    intro hp2
    subst p
    norm_num at hp
  rw [quadraticGaussSum_star_general p hp2, chi_p_one_of_one_mod_four p hp]
  simp

/-- p ≡ 3 (mod 4): Re(τ) = 0 (из conj(τ) = −τ: Re сохраняется сопряжением,
так что x = −x). -/
theorem tau_re_zero_of_mod_four (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) :
    (tau p).re = 0 := by
  have hc : (starRingEnd ℂ) (tau p) = -(tau p) := by
    rw [starRingEnd_apply]
    exact tau_star_neg_of_mod_four p hp
  have hre := congrArg Complex.re hc
  rw [Complex.conj_re, Complex.neg_re] at hre
  linarith

/-- Общий факт ℂ: если Re(z) = 0, то z = I·Im(z). -/
lemma complex_eq_I_mul_im {z : ℂ} (h : z.re = 0) : z = Complex.I * (z.im : ℂ) := by
  rw [← Complex.re_add_im z]
  simp [h]
  ring

/-- p ≡ 3 (mod 4): τ = I·Im(τ), где Im(τ) ∈ ℝ. -/
theorem tau_eq_I_mul_im_of_mod_four (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) :
    tau p = Complex.I * ((tau p).im : ℂ) :=
  complex_eq_I_mul_im (tau_re_zero_of_mod_four p hp)

/-- p ≡ 3 (mod 4): Im(τ)² = p в ℝ (из τ² = −p и τ = I·Im(τ): (I·x)² = −x²). -/
theorem tau_im_sq_of_mod_four (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) :
    (tau p).im ^ 2 = (p : ℝ) := by
  have hsq2 : (tau p) ^ 2 = -(p : ℂ) := gauss_sq_of_mod_four p hp
  have hz : tau p = Complex.I * ((tau p).im : ℂ) := tau_eq_I_mul_im_of_mod_four p hp
  have hmul : (Complex.I * ((tau p).im : ℂ)) ^ 2 = -(((tau p).im : ℂ) ^ 2) := by
    rw [mul_pow, pow_two, Complex.I_mul_I]
    simp
  have hx2 : ((tau p).im : ℂ) ^ 2 = (p : ℂ) := by
    rw [hz] at hsq2
    rw [hmul] at hsq2
    exact neg_inj.mp hsq2
  have hx2r : (tau p).im ^ 2 = (p : ℝ) := by
    exact_mod_cast hx2
  exact hx2r

/-- **СВЕДЕНИЕ ЗНАКА К ОДНОМУ НЕРАВЕНСТВУ**: для p ≡ 3 (mod 4) теорема Гаусса
τ = i·√p равносильна положительности Im(τ) > 0. Действительно:
Im(τ) = x ∈ ℝ, x² = p (выше), x > 0 ⟹ x = √p (корень ℝ единствен среди
неотрицательных), а τ = I·x. -/
theorem signGoal_threeModFour_of_im_pos (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3)
    (hpos : 0 < (tau p).im) : signGoal_threeModFour p hp := by
  have hx2 : (tau p).im ^ 2 = (p : ℝ) := tau_im_sq_of_mod_four p hp
  have hsqrt : (Real.sqrt (p : ℝ)) ^ 2 = (p : ℝ) := by
    exact Real.sq_sqrt (by positivity : 0 ≤ (p : ℝ))
  have hcases : (tau p).im = Real.sqrt (p : ℝ) ∨ (tau p).im = -Real.sqrt (p : ℝ) := by
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp (hx2.trans hsqrt.symm))
  rcases hcases with h | h
  · rw [signGoal_threeModFour]
    rw [tau_eq_I_mul_im_of_mod_four p hp, h]
  · exfalso
    have hle : -Real.sqrt (p : ℝ) ≤ 0 := by linarith [Real.sqrt_nonneg (p : ℝ)]
    linarith

-- ---------------------------------------------------------------------
-- Свидетель p = 3: τ(3) = i·√3 (полное вычисление, 0 sorry)
-- ---------------------------------------------------------------------

/-- cos(2π/3) = −1/2: из cos(π − x) = −cos(x) и cos(π/3) = 1/2. -/
private lemma real_cos_two_pi_div_three : Real.cos ((2 : ℝ) * π / 3) = -(1 / 2) := by
  rw [show (2 : ℝ) * π / 3 = π - π / 3 by ring_nf]
  rw [Real.cos_pi_sub, Real.cos_pi_div_three]

/-- sin(2π/3) = √3/2: из sin(π − x) = sin(x) и sin(π/3) = √3/2. -/
private lemma real_sin_two_pi_div_three : Real.sin ((2 : ℝ) * π / 3) = Real.sqrt 3 / 2 := by
  rw [show (2 : ℝ) * π / 3 = π - π / 3 by ring_nf]
  rw [Real.sin_pi_sub, Real.sin_pi_div_three]

/-- 1 + 2·e^{2πi/3} = i·√3 — вычисление ζ₃ = −1/2 + i√3/2 через точные значения
cos/sin (exp (θ·I) = cos θ + I·sin θ — `Complex.exp_mul_I`). -/
private lemma exp_two_pi_I_div_three_linear : 1 + 2 * Complex.exp ((2 * π * Complex.I) / 3) =
    Complex.I * (Real.sqrt 3 : ℂ) := by
  have harg : (2 * π * Complex.I / 3) = (((2 : ℝ) * π / 3 : ℝ) : ℂ) * Complex.I := by
    norm_num [Complex.ofReal_div, Complex.ofReal_mul]
    ring
  rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    real_cos_two_pi_div_three, real_sin_two_pi_div_three]
  norm_num [Complex.ofReal_div]
  ring_nf

/-- Сумма по ZMod 3 = сумма значений в 0, 1, 2 (ZMod 3 = Fin 3, `Fin.sum_univ_three`). -/
lemma sum_zmod_three (f : ZMod 3 → ℂ) : (∑ a : ZMod 3, f a) = f 0 + f 1 + f 2 := by
  change (∑ a : Fin 3, f a) = f 0 + f 1 + f 2
  exact Fin.sum_univ_three f

/-- **Свидетель знака: τ(3) = i·√3** — знак-теорема Гаусса для p = 3 в полной
форме `signGoal_threeModFour` (и, следовательно, `tau_three` = `signGoal` при p = 3).
Доказательство: мост τ = G (`tau_eq_quadraticGaussSum`); G(3) = Σ_{a mod 3} e^{2πia²/3}
= 1 + 2·e^{2πi/3} (квадраты 0,1,1 по модулю 3); e^{2πi/3} = −1/2 + i√3/2 (точные
значения cos/sin); итого 1 + 2ζ₃ = i√3. -/
theorem tau_three : tau 3 = Complex.I * (Real.sqrt 3 : ℂ) := by
  have hbridge := tau_eq_quadraticGaussSum (p := 3) (by norm_num : (3 : ℕ) ≠ 2)
  rw [hbridge]
  unfold quadraticGaussSum
  have hsum : (∑ a : ZMod 3, ZMod.stdAddChar (N := 3) (a ^ 2)) =
      1 + 2 * ZMod.stdAddChar (N := 3) (1 : ZMod 3) := by
    classical
    let F : ZMod 3 → ℂ := fun a => ZMod.stdAddChar (N := 3) (a ^ 2)
    have h2 : (2 : ZMod 3) ^ 2 = 1 := by decide
    have hgen : (∑ a : ZMod 3, F a) = F 0 + F 1 + F 2 := sum_zmod_three F
    rw [hgen]
    dsimp [F]
    simp [h2, AddChar.map_zero_eq_one, two_mul]
    ring
  rw [hsum]
  have hψ : ZMod.stdAddChar (N := 3) (1 : ZMod 3) = Complex.exp ((2 * π * Complex.I) / 3) := by
    have h1 : (1 : ZMod 3) = ((1 : ℤ) : ZMod 3) := by decide
    rw [h1, ZMod.stdAddChar_coe (N := 3) (j := (1 : ℤ))]
    ring
  rw [hψ]
  exact exp_two_pi_I_div_three_linear

/-- Следствие: `signGoal_threeModFour 3` (Prop-цель из gauss_sums_probe) доказана. -/
theorem signGoal_threeModFour_three : signGoal_threeModFour 3 (by norm_num : 3 % 4 = 3) := by
  rw [signGoal_threeModFour]
  exact tau_three

-- =====================================================================
-- §3. def-ЦЕЛИ: модулярная переформулировка знака (Prop; типы проверены)
-- =====================================================================

/-- Открытый шаг знака для p ≡ 3 (mod 4) в терминах τ: Im(τ) > 0. По
`signGoal_threeModFour_of_im_pos` этот шаг + уже доказанные теоремы ⟹
`signGoal_threeModFour` (τ = i√p). -/
def imPositiveGoal_threeModFour (p : ℕ) [Fact p.Prime] (_hp : p % 4 = 3) : Prop :=
  0 < (tau p).im

/-- Тригонометрическая форма Im(τ): Im(τ) = Σ_{a mod p} sin(2π·a²/p) (a² —
квадрат представителя a.val; sin-сумма вещественна). Утверждение-цель —
эквивалент `imPositiveGoal_threeModFour` в виде суммы синусов (классическая
формулировка знака Гаусса: «сумма синусов положительна»). -/
def imSinPositiveGoal_threeModFour (p : ℕ) [Fact p.Prime] (_hp : p % 4 = 3) : Prop :=
  0 < ∑ a : ZMod p, Real.sin (2 * Real.pi * ((a ^ 2).val : ℝ) / (p : ℝ))

/-- Согласующее утверждение (НЕ доказано; см. §4): Im(τ) = sin-сумма.
Доказательство — разложением ψ(a) = exp(2πi·a.val/p) = cos + i·sin по
`stdAddChar_exp`/`Complex.exp_mul_I` и взятием мнимой части суммы. -/
def imSinEqGoal (p : ℕ) [Fact p.Prime] (_hp : p % 4 = 3) : Prop :=
  (tau p).im = ∑ a : ZMod p, Real.sin (2 * Real.pi * ((a ^ 2).val : ℝ) / (p : ℝ))

/-- Второй шаг знака (для p ≡ 1 mod 4, симметричный): Re(G) > 0 ⟹ G = √p.
Не является целью C3b (нужна ветвь p ≡ 3), приведён для полноты картины. -/
def rePositiveGoal_oneModFour (p : ℕ) [Fact p.Prime] (_hp : p % 4 = 1) : Prop :=
  0 < (tau p).re

-- =====================================================================
-- §4. ЧЕСТНЫЙ ОТЧЁТ: что сделано, что осталось, оценка объёма
-- =====================================================================

/-!
## Итог по кирпичу C3b

### Доказано здесь (rc = 0, 0 sorry/axiom/admit/unsafe; файл импортирует только
`gauss_sums_probe` + Mathlib):
1. **Модулярная половина знака** — `tau_star_general`: conj(τ) = χ_p(−1)·τ
   (чистая ортогональность поверх `star_gaussSum_eq` + `chi_p_inv` +
   `AddChar.inv_mulShift` + `gaussSum_mulShift`). Частные случаи:
   * p ≡ 3 (mod 4): conj(τ) = −τ — τ чисто мнимое (`tau_star_neg_of_mod_four`,
     `tau_re_zero_of_mod_four`, `tau_eq_I_mul_im_of_mod_four`);
   * p ≡ 1 (mod 4): conj(τ) = τ — τ вещественное (`tau_star_self_of_one_mod_four`;
     требует нового χ_p(−1) = 1: `chi_p_one_of_one_mod_four`);
   * то же для квадратичной суммы G (`quadraticGaussSum_star_neg/_self`).
2. **Сведение знака к одному неравенству** — `signGoal_threeModFour_of_im_pos`:
   p ≡ 3 ∧ Im(τ) > 0 ⟹ `signGoal_threeModFour` (τ = i√p). Использовано:
   Im(τ)² = p (`tau_im_sq_of_mod_four`: из τ² = −p и чистой мнимости) +
   единственность неотрицательного корня в ℝ.
3. **Свидетель p = 3** — `tau_three`: τ(3) = i·√3 — ПОЛНОЕ доказательство
   (мост + перечисление ZMod 3 + точные значения cos(2π/3), sin(2π/3));
   `signGoal_threeModFour_three` — def-цель из gauss_sums_probe закрыта для p = 3.

### Чего НЕТ в mathlib (проверено #check-ами и поиском по источникам):
* знака гауссовых сумм (ни в NumberTheory/GaussSum.lean, ни в LegendreSymbol/*,
  ни JacobiSum/*: там `gaussSum_pow_eq_prod_jacobiSum` — произведение сумм Якоби,
  не выделяющее корень для квадратичного χ);
* точных значений cos(2π/5), sin(2π/7), … (есть только π/3, π/6, π/4, π/8, π/16:
  `cos_pi_div_three` и окрестности) — поэтому численные свидетели p ≥ 5 требуют
  новых тригонометрических лемм;
* циклотомических сумм/произведений типа ∏_{b ∈ NQR}(ζ^b − ζ^{−b}) в ℂ.

### Что осталось для полного знака (p ≡ 3): ОДНО неравенство Im(τ) > 0.
Классические пути (оценки — Lean-работа поверх текущего файла):
  (i) Тригонометрический: Im(τ) = Σ_a sin(2πa²/p) (цель `imSinPositiveGoal`);
      группировка по парам {a, p−a} и классам QR/NQR даёт
      Im(τ)/2 = Σ_{b=1}^{(p−1)/2} χ(b)·sin(2πb/p) — знакопеременная сумма,
      знак не виден; нужно нетривиальное неравенство (оценка 2–4 дня).
  (ii) Циклотомический (Гаусс/Эйзенштейн): ζ = e^{2πi/p}, p ≡ 3 (mod 4):
      Im(τ) = Im ∏-представлений через (ζ^b − ζ^{−b}) = 2i·sin(2πb/p)
      (каждый сомножитель — положительная мнимая полупрямая i·ℝ_{>0});
      произведение ∏_{b ∈ S}(ζ^b − ζ^{−b}) по подходящему S ⊆ {1..(p−1)/2}
      имеет Im = ±√p; знак произведения считается комбинаторно (число NQR в S
      и т.п.). В mathlib нет ∏-инфраструктуры над корнями из единицы в ℂ
      (есть `X_pow_sub_one_eq_prod`-стиль в RingTheory/Polynomial/Cyclotomic для
      многочленов, но не для произведений значений exp) — оценка 3–6 дней.
  (iii) θ-аналитический (путь C3a): Im(τ) = значение θ-ряда в 1/p — в mathlib
      частично есть (ModularForms/DedekindEta, JacobiTheta?); оценка аналогична.
Вывод: для C3b-цели остался один нетривиальный, но ЧЁТКО очерченный шаг
(положительность знакопеременной sin-суммы / знак циклотомического произведения);
всё «алгебраическое» вокруг знака (квадрат, модуль, чистая мнимость/вещественность,
сведение к Im(τ) > 0, свидетель p = 3) доказано в этом файле.

## Оценка оставшегося объёма (честно)
* imSinEqGoal (Im τ = sin-сумма, разложение exp = cos + i sin через
  `stdAddChar_exp`/`Complex.exp_mul_I`, Re/Im суммы): ~0.5–1 день.
* Im(τ) > 0: 2–4 дня по пути (i), 3–6 дней по (ii)/(iii) — это и есть
  «знак-теорема» в её трудной части.
-/

end GaussSums

end
