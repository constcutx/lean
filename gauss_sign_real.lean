import gauss_sums_probe
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.Order
import Mathlib.Tactic

/-!
# gauss_sign_real.lean — ЗНАК гауссовой суммы: ВЕЩЕСТВЕННОСТЬ при p ≡ 1 (mod 4)
(namespace `GaussSignReal`; C3c; mathlib @5aedf732; 0 sorry/axiom/admit/unsafe)

Задача (знак-теорема Гаусса 1801): для p ≡ 1 (mod 4) квадратичная гауссова сумма
G(p) = Σ_{a mod p} e^{2πi·a²/p} = `GaussSums.quadraticGaussSum p` вещественна и
положительна, так что G(p) = √p (а не −√p).

Что ДОКАЗАНО в этом файле (0 sorry/axiom/admit/unsafe, rc = 0):

  (1) `exists_sq_eq_neg_one_of_mod_four` — при p % 4 = 1 существует b : ZMod p с
      b² = −1 (через `ZMod.exists_sq_eq_neg_one_iff`: −1 квадрат ⟺ p % 4 ≠ 3).
  (2) `stdAddChar_star` — star(ψ(a)) = ψ(−a) для стандартного аддитивного характера
      (следствие `AddChar.map_neg_eq_conj`: на единичной окружности сопряжение =
      обратный элемент).
  (3) `quadraticGaussSum_star_of_mod_four` — **ВЕЩЕСТВЕННОСТЬ**: p % 4 = 1 ⟹
      star G(p) = G(p). Механика: star(Σ_a ψ(a²)) = Σ_a ψ(−a²) = Σ_a ψ((ba)²),
      где b² = −1; замена a ↦ b·a (биекция, b ≠ 0) возвращает исходную сумму.
  (4) `chi_p_neg_one_of_one_mod_four` — при p % 4 = 1 значение Лежандра χ_p(−1) = 1
      (копия доказательства `AnalyticL.chi_p_neg_one` для случая 1 mod 4).
  (5) `quadraticGaussSum_sq_of_mod_four_one` — p % 4 = 1 ⟹ **G(p)² = p**
      (мост `tau_eq_quadraticGaussSum` + `gauss_sq` + χ_p(−1) = 1).
  (6) `complex_sq_eq_of_star` — вещественный z : ℂ с z² = p равен ±(√p : ℂ)
      (общая лемма в ℂ/ℝ, через `Complex.conj_eq_iff_re` и `sq_eq_sq_iff_eq_or_eq_neg`).
  (7) `gauss_eq_sqrt_or_neg_sqrt` — итог (1)+(3)+(5)+(6): G(p) = √p ∨ G(p) = −√p
      при p ≡ 1 (mod 4). Позитивность (отбрасывание «−») — def-цели ниже.

## Честная оценка оставшегося (ПОЛОЖИТЕЛЬНОСТЬ A > 0, общий случай)
A = Re G = 1 + 2·Σ_{b ∈ QR\{0}} cos(2πb/p). Из (7) A = ±√p; надо A > 0.
Классические пути в Lean:
  * элемент. (4г) пары {b, p−b}: при p ≡ 1 (mod 4) оба b, p−b ∈ QR (так как
    −1 ∈ QR), cos(2π(p−b)/p) = cos(2π − 2πb/p) = cos(2πb/p)
    (`Real.cos_two_pi_sub`), так что A = 1 + 4·Σ_{0<b<p/2, b∈QR} cos(2πb/p) —
    всё ещё знакопеременный ряд, знак не виден.
  * точный счёт требует квадратичной взаимности-произведений cos (Girstmair-стиль)
    или аналитики (тета-ряды/Г-функции): в mathlib НЕ формализовано; оценка
    полной формализации положительности A для всех p ≡ 1 (mod 4) — отдельная
    работа ~2–5 дней.
  * СВИДЕТЕЛИ конкретных p достижимы перебором точных значений cos
    (`Real.cos_pi_div_five` даёт cos(π/5) = (1+√5)/4, откуда cos(2π/5) = (√5−1)/4):
    для p = 5: QR = {1, 4}, A = 1 + 2cos(2π/5) + 2cos(8π/5) = 1 + 4cos(2π/5) = √5.
    Ниже доказаны подготовительные леммы `stdAddChar_natCast`/`complex_arg_cast`/
    `stdAddChar_re_val` (явная Re-формула Re ψ(a) = cos(2π·a.val/p)) и def-цель
    `witnessGoal_p5` с точным планом оставшихся строк.
-/

noncomputable section

open scoped Real
open Complex Finset

namespace GaussSignReal

-- =====================================================================
-- §1. СУЩЕСТВОВАНИЕ КОРНЯ ИЗ −1 при p ≡ 1 (mod 4)
-- =====================================================================

/-- p % 4 = 1 ⟹ ∃ b : ZMod p, b² = −1. Доказательство: `ZMod.exists_sq_eq_neg_one_iff`
(−1 — квадрат в ZMod p ⟺ p % 4 ≠ 3) + `isSquare_iff_exists_sq`-структура IsSquare. -/
lemma exists_sq_eq_neg_one_of_mod_four {p : ℕ} [Fact p.Prime] (hp : p % 4 = 1) :
    ∃ b : ZMod p, b ^ 2 = (-1 : ZMod p) := by
  have his : IsSquare (-1 : ZMod p) :=
    (ZMod.exists_sq_eq_neg_one_iff (p := p)).2 (by omega)
  rcases his with ⟨b, hb⟩
  exact ⟨b, by simpa [pow_two] using hb.symm⟩

-- =====================================================================
-- §2. СОПРЯЖЕНИЕ АДДИТИВНОГО ХАРАКТЕРА: star(ψ a) = ψ (−a)
-- =====================================================================

/-- Сопряжение значения стандартного аддитивного характера ZMod p → ℂ:
star(ψ(a)) = ψ(−a). На единичной окружности star z = z⁻¹, а ψ(−a) = (ψ a)⁻¹
(`AddChar.map_neg_eq_inv`); готовый результат mathlib — `AddChar.map_neg_eq_conj`. -/
lemma stdAddChar_star (p : ℕ) [Fact p.Prime] (a : ZMod p) :
    star (ZMod.stdAddChar (N := p) a) = ZMod.stdAddChar (N := p) (-a) := by
  have h := AddChar.map_neg_eq_conj (K := ℂ) (G := ZMod p) (ψ := ZMod.stdAddChar (N := p)) a
  simpa using h.symm

/-- (1 : ZMod p) ≠ 0 для простого p (p ∣ 1 невозможно). -/
lemma one_ne_zero_zmod {p : ℕ} [Fact p.Prime] : (1 : ZMod p) ≠ 0 := by
  intro h
  simp at h

/-- (−1 : ZMod p) ≠ 0 для простого p. -/
lemma neg_one_ne_zero_zmod {p : ℕ} [Fact p.Prime] : (-1 : ZMod p) ≠ 0 := by
  intro h
  simp at h

-- =====================================================================
-- §3. ВЕЩЕСТВЕННОСТЬ G(p) при p ≡ 1 (mod 4): star G = G
-- =====================================================================

/-- **Вещественность квадратичной гауссовой суммы при p ≡ 1 (mod 4)**:
star G(p) = G(p), т.е. G(p) — вещественное комплексное число.
Доказательство: (а) star(Σ ψ(a²)) = Σ star(ψ(a²)) (сопряжение — кольцевой гомоморфизм
`starRingEnd`); (б) star(ψ(a²)) = ψ(−a²) (`stdAddChar_star`); (в) при b² = −1 имеем
−(a²) = (b·a)²; (г) замена a ↦ b·a биективна (b ≠ 0), сумма не меняется. -/
lemma quadraticGaussSum_star_of_mod_four {p : ℕ} [Fact p.Prime] (hp : p % 4 = 1) :
    star (GaussSums.quadraticGaussSum p) = GaussSums.quadraticGaussSum p := by
  obtain ⟨b, hb⟩ := exists_sq_eq_neg_one_of_mod_four (p := p) hp
  have hb0 : b ≠ 0 := by
    intro hb0
    rw [hb0, zero_pow (by norm_num : 2 ≠ 0)] at hb
    exact neg_one_ne_zero_zmod hb.symm
  unfold GaussSums.quadraticGaussSum
  calc
    star (∑ a : ZMod p, ZMod.stdAddChar (N := p) (a ^ 2))
        = ∑ a : ZMod p, star (ZMod.stdAddChar (N := p) (a ^ 2)) := by
            change (starRingEnd ℂ) (∑ a : ZMod p, ZMod.stdAddChar (N := p) (a ^ 2)) =
              ∑ a : ZMod p, star (ZMod.stdAddChar (N := p) (a ^ 2))
            rw [map_sum]
            simp
    _ = ∑ a : ZMod p, ZMod.stdAddChar (N := p) (-(a ^ 2)) := by
            apply Finset.sum_congr rfl
            intro a ha
            rw [stdAddChar_star]
    _ = ∑ a : ZMod p, ZMod.stdAddChar (N := p) ((b * a) ^ 2) := by
            apply Finset.sum_congr rfl
            intro a ha
            congr 1
            calc
              -(a ^ 2) = (-1 : ZMod p) * a ^ 2 := by ring
              _ = b ^ 2 * a ^ 2 := by rw [hb]
              _ = (b * a) ^ 2 := by ring
    _ = ∑ c : ZMod p, ZMod.stdAddChar (N := p) (c ^ 2) := by
            have hbij : Function.Bijective (fun a : ZMod p => b * a) :=
              mulLeft_bijective₀ b hb0
            exact Fintype.sum_bijective (e := fun a : ZMod p => b * a) (he := hbij)
              (f := fun a : ZMod p => ZMod.stdAddChar (N := p) ((b * a) ^ 2))
              (g := fun c : ZMod p => ZMod.stdAddChar (N := p) (c ^ 2)) (fun a => rfl)

-- =====================================================================
-- §4. G(p)² = p при p ≡ 1 (mod 4)  (через мост τ = G и gauss_sq)
-- =====================================================================

/-- χ_p(−1) = 1 при p % 4 = 1: (−1/p) = χ₄(p) = 1 (копия доказательства
`AnalyticL.chi_p_neg_one` для случая 1 mod 4; используется `χ₄_nat_one_mod_four`). -/
lemma chi_p_neg_one_of_one_mod_four (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) :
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

/-- **G(p)² = p при p ≡ 1 (mod 4)**: мост τ(χ_p) = G(p) (`tau_eq_quadraticGaussSum`),
`gauss_sq`: τ² = χ_p(−1)·p, и χ_p(−1) = 1 (`chi_p_neg_one_of_one_mod_four`). -/
lemma quadraticGaussSum_sq_of_mod_four_one (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) :
    GaussSums.quadraticGaussSum p ^ 2 = (p : ℂ) := by
  have hp2 : p ≠ 2 := by
    intro hp2
    subst p
    norm_num at hp
  rw [← GaussSums.tau_eq_quadraticGaussSum p hp2]
  rw [GaussSums.gauss_sq p hp2]
  rw [chi_p_neg_one_of_one_mod_four p hp]
  simp

-- =====================================================================
-- §5. ВЕЩЕСТВЕННЫЙ z С z² = p РАВЕН ±√p
-- =====================================================================

/-- Вещественный (star z = z) z : ℂ с z² = p (p > 0) равен ±(√p : ℂ).
Шаги: star z = z ⟹ z = (z.re : ℂ) (`Complex.conj_eq_iff_re`); z.re² = p
(перенос из ℂ в ℝ); z.re = ±√p по `sq_eq_sq_iff_eq_or_eq_neg` + `Real.sq_sqrt`. -/
lemma complex_eq_ofReal_sq_of_star {p : ℕ} (z : ℂ) (hz : star z = z)
    (hz2 : z ^ 2 = (p : ℂ)) :
    z = (Real.sqrt (p : ℝ) : ℂ) ∨ z = -((Real.sqrt (p : ℝ) : ℂ)) := by
  have hz' : (starRingEnd ℂ) z = z := by simpa using hz
  have hzre : z = ((z.re : ℝ) : ℂ) := (Complex.conj_eq_iff_re.mp hz').symm
  let r : ℝ := z.re
  have hz2r : (((z.re : ℝ) : ℂ) ^ 2) = (p : ℂ) := by
    rw [hzre] at hz2
    exact hz2
  have hr : r ^ 2 = (p : ℝ) := by
    have hz2' : ((r : ℂ) ^ 2) = (p : ℂ) := by simpa [r] using hz2r
    have : ((r ^ 2 : ℝ) : ℂ) = (p : ℂ) := by simpa using hz2'
    exact_mod_cast this
  have hp2 : 0 ≤ (p : ℝ) := by exact_mod_cast Nat.zero_le p
  have hsq : (Real.sqrt (p : ℝ)) ^ 2 = (p : ℝ) := Real.sq_sqrt hp2
  rcases (sq_eq_sq_iff_eq_or_eq_neg.mp (by
    calc
      r ^ 2 = (p : ℝ) := hr
      _ = (Real.sqrt (p : ℝ)) ^ 2 := hsq.symm)) with hrpos | hrneg
  · left
    rw [hzre]
    simpa [r] using hrpos
  · right
    rw [hzre]
    rw [congrArg (fun x : ℝ => (x : ℂ))
      (show z.re = -(Real.sqrt (p : ℝ)) by simpa [r] using hrneg)]
    rw [Complex.ofReal_neg]

-- =====================================================================
-- §6. ИТОГ: G(p) = √p ∨ G(p) = −√p при p ≡ 1 (mod 4)
-- =====================================================================

/-- **Двузначность знака**: из вещественности (§3) и G² = p (§4):
G(p) = √p ∨ G(p) = −√p для p ≡ 1 (mod 4), p простое (p ≠ 0 автоматически).
Осталось отбросить «−√p» — это ровно положительность A = Re G (см. def-цели §8). -/
lemma gauss_eq_sqrt_or_neg_sqrt {p : ℕ} [Fact p.Prime] (hp : p % 4 = 1) :
    GaussSums.quadraticGaussSum p = (Real.sqrt (p : ℝ) : ℂ) ∨
      GaussSums.quadraticGaussSum p = -((Real.sqrt (p : ℝ) : ℂ)) := by
  exact complex_eq_ofReal_sq_of_star (p := p) (GaussSums.quadraticGaussSum p)
    (quadraticGaussSum_star_of_mod_four (p := p) hp)
    (quadraticGaussSum_sq_of_mod_four_one (p := p) hp)
-- =====================================================================
-- §7. ПОДГОТОВКА К СВИДЕТЕЛЮ p = 5: явные cos-формулы для ψ
-- =====================================================================

/-- Нормализация аргумента экспоненты: 2πi·v/p = (2π·v/p : ℝ) · i в ℂ
(разложение `(k : ℂ)` = `(k : ℝ)` и гомоморфность `ofReal`). -/
lemma complex_arg_cast (v p : ℕ) :
    2 * Real.pi * Complex.I * (v : ℂ) / (p : ℂ) =
      (((2 * Real.pi * (v : ℝ) / (p : ℝ) : ℝ) : ℂ) * Complex.I) := by
  rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num]
  rw [show (Real.pi : ℂ) = ((Real.pi : ℝ) : ℂ) by rfl]
  rw [show (v : ℂ) = ((v : ℝ) : ℂ) by norm_num]
  rw [show (p : ℂ) = ((p : ℝ) : ℂ) by norm_num]
  have h1 : ((2 : ℝ) : ℂ) * ((Real.pi : ℝ) : ℂ) * Complex.I * ((v : ℝ) : ℂ) /
        ((p : ℝ) : ℂ) =
      ((((2 : ℝ) : ℂ) * ((Real.pi : ℝ) : ℂ) * ((v : ℝ) : ℂ) / ((p : ℝ) : ℂ)) *
        Complex.I) := by
    ring
  rw [h1]
  rw [← Complex.ofReal_mul]
  rw [← Complex.ofReal_mul]
  rw [← Complex.ofReal_div]

/-- ψ(k) = e^{2πi·k/p} для k : ℕ (частный случай `ZMod.stdAddChar_coe`, норм-каст). -/
lemma stdAddChar_natCast (p : ℕ) [NeZero p] (k : ℕ) :
    ZMod.stdAddChar (N := p) (k : ZMod p) =
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (p : ℂ)) := by
  simpa using (ZMod.stdAddChar_coe (N := p) (j := (k : ℤ)))

/-- Вещественная часть: Re ψ(a) = cos(2π·a.val/p) (формула Эйлера
`Complex.exp_ofReal_mul_I_re` после `complex_arg_cast`). -/
lemma stdAddChar_re_val (p : ℕ) [NeZero p] (a : ZMod p) :
    (ZMod.stdAddChar (N := p) a).re =
      Real.cos (2 * Real.pi * (a.val : ℝ) / (p : ℝ)) := by
  conv_lhs => rw [← ZMod.natCast_zmod_val a]
  rw [stdAddChar_natCast]
  rw [complex_arg_cast]
  rw [Complex.exp_ofReal_mul_I_re]

/-- cos(2π/5) = (√5 − 1)/4: из cos(π/5) = (1+√5)/4 (`Real.cos_pi_div_five`)
и формулы двойного угла `Real.cos_two_mul`. -/
lemma cos_two_pi_div_five :
    Real.cos (2 * Real.pi / 5) = (Real.sqrt 5 - 1) / 4 := by
  have h5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num : 0 ≤ (5 : ℝ))
  rw [show 2 * Real.pi / 5 = 2 * (Real.pi / 5) by ring]
  rw [Real.cos_two_mul]
  rw [Real.cos_pi_div_five]
  field_simp
  nlinarith [h5]

/-- cos(8π/5) = cos(2π/5) (8π/5 = 2π − 2π/5, `Real.cos_two_pi_sub`). -/
lemma cos_eight_pi_div_five :
    Real.cos (8 * Real.pi / 5) = Real.cos (2 * Real.pi / 5) := by
  have h : 8 * Real.pi / 5 = 2 * Real.pi - 2 * Real.pi / 5 := by ring
  rw [h, Real.cos_two_pi_sub]

-- =====================================================================
-- §8. def-ЦЕЛИ (типы проверены; доказательства — см. комментарии/отчёт)
-- =====================================================================

/-- **Цель знака для p ≡ 1 (mod 4)**: G(p) = √p (как комплексное число). -/
def signGoal_real (p : ℕ) [Fact p.Prime] (_hp : p % 4 = 1) : Prop :=
  GaussSums.quadraticGaussSum p = (Real.sqrt (p : ℝ) : ℂ)

/-- **Цель положительности A = Re G > 0** (эквивалентна отбрасыванию «−√p»
в `gauss_eq_sqrt_or_neg_sqrt`; A = Re G = Σ_a cos(2πa²/p), a ∈ ZMod p). -/
def positivityGoal (p : ℕ) [Fact p.Prime] (_hp : p % 4 = 1) : Prop :=
  0 < (GaussSums.quadraticGaussSum p).re

/-- **A-формула через QR**: A = Re G = 1 + 2·Σ_{b ≠ 0, b ∈ im(·²)} cos(2πb/p)
(переформулировка суммы по a в сумму по значениям b = a²: у каждого ненулевого
квадрата ровно 2 прообраза ±a; слагаемое a = 0 даёт 1 = cos 0). -/
def A_formulaGoal (p : ℕ) [Fact p.Prime] (_hp : p % 4 = 1) : Prop :=
  (GaussSums.quadraticGaussSum p).re = 1 +
    2 * (∑ b : ZMod p, if b ≠ 0 ∧ IsSquare b
      then Real.cos (2 * Real.pi * (b.val : ℝ) / (p : ℝ)) else 0)

/-- **Свидетель p = 5**: G(5) = √5. Точный план (леммы §7 уже доказаны):
(а) разложение суммы по ZMod 5 (биекция с Fin 5, `Fin.sum_univ_five`):
    G(5) = ψ(0) + ψ(1) + 2ψ(4) + ... после (a² mod 5) ∈ {0,1,4} с кратностями 1,2,2;
(б) ψ(0) = 1 (`map_zero`), ψ(1), ψ(4) — по `stdAddChar_natCast`;
(в) Re G = 1 + 2cos(2π/5) + 2cos(8π/5) = 1 + 4cos(2π/5) (`stdAddChar_re_val`,
    `cos_eight_pi_div_five`) = √5 (`cos_two_pi_div_five`, field_simp);
(г) G веществен (§3) ⟹ G = Re G (`Complex.conj_eq_iff_re`) ⟹ G = √5.
Осталось ~30 строк механики сумм (конгруэнтность членов при раскрытии суммы). -/
def witnessGoal_p5 : Prop :=
  GaussSums.quadraticGaussSum 5 = (Real.sqrt (5 : ℝ) : ℂ)

-- =====================================================================
-- §9. ЧЕСТНЫЙ ОТЧЁТ О ПОЛОЖИТЕЛЬНОСТИ A (общий случай)
-- =====================================================================

/-!
# Итог C3c (gauss_sign_real.lean): вещественность + двузначность, положительность

## Доказано (rc = 0, 0 sorry/axiom/admit/unsafe)
* `exists_sq_eq_neg_one_of_mod_four` : p % 4 = 1 → ∃ b, b² = −1 в ZMod p;
* `stdAddChar_star`, `one_ne_zero_zmod`, `neg_one_ne_zero_zmod`;
* **`quadraticGaussSum_star_of_mod_four`** : p % 4 = 1 → star G(p) = G(p)
  (вещественность G — математика C3c (1));
* `chi_p_neg_one_of_one_mod_four`, **`quadraticGaussSum_sq_of_mod_four_one`** :
  p % 4 = 1 → G(p)² = p (C3c: из G² = p и вещественности G² = A²);
* `complex_eq_ofReal_sq_of_star`, **`gauss_eq_sqrt_or_neg_sqrt`** :
  p % 4 = 1 → G(p) = √p ∨ G(p) = −√p (C3c (3));
* подготовка свидетеля: `complex_arg_cast`, `stdAddChar_natCast`,
  `stdAddChar_re_val` (Re ψ(a) = cos(2π·a.val/p)), `cos_two_pi_div_five`
  (cos(2π/5) = (√5−1)/4), `cos_eight_pi_div_five`.

## def-цели (типы проверены Lean'ом)
* `signGoal_real`  — G(p) = √p при p % 4 = 1 (осталось: положительность A);
* `positivityGoal` — 0 < Re G (эквивалент отбрасывания минуса);
* `A_formulaGoal`  — A = 1 + 2·Σ_{QR} cos(...) (QR-переформулировка);
* `witnessGoal_p5` — G(5) = √5.

## Оценка положительности A (главный оставшийся шаг)
A = Re G = 1 + 2Σ_{b ∈ QR\{0}} cos(2πb/p) — знакопеременный ряд; известные
элементарные приёмы (пары {b, p−b} с cos(2π(p−b)/p) = cos(2πb/p), т.е.
A = 1 + 4Σ_{0<b<p/2} cos) знак НЕ дают. Классические доказательства A > 0:
(i) произведение косинусов/круговые многочлены (Гаусс, Girstmair-стиль):
    требует QR-структуры ∏ по классам — в mathlib не формализовано;
(ii) аналитика (тета-функции, Г-функции, Фурье-анализ) — вне текущего скоупа.
Честная оценка общего случая: 2–5 дней Lean-работы. Свидетель p = 5 — ~30 строк
механики поверх §7 (план в `witnessGoal_p5`).
-/

end GaussSignReal
