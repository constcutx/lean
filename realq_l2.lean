import realq_l
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# realq_l2.lean — REALQ-L2: пилот формализации L(1,χ₅) = 2·ln φ/√5 (p = 5, после L-фикса)

Пилотная формализация формулы Дирихле для ВЕЩЕСТВЕННОГО квадратичного случая p ≡ 1 (mod 4):

    L(1, χ_p) = 2·h(p)·ln ε_p / √p,        χ_p = (·/p),  ε_p — фундаментальная единица ℚ(√p).

(Формула — в исправленной после L-фикса форме: множитель 2 обязателен; см.
`ath/research/realq_l_pilot.md` и `ath/docs/L_FIX_REPORT.md`.)

## Что ЗАКРЫТО в этом файле (0 sorry/axiom/admit/unsafe, namespace `RealqL2`)

Для p = 5 (h(5) = 1, ε₅ = φ = (1+√5)/2, ln φ = 0.4812118250…) целиком доказано
ЭЛЕМЕНТАРНОЕ ЯДРО формулы — всё, что остаётся от `L(1,χ₅) = 2·ln φ/√5` после
аналитического моста Гаусса (лог-синусная формула Дирихле для чётного характера):

§1. χ₅-таблица и чётность:
    * `chi5` = (·/5) как ℝ-функция на `ZMod 5`, мост к `AnalyticL.chi_p 5`
      (`chi5_eq_chi_p_re`);
    * `chi5_zero/one/two/three/four` — значения (Лежандр): 0,1,−1,−1,1;
    * `chi_p_neg_one_of_mod_four_one` — ОБЩИЙ факт: p ≡ 1 (mod 4) ⟹ χ_p(−1) = 1
      (чётный характер; аналог `AnalyticL.chi_p_neg_one` для p ≡ 3 mod 4).
§2. ЛОГ-СИНУСНАЯ СУММА (впервые для чётного χ; при p ≡ 3 mod 4 лог-синусы
    сокращались, здесь — выживают):
    * `logSineSum5` = Σ_{a : ZMod 5} χ₅(a)·ln(2·sin(πa/5)) — решётка Гаусса;
    * `logSineSum5_eq`: **Σ_a χ₅(a)·ln(2 sin(πa/5)) = −2·ln φ** — доказано:
      χ₅-пары (1,4) и (2,3) + sin(π−x) = sin x ⟹ 2(ln(2sin(π/5)) − ln(2sin(2π/5))),
      затем sin(2π/5) = φ·sin(π/5) (из mathlib-леммы `Real.cos_pi_div_five`:
      cos(π/5) = (1+√5)/4 = φ/2!) ⟹ −2 ln φ.
§3. Витрина и мост:
    * `logSineValue5` = −(1/√5)·Σ_a χ₅(a)·ln(2 sin(πa/5)) (значение «лог-синусной
      стороны» формулы Дирихле);
    * `logSineValue5_eq`: logSineValue5 = 2·ln φ/√5 — ТОЧНОЕ тождество (витрина);
    * `logSineBridge5` — Prop-формулировка недостающего аналитического моста
      (Гаусс 1801 / Дирихле: L(χ₅,1) = лог-синусная сторона);
    * `realqLGoal5_of_logSineBridge`: мост ⟹ `RealqL.realqLGoal5` — УСЛОВНОЕ
      замыкание цели REALQ-L: доказано, что вся оставшаяся часть — ровно мост.
§4. Численное окно (certified, рациональная арифметика + границы mathlib d9):
    * `log_one_add_bounds` — 4-членная оценка ln(1+y) с хвостом y⁵/(1−y)
      (из `Real.abs_log_add_sum_range_le`);
    * `log_phi_eq` — точное представление ln φ = 3 ln 2 − ln 5 + ln(1+x₅),
      x₅ = (5√5−11)/16 (аргумент мал: x₅ ≈ 0.01127124297);
    * `log_one_add_x5_bounds` — сравнение с рациональными концами отрезка
      (монотонность ln + ряд при y = 0.0112712428/0.0112712432, всё norm_num);
    * `log_phi_bounds`: 0.48121182 < ln φ < 0.48121183;
    * `logSine_rhs_bounds` / `logSineValue5_bounds` (ВИТРИНА): 
      0.43040893 < 2·ln φ/√5 < 0.43040895 (истинное значение 0.430408940964…).

## ЧТО ОСТАЛОСЬ (честно; план — `ath/research/realq_lean_report.md`)

1. Мост `logSineBridge5` (логарифмически-синусная формула Гаусса при s = 1) —
   главный недостающий аналитический кирпич: Абель-предел Σ χ₅(n)/n +
   Фурье-разложение log(2 sin(πa/5)) (для p ≡ 3 mod 4 аналог собран в
   `glue_l1_assembly`/`dirichlet_l1_final` с котангенс-ветвью; здесь нужна
   лог-синусная ветвь и τ(χ₅) = √5 — знак гауссовой суммы при p ≡ 1 mod 4).
2. Полевое ядро h(5) = 1, R = ln φ: K₅ = ℚ(√5), 𝓞 = ℤ[φ], Минковский, генерация
   единиц (фазы 1–3 плана `realq_l_pilot.md` §5); затем сборка через
   `NumberField.dedekindZeta_residue_def`.
-/

noncomputable section

open scoped BigOperators Real
open Complex

namespace RealqL2

set_option linter.unusedSimpArgs false

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

-- =====================================================================
-- §1. χ₅ = (·/5): значения и чётность
-- =====================================================================

/-- χ₅ = (·/5): квадратичный характер Лежандра на `ZMod 5` со значениями в ℝ. -/
def chi5 (a : ZMod 5) : ℝ := (quadraticChar (ZMod 5) a : ℝ)

/-- Мост к `AnalyticL.chi_p 5`: chi5 — вещественная часть канонического характера. -/
lemma chi5_eq_chi_p_re (a : ZMod 5) : chi5 a = (AnalyticL.chi_p 5 a).re := by
  rw [chi5, AnalyticL.chi_p_apply]
  simp

@[simp] lemma chi5_zero : chi5 (0 : ZMod 5) = 0 := by
  simp [chi5, quadraticChar_zero]

lemma chi5_one : chi5 (1 : ZMod 5) = 1 := by
  have h : quadraticChar (ZMod 5) (1 : ZMod 5) = 1 := by decide
  rw [chi5, h]
  norm_num

lemma chi5_two : chi5 (2 : ZMod 5) = -1 := by
  have h : quadraticChar (ZMod 5) (2 : ZMod 5) = -1 := by decide
  rw [chi5, h]
  norm_num

lemma chi5_three : chi5 (3 : ZMod 5) = -1 := by
  have h : quadraticChar (ZMod 5) (3 : ZMod 5) = -1 := by decide
  rw [chi5, h]
  norm_num

lemma chi5_four : chi5 (4 : ZMod 5) = 1 := by
  have h : quadraticChar (ZMod 5) (4 : ZMod 5) = 1 := by decide
  rw [chi5, h]
  norm_num

/-- **Чётность** (общий факт, аналог `AnalyticL.chi_p_neg_one` для p ≡ 3 mod 4):
при p ≡ 1 (mod 4) χ_p(−1) = 1, т.е. χ_p — чётный характер.
Доказательство: (−1) — квадрат в ZMod p ⟸ p % 4 ≠ 3
(`FiniteField.isSquare_neg_one_iff`), а квадратичный характер на квадратах = 1. -/
lemma chi_p_neg_one_of_mod_four_one (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) :
    AnalyticL.chi_p p (-1 : ZMod p) = 1 := by
  have hne : (-1 : ZMod p) ≠ 0 := by
    rw [neg_ne_zero]
    exact one_ne_zero
  have hsq : IsSquare (-1 : ZMod p) := by
    rw [FiniteField.isSquare_neg_one_iff, ZMod.card p]
    omega
  rw [AnalyticL.chi_p_apply]
  have h : quadraticChar (ZMod p) (-1 : ZMod p) = 1 :=
    (quadraticChar_one_iff_isSquare hne).mpr hsq
  rw [h]
  norm_num

/-- p = 5: χ₅(−1) = 1 (частный случай чётности). -/
lemma chi5_neg_one : AnalyticL.chi_p 5 (-1 : ZMod 5) = 1 :=
  chi_p_neg_one_of_mod_four_one 5 (by decide)

-- =====================================================================
-- §2. Лог-синусная сумма Гаусса = −2·ln φ (элементарное ядро формулы)
-- =====================================================================

/-- Решётка Гаусса для χ₅: Σ_{a : ZMod 5} χ₅(a)·ln(2·sin(π·a/5)).
Слагаемое a = 0 нулевое (χ₅(0) = 0). Это ровно «лог-синусная сторона» формулы
Дирихле для чётного характера (мнимая/котангенсная часть умирает). -/
def logSineSum5 : ℝ :=
  ∑ a : ZMod 5, chi5 a * Real.log (2 * Real.sin (Real.pi * (a.val : ℝ) / 5))

/-- sin(π − x) = sin x в нужной форме: sin(3π/5) = sin(2π/5). -/
lemma sin_three_pi_div_five : Real.sin (Real.pi * 3 / 5) = Real.sin (Real.pi * 2 / 5) := by
  rw [show Real.pi * 3 / 5 = Real.pi - Real.pi * 2 / 5 by ring, Real.sin_pi_sub]

/-- sin(4π/5) = sin(π/5). -/
lemma sin_four_pi_div_five : Real.sin (Real.pi * 4 / 5) = Real.sin (Real.pi * 1 / 5) := by
  rw [show Real.pi * 4 / 5 = Real.pi - Real.pi * 1 / 5 by ring, Real.sin_pi_sub]

/-- sin(2π/5) = φ·sin(π/5): удвоение угла + `Real.cos_pi_div_five`
(cos(π/5) = (1+√5)/4 = φ/2). -/
lemma sin_two_pi_div_five_eq :
    Real.sin (Real.pi * 2 / 5) = RealqL.phi * Real.sin (Real.pi / 5) := by
  rw [show Real.pi * 2 / 5 = 2 * (Real.pi / 5) by ring, Real.sin_two_mul, Real.cos_pi_div_five]
  unfold RealqL.phi
  ring

/-- **МОСТ-ЛОГАРИФМ** (в форме после подстановки sin(2π/5) = φ·sin(π/5)):
ln(2·(φ·sin(π/5))) = ln φ + ln(2·sin(π/5)). -/
lemma log_two_pi_div_five_eq :
    Real.log (2 * (RealqL.phi * Real.sin (Real.pi / 5))) =
      Real.log RealqL.phi + Real.log (2 * Real.sin (Real.pi / 5)) := by
  have hs_pos : 0 < Real.sin (Real.pi / 5) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hA : 0 < 2 * Real.sin (Real.pi / 5) := by linarith
  rw [show 2 * (RealqL.phi * Real.sin (Real.pi / 5)) =
      RealqL.phi * (2 * Real.sin (Real.pi / 5)) by ring]
  rw [Real.log_mul (ne_of_gt RealqL.phi_gt_zero) (ne_of_gt hA)]

/-- **МОСТ-ЛОГАРИФМ** (исходная форма): ln(2·sin(2π/5)) = ln φ + ln(2·sin(π/5)). -/
lemma log_two_sin_two_pi_div_five :
    Real.log (2 * Real.sin (Real.pi * 2 / 5)) =
      Real.log RealqL.phi + Real.log (2 * Real.sin (Real.pi / 5)) := by
  rw [sin_two_pi_div_five_eq]
  exact log_two_pi_div_five_eq

/-- **Витрина (ядро формулы Дирихле для p = 5)**:
Σ_{a : ZMod 5} χ₅(a)·ln(2 sin(πa/5)) = −2·ln φ. -/
theorem logSineSum5_eq : logSineSum5 = -2 * Real.log RealqL.phi := by
  have v0 : (((0 : ZMod 5)).val : ℝ) = 0 := by
    rw [ZMod.val_zero]
    norm_num
  have v1 : (((1 : ZMod 5)).val : ℝ) = 1 := by
    rw [ZMod.val_one_eq_one_mod 5]
    norm_num
  have v2 : (((2 : ZMod 5)).val : ℝ) = 2 := by rfl
  have v3 : (((3 : ZMod 5)).val : ℝ) = 3 := by rfl
  have v4 : (((4 : ZMod 5)).val : ℝ) = 4 := by rfl
  unfold logSineSum5
  rw [show (Finset.univ : Finset (ZMod 5)) = ({0, 1, 2, 3, 4} : Finset (ZMod 5)) by decide]
  rw [Finset.sum_insert (by decide : (0 : ZMod 5) ∉ ({1, 2, 3, 4} : Finset (ZMod 5))),
      Finset.sum_insert (by decide : (1 : ZMod 5) ∉ ({2, 3, 4} : Finset (ZMod 5))),
      Finset.sum_insert (by decide : (2 : ZMod 5) ∉ ({3, 4} : Finset (ZMod 5))),
      Finset.sum_insert (by decide : (3 : ZMod 5) ∉ ({4} : Finset (ZMod 5))),
      Finset.sum_singleton]
  rw [chi5_zero, chi5_one, chi5_two, chi5_three, chi5_four]
  rw [v0, v1, v2, v3, v4]
  rw [sin_three_pi_div_five, sin_four_pi_div_five]
  rw [show Real.pi * 1 / 5 = Real.pi / 5 by ring]
  rw [sin_two_pi_div_five_eq, log_two_pi_div_five_eq]
  ring

-- =====================================================================
-- §3. Витрина: лог-синусная сторона = 2·ln φ/√5; условное замыкание цели
-- =====================================================================

/-- «Лог-синусная сторона» формулы Дирихле для p = 5:
−(1/√5)·Σ_{a} χ₅(a)·ln(2 sin(πa/5)). -/
def logSineValue5 : ℝ := -(1 / Real.sqrt 5) * logSineSum5

/-- **ВИТРИНА**: logSineValue5 = 2·ln φ/√5 — правая часть формулы Дирихле. -/
theorem logSineValue5_eq : logSineValue5 = 2 * Real.log RealqL.phi / Real.sqrt 5 := by
  rw [logSineValue5, logSineSum5_eq]
  ring

/-- **Недостающий аналитический мост** (лог-синусная формула Гаусса/Дирихле при s = 1):
значение L-функции Дирихле χ₅ в точке 1 равно лог-синусной стороне. Это в точности
то, что осталось доказать; весь элементарный слой уже закрыт (§2, §4). -/
def logSineBridge5 : Prop :=
  DirichletCharacter.LFunction (AnalyticL.chi_p 5) 1 = ((logSineValue5 : ℝ) : ℂ)

/-- **УСЛОВНОЕ ЗАМЫКАНИЕ ЦЕЛИ REALQ-L (p = 5)**: мост ⟹
`RealqL.realqLGoal5` (L(1,χ₅) = 2·ln φ/√5). -/
theorem realqLGoal5_of_logSineBridge (h : logSineBridge5) : RealqL.realqLGoal5 := by
  show DirichletCharacter.LFunction (AnalyticL.chi_p 5) 1 =
    ((2 * Real.log RealqL.phi) / Real.sqrt 5 : ℂ)
  rw [show DirichletCharacter.LFunction (AnalyticL.chi_p 5) 1 = ((logSineValue5 : ℝ) : ℂ)
      from h]
  rw [logSineValue5_eq]
  push_cast
  ring

-- =====================================================================
-- §4. Численное окно (certified)
-- =====================================================================

/-- Оценка ln(1+y) через 4-членную частичную сумму меркаторова ряда:
хвост ограничен y⁵/(1−y) (для 0 ≤ y ≤ 1/2). Следствие
`Real.abs_log_sub_add_sum_range_le` при x = −y. -/
lemma log_one_add_bounds {y : ℝ} (hy0 : 0 ≤ y) (hy : y ≤ 1 / 2) :
    y - y ^ 2 / 2 + y ^ 3 / 3 - y ^ 4 / 4 - y ^ 5 / (1 - y) ≤ Real.log (1 + y) ∧
      Real.log (1 + y) ≤ y - y ^ 2 / 2 + y ^ 3 / 3 - y ^ 4 / 4 + y ^ 5 / (1 - y) := by
  have hy1 : |(-y : ℝ)| < 1 := by
    rw [abs_neg, abs_of_nonneg hy0]
    linarith
  have h := Real.abs_log_sub_add_sum_range_le (x := -y) hy1 4
  have hsum : (∑ i ∈ Finset.range 4, (-y) ^ (i + 1) / (i + 1) : ℝ) =
      -y + y ^ 2 / 2 - y ^ 3 / 3 + y ^ 4 / 4 := by
    simp [Finset.sum_range_succ]
    ring
  rw [hsum, sub_neg_eq_add, abs_neg, abs_of_nonneg hy0] at h
  have h2 : (-y + y ^ 2 / 2 - y ^ 3 / 3 + y ^ 4 / 4) + Real.log (1 + y) =
      Real.log (1 + y) - (y - y ^ 2 / 2 + y ^ 3 / 3 - y ^ 4 / 4) := by
    ring
  rw [h2] at h
  constructor
  · have := (abs_le.mp h).1; linarith
  · have := (abs_le.mp h).2; linarith

/-- Границы √5: 2.236067977 < √5 < 2.236067978. -/
lemma sqrt5_bounds :
    (2236067977 / 10 ^ 9 : ℝ) < Real.sqrt 5 ∧ Real.sqrt 5 < 2236067978 / 10 ^ 9 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ (2236067977 / 10 ^ 9 : ℝ))]
    norm_num
  · rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < (2236067978 / 10 ^ 9 : ℝ))]
    norm_num

/-- Малая величина x₅ := (5√5−11)/16: ln φ = 3 ln 2 − ln 5 + ln(1+x₅). -/
def x5 : ℝ := (5 * Real.sqrt 5 - 11) / 16

lemma x5_bounds :
    (112712428 / 10 ^ 10 : ℝ) < x5 ∧ x5 < 112712432 / 10 ^ 10 := by
  have h := sqrt5_bounds
  unfold x5
  constructor <;> nlinarith [h.1, h.2]

/-- **Точное представление ln φ**: ln φ = 3·ln 2 − ln 5 + ln(1+x₅),
где 2φ = (16/5)·(1+x₅), т.е. x₅ = (5√5−11)/16. -/
lemma log_phi_eq : Real.log RealqL.phi = 3 * Real.log 2 - Real.log 5 + Real.log (1 + x5) := by
  have h5 : Real.sqrt 5 ^ 2 = (5 : ℝ) := Real.sq_sqrt (by norm_num)
  have hx : 1 + x5 = 2 * RealqL.phi / (16 / 5) := by
    unfold x5 RealqL.phi
    field_simp
    nlinarith [h5]
  have hmain : Real.log (1 + x5) = Real.log RealqL.phi - 3 * Real.log 2 + Real.log 5 := by
    calc Real.log (1 + x5) = Real.log (2 * RealqL.phi / (16 / 5)) := by rw [hx]
      _ = Real.log (2 * RealqL.phi) - Real.log (16 / 5) :=
            Real.log_div (by linarith [RealqL.phi_gt_zero]) (by norm_num)
      _ = (Real.log 2 + Real.log RealqL.phi) - Real.log (16 / 5) := by
            rw [Real.log_mul (by norm_num) (ne_of_gt RealqL.phi_gt_zero)]
      _ = Real.log 2 + Real.log RealqL.phi - (4 * Real.log 2 - Real.log 5) := by
            congr 1
            rw [show (16 : ℝ) / 5 = 2 ^ 4 / 5 by norm_num,
              Real.log_div (by positivity) (by norm_num), Real.log_pow]
            norm_num
      _ = Real.log RealqL.phi - 3 * Real.log 2 + Real.log 5 := by ring
  linarith

/-- Численные границы ln(1+x₅): 0.011208194 < ln(1+x₅) < 0.011208198
(x₅ ≈ 0.01127124297, ln(1+x₅) ≈ 0.01120819581). Сравнение с рациональными
концами отрезка: ln(1+a) ≤ ln(1+x₅) ≤ ln(1+b); сами ln(1+a), ln(1+b)
оцениваются рядом (все константы — рациональные, вычисляются norm_num). -/
lemma log_one_add_x5_bounds :
    (11208194 / 10 ^ 9 : ℝ) < Real.log (1 + x5) ∧
      Real.log (1 + x5) < 11208198 / 10 ^ 9 := by
  have hx := x5_bounds
  obtain ⟨halo, _⟩ := log_one_add_bounds (y := (112712428 / 10 ^ 10 : ℝ))
    (by norm_num) (by norm_num)
  obtain ⟨_, hbhi⟩ := log_one_add_bounds (y := (112712432 / 10 ^ 10 : ℝ))
    (by norm_num) (by norm_num)
  have h1 : Real.log (1 + (112712428 / 10 ^ 10 : ℝ)) ≤ Real.log (1 + x5) :=
    Real.log_le_log (by norm_num : (0 : ℝ) < 1 + 112712428 / 10 ^ 10) (by linarith [hx.1])
  have h2 : Real.log (1 + x5) ≤ Real.log (1 + (112712432 / 10 ^ 10 : ℝ)) :=
    Real.log_le_log (by linarith [hx.1] : (0 : ℝ) < 1 + x5) (by linarith [hx.2])
  have heval_lo : (11208194 / 10 ^ 9 : ℝ) <
      (112712428 / 10 ^ 10) - (112712428 / 10 ^ 10) ^ 2 / 2 + (112712428 / 10 ^ 10) ^ 3 / 3
        - (112712428 / 10 ^ 10) ^ 4 / 4 - (112712428 / 10 ^ 10) ^ 5 / (1 - 112712428 / 10 ^ 10) := by
    norm_num
  have heval_hi : (112712432 / 10 ^ 10) - (112712432 / 10 ^ 10) ^ 2 / 2
        + (112712432 / 10 ^ 10) ^ 3 / 3 - (112712432 / 10 ^ 10) ^ 4 / 4
        + (112712432 / 10 ^ 10) ^ 5 / (1 - 112712432 / 10 ^ 10) <
      (11208198 / 10 ^ 9 : ℝ) := by
    norm_num
  constructor <;> linarith

/-- **Численное окно для ln φ**: 0.48121182 < ln φ < 0.48121183
(истинное значение 0.4812118250596…). -/
theorem log_phi_bounds :
    (48121182 / 10 ^ 8 : ℝ) < Real.log RealqL.phi ∧
      Real.log RealqL.phi < 48121183 / 10 ^ 8 := by
  have h := log_one_add_x5_bounds
  have h2lo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have h2hi : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have h5lo : (1.6094379123 : ℝ) < Real.log 5 := Real.log_five_gt_d9
  have h5hi : Real.log 5 < 1.6094379126 := Real.log_five_lt_d9
  rw [log_phi_eq]
  constructor <;> linarith

/-- **ЧИСЛЕННАЯ ВИТРИНА REALQ-L (p = 5)**:
0.43040893 < 2·ln φ/√5 < 0.43040895 (истинное значение 0.4304089409640…). -/
theorem logSine_rhs_bounds :
    (43040893 / 10 ^ 8 : ℝ) < 2 * Real.log RealqL.phi / Real.sqrt 5 ∧
      2 * Real.log RealqL.phi / Real.sqrt 5 < 43040895 / 10 ^ 8 := by
  have hs := sqrt5_bounds
  have hl := log_phi_bounds
  have hspos : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hslo : (0 : ℝ) < (2236067977 / 10 ^ 9 : ℝ) := by norm_num
  have hshi : (0 : ℝ) < (2236067978 / 10 ^ 9 : ℝ) := by norm_num
  constructor
  · have hmid : 2 * (48121182 / 10 ^ 8 : ℝ) / (2236067978 / 10 ^ 9) <
        2 * Real.log RealqL.phi / Real.sqrt 5 := by
      rw [div_lt_div_iff₀ hshi hspos]
      have h1 : 2 * (48121182 / 10 ^ 8 : ℝ) < 2 * Real.log RealqL.phi := by
        linarith [hl.1]
      have step1 : 2 * (48121182 / 10 ^ 8 : ℝ) * Real.sqrt 5 <
          2 * Real.log RealqL.phi * Real.sqrt 5 :=
        mul_lt_mul_of_pos_right h1 hspos
      have step2 : 2 * Real.log RealqL.phi * Real.sqrt 5 <
          2 * Real.log RealqL.phi * (2236067978 / 10 ^ 9) :=
        mul_lt_mul_of_pos_left hs.2 (by linarith [RealqL.log_phi_pos])
      linarith
    have hq : (43040893 / 10 ^ 8 : ℝ) <
        2 * (48121182 / 10 ^ 8 : ℝ) / (2236067978 / 10 ^ 9) := by norm_num
    linarith
  · have hmid : 2 * Real.log RealqL.phi / Real.sqrt 5 <
        2 * (48121183 / 10 ^ 8 : ℝ) / (2236067977 / 10 ^ 9) := by
      rw [div_lt_div_iff₀ hspos hslo]
      have h1 : 2 * Real.log RealqL.phi < 2 * (48121183 / 10 ^ 8 : ℝ) := by
        linarith [hl.2]
      have step1 : 2 * Real.log RealqL.phi * (2236067977 / 10 ^ 9) <
          2 * (48121183 / 10 ^ 8 : ℝ) * (2236067977 / 10 ^ 9) :=
        mul_lt_mul_of_pos_right h1 hslo
      have step2 : 2 * (48121183 / 10 ^ 8 : ℝ) * (2236067977 / 10 ^ 9) <
          2 * (48121183 / 10 ^ 8 : ℝ) * Real.sqrt 5 :=
        mul_lt_mul_of_pos_left hs.1 (by norm_num)
      linarith
    have hq : 2 * (48121183 / 10 ^ 8 : ℝ) / (2236067977 / 10 ^ 9) <
        43040895 / 10 ^ 8 := by norm_num
    linarith

/-- Численное окно для «лог-синусной стороны» (следствие витрины и §3). -/
theorem logSineValue5_bounds :
    (43040893 / 10 ^ 8 : ℝ) < logSineValue5 ∧ logSineValue5 < 43040895 / 10 ^ 8 := by
  rw [logSineValue5_eq]
  exact logSine_rhs_bounds

end RealqL2
