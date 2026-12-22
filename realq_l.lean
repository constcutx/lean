import analytic_L

/-!
# realq_l.lean — REALQ-L пилот (p = 5): L(1, χ₅) = 2·ln φ / √5

Разведка и первые кирпичи формализации формулы Дирихле для ВЕЩЕСТВЕННОГО
квадратичного случая p ≡ 1 (mod 4):

    L(1, χ_p) = 2·h(p)·ln(ε_p)/√p,

где χ_p = (·/p), h(p) — число классов ℚ(√p), ε_p — фундаментальная единица
(минимальное ε = (x+y√p)/2 > 1 с x²−py² = ±4).

Для p = 5: χ₅, φ = (1+√5)/2 — фундаментальная единица ℚ(√5) (норма −1),
h(5) = 1, т.е. ЦЕЛЬ: `RealqL.realqLGoal5`:
    DirichletCharacter.LFunction (chi_p 5) 1 = 2·ln φ/√5.

## Что доказано в ЭТОМ файле (0 sorry/axiom/admit/unsafe)

§1. Алгебраические кирпичи единицы φ: φ² = φ+1, φ·(1−φ) = −1 (норма −1 —
    «unit-brick» вещественного квадратичного поля; ср. `QuadGeneric.norm_form`),
    1 < φ, φ ∈ (1.618, 1.619).
§2. Регуляторный кирпич: 0 < ln φ < 1 (позитивность регулятора; истинное
    значение ln φ = 0.4812118250596…).
§3. Ловушка старого чека: (3+√5)/2 = φ² — наименьшее решение x²−5y²=+4,
    НЕ фундаментальная единица (она имеет норму −4: φ·(1−φ) = −1).
    Старый численный чек 06.09 для p=5 брал именно φ², откуда «h_impl = 1»
    вместо правильного L√5/lnφ = 2h = 2 (см. `ath/research/realq_l_pilot.md`).
§4. ЦЕЛЬ — тип-корректная формулировка `realqLGoal5` (без доказательства;
    дорожная карта — в отчёте). Все #check API — ниже.

## Дорожная карта доказательства (кратко; подробно — в отчёте)

1. K5 = ℚ(√5) как `NumberField` (модель: AdjoinRoot (X²−X−1), ω = φ);
   𝓞 K5 = ℤ[φ], discr K5 = 5, nrRealPlaces = 2, nrComplexPlaces = 0.
2. classNumber K5 = 1: граница Минковского (2/4)·√5 = 1.118 < 2
   (`RingOfIntegers.isPrincipalIdealRing_of_abs_discr_lt`-схема).
3. torsionOrder K5 = 2; rank K5 = 1; regulator K5 = ln φ
   (генерируемость группы единиц: юнит-ранг 1 + φ — образующая).
4. `NumberField.dedekindZeta_residue_def` (mathlib, rfl-формула):
   2^{r1}(2π)^{r2}·h·R/(w√|D|) = 2·ln φ/√5.
5. Мост ζ_{K5}(s) = ζ(s)·L(s,χ₅) (факторизация дзеты — аналог K7/K11-конвейера):
   тогда Res = L(1,χ₅), что замыкает `realqLGoal5`.
-/

noncomputable section

open scoped Real

namespace RealqL

/-- φ = (1+√5)/2 — фундаментальная единица ℚ(√5) (норма −1). -/
def phi : ℝ := (1 + Real.sqrt 5) / 2

-- =====================================================================
-- §1. Алгебраические кирпичи φ
-- =====================================================================

/-- φ² = φ + 1 (минимальный многочлен X² − X − 1). -/
theorem phi_sq : phi ^ 2 = phi + 1 := by
  have h5 : (Real.sqrt 5) ^ 2 = (5 : ℝ) := Real.sq_sqrt (by norm_num)
  unfold phi
  nlinarith [h5]

/-- Норма: φ·(1−φ) = −1 — φ — единица нормы −1 (фундаментальность: см. отчёт). -/
theorem phi_norm : phi * (1 - phi) = -1 := by
  have h := phi_sq
  nlinarith [h]

/-- φ > 1. -/
theorem phi_gt_one : 1 < phi := by
  have h5 : (1 : ℝ) < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 1)]
    norm_num
  unfold phi
  linarith

/-- φ > 0. -/
theorem phi_gt_zero : 0 < phi := lt_trans zero_lt_one phi_gt_one

/-- Численные рамки: 1.618 < φ < 1.619 (φ = 1.6180339887…). -/
theorem phi_bounds : (1618 / 1000 : ℝ) < phi ∧ phi < (1619 / 1000 : ℝ) := by
  have hlt : (2236 / 1000 : ℝ) < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ (2236 / 1000 : ℝ))]
    norm_num
  have hgt : Real.sqrt 5 < (2238 / 1000 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < (2238 / 1000 : ℝ))]
    norm_num
  unfold phi
  constructor <;> linarith

-- =====================================================================
-- §2. Регуляторный кирпич
-- =====================================================================

/-- ln φ > 0 (позитивность регулятора). -/
theorem log_phi_pos : 0 < Real.log phi :=
  Real.log_pos phi_gt_one

/-- ln φ < 1 (грубо; истинное значение ln φ = 0.4812118250596…). -/
theorem log_phi_lt_one : Real.log phi < 1 := by
  have hsub : Real.log phi < phi - 1 :=
    Real.log_lt_sub_one_of_pos phi_gt_zero (ne_of_gt phi_gt_one)
  have h2 : phi - 1 < 1 := by
    have h5 : Real.sqrt 5 < (3 : ℝ) := by
      rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 3)]
      norm_num
    unfold phi
    linarith
  linarith

-- =====================================================================
-- §3. Ловушка старого чека: ε = φ² (решение +4, не фундаментальная единица)
-- =====================================================================

/-- (3+√5)/2 = φ²: наименьшее решение x²−5y² = +4 — это φ², а НЕ φ
(у φ норма −4). Старый чек 06.09 брал для p=5 именно это ε. -/
theorem plus4_solution_eq_phi_sq : ((3 + Real.sqrt 5) / 2 : ℝ) = phi ^ 2 := by
  have h5 : (Real.sqrt 5) ^ 2 = (5 : ℝ) := Real.sq_sqrt (by norm_num)
  unfold phi
  nlinarith [h5]

-- =====================================================================
-- §4. ЦЕЛЬ: формула Дирихле для p = 5 (формулировка, доказательство — план)
-- =====================================================================

/-- ЦЕЛЬ REALQ-L (p = 5): L(1, χ₅) = 2·ln φ/√5, χ₅ = (·/5).
(Здесь правая часть — вещественное число, вложенное в ℂ.) -/
def realqLGoal5 : Prop :=
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  DirichletCharacter.LFunction (AnalyticL.chi_p 5) 1 =
    ((2 * Real.log phi) / Real.sqrt 5 : ℂ)

-- Разведка API (доступность ключевых имён mathlib на снапшоте):
#check NumberField.Units.regulator
#check NumberField.Units.regulator_pos
#check NumberField.Units.torsionOrder
#check NumberField.Units.rank
#check NumberField.classNumber
#check NumberField.discr
#check NumberField.InfinitePlace.nrRealPlaces
#check NumberField.InfinitePlace.nrComplexPlaces
#check NumberField.dedekindZeta_residue
#check NumberField.dedekindZeta_residue_def
#check DirichletCharacter.LFunction
#check AnalyticL.chi_p

end RealqL
