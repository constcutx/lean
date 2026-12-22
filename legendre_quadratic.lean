import Mathlib
import legendre_transform

-- ============================================================
-- legendre_quadratic.lean — ЗАМЫКАНИЕ СЕМЕЙСТВА СОПРЯЖЁННЫХ:
-- ОБЩАЯ КВАДРАТИЧНАЯ ФУНКЦИЯ С ЛИНЕЙНЫМ ЧЛЕНОМ
--
-- МАТЕМАТИКА. В legendre_transform.lean введено преобразование Лежандра
-- (выпукло-сопряжённая функция) для f : ℝ → ℝ:
--
--     (L f)(y) = sup_x (y·x − f x),
--
-- и показано (ltransform_sq_half), что L (x²/2) = y²/2. Здесь доказано
-- замыкание этого семейства относительно сдвига переменной и масштаба:
-- для a > 0
--
--     f(x) = a·x²/2 + b·x     ⟹     (L f)(y) = (y − b)²/(2a).
--
-- Доказательство — выделение полного квадрата:
--
--     y·x − (a·x²/2 + b·x) = (y−b)²/(2a) − (a/2)·(x − (y−b)/a)².
--
-- Отсюда сразу: (i) при любом x значение не превосходит (y−b)²/(2a);
-- (ii) в точке x = (y−b)/a достигается равенство. Супремум вычисляется
-- критерием csSup_eq_of_forall_le_of_forall_lt_exists_gt (та же схема,
-- что в ltransform_sq_half при a = 1, b = 0).
--
-- ПРЕДЕЛЬНЫЕ СЛУЧАИ. В конвенции mathlib о sSup (см. legendre_transform)
-- сравнения с «+∞» не проводятся: неограниченность выражается строгой
-- формой ∀ M ∃ x, M ≤ y·x − f x (ср. ltransform_abs_unbounded).
--   * a < 0: ветвь −(a/2)·x² + (y−b)·x уходит в +∞ при |x| → ∞
--     (квадратичный член доминирует) — ltransform_sq_affine_neg_unbounded;
--   * a = 0: f линейна; (L (b·x))(y) = 0 при y = b, и sup = +∞ при y ≠ b
--     (выражение равно (y−b)·x) — ltransform_linear_eq,
--     ltransform_linear_unbounded.
--
-- СОДЕРЖАНИЕ (§1–§3):
--   §1  Тождество полного квадрата sq_affine_complete_square, основная
--       теорема ltransform_sq_affine (равенство функций), форма в точке
--       ltransform_sq_affine_at и витрины: lq_at_2_3_5, lq_at_k_eq_b,
--       lq_matches_sq_half (согласованность с ltransform_sq_half)
--   §2  a < 0: ltransform_sq_affine_neg_unbounded (sup = +∞)
--   §3  Линейный случай a = 0: ltransform_linear_eq,
--       ltransform_linear_unbounded
--
-- Все утверждения доказаны полностью (файл machine-checked, rc=0).
-- ============================================================

namespace LegendreQuadratic

open LegendreTransform

-- ============================================================
-- §1. Общая квадратичная с линейным членом: a > 0
-- ============================================================

/-- Тождество полного квадрата: при a ≠ 0
`y·x − (a·x²/2 + b·x) = (y−b)²/(2a) − (a/2)·(x − (y−b)/a)²`.
Вершина параболы-вычитаемого находится в x = (y−b)/a. -/
theorem sq_affine_complete_square (a b y x : ℝ) (ha : 0 < a) :
    y * x - (a * x ^ 2 / 2 + b * x)
      = (y - b) ^ 2 / (2 * a) - a / 2 * (x - (y - b) / a) ^ 2 := by
  have ha' : a ≠ 0 := ne_of_gt ha
  field_simp
  ring

/-- ⭐ Сопряжённая к общей квадратичной с линейным членом:
`L (x ↦ a·x²/2 + b·x) = y ↦ (y−b)²/(2a)` при a > 0.
Максимум достигается в x = (y−b)/a; доказательство — выделение полного
квадрата `sq_affine_complete_square` и критерий точной верхней грани. -/
theorem ltransform_sq_affine (a b : ℝ) (ha : 0 < a) :
    ltransform (fun x => a * x ^ 2 / 2 + b * x) = fun y => (y - b) ^ 2 / (2 * a) := by
  funext y
  refine csSup_eq_of_forall_le_of_forall_lt_exists_gt ?_ ?_ ?_
  · exact ⟨y * 0 - (a * 0 ^ 2 / 2 + b * 0), Set.mem_range_self 0⟩
  · rintro t ⟨x, rfl⟩
    show y * x - (a * x ^ 2 / 2 + b * x) ≤ (y - b) ^ 2 / (2 * a)
    rw [sq_affine_complete_square a b y x ha]
    have hsq : 0 ≤ a / 2 * (x - (y - b) / a) ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    linarith
  · intro w hw
    refine ⟨y * ((y - b) / a) - (a * ((y - b) / a) ^ 2 / 2 + b * ((y - b) / a)),
      Set.mem_range_self _, ?_⟩
    have hzero : ((y - b) / a - (y - b) / a) ^ 2 = 0 := by ring
    rw [sq_affine_complete_square a b y ((y - b) / a) ha, hzero, mul_zero, sub_zero]
    exact hw

/-- Форма в точке: `(L (x ↦ a·x²/2 + b·x))(y) = (y−b)²/(2a)` при a > 0. -/
theorem ltransform_sq_affine_at (a b y : ℝ) (ha : 0 < a) :
    ltransform (fun x => a * x ^ 2 / 2 + b * x) y = (y - b) ^ 2 / (2 * a) := by
  rw [ltransform_sq_affine a b ha]

/-- Витрина: (L (x ↦ 2x²/2 + 3x))(5) = (5−3)²/4 = 1. -/
theorem lq_at_2_3_5 :
    ltransform (fun x => 2 * x ^ 2 / 2 + 3 * x) 5 = 1 := by
  rw [ltransform_sq_affine_at 2 3 5 (by norm_num : (0 : ℝ) < 2)]
  norm_num

/-- Витрина: в точке y = b линейного члена значение равно нулю:
(L (x ↦ 2x²/2 + 3x))(3) = (3−3)²/4 = 0. -/
theorem lq_at_k_eq_b :
    ltransform (fun x => 2 * x ^ 2 / 2 + 3 * x) 3 = 0 := by
  rw [ltransform_sq_affine_at 2 3 3 (by norm_num : (0 : ℝ) < 2)]
  norm_num

/-- Согласованность с wave56-леммой `ltransform_sq_half`: при a = 1, b = 0
общая формула превращается в L (x²/2) = y²/2. -/
theorem lq_matches_sq_half :
    ltransform (fun x => (1 : ℝ) * x ^ 2 / 2 + 0 * x) = fun y => y ^ 2 / 2 := by
  have hfun : (fun x : ℝ => (1 : ℝ) * x ^ 2 / 2 + 0 * x) = fun x : ℝ => x ^ 2 / 2 := by
    funext x
    ring
  funext y
  rw [hfun, ltransform_sq_half]

-- ============================================================
-- §2. Случай a < 0: супремум равен +∞ (строгая форма)
-- ============================================================

/-- При a < 0 функция `x ↦ y·x − (a·x²/2 + b·x) = (−a/2)·x² + (y−b)·x`
неограничена сверху (квадратичный член с положительным коэффициентом −a/2
доминирует): для любого M найдётся x со значением ≥ M.
Выражение «sup = +∞» — в строгой форме, как в ltransform_abs_unbounded. -/
theorem ltransform_sq_affine_neg_unbounded (a b y : ℝ) (ha : a < 0) :
    ∀ M, ∃ x, M ≤ y * x - (a * x ^ 2 / 2 + b * x) := by
  intro M
  have hc : 0 < -a / 2 := by linarith
  set X : ℝ := max 1 ((|y - b| + max M 0 + 1) / (-a / 2)) with hX
  have hX1 : 1 ≤ X := by
    rw [hX]
    exact le_max_left _ _
  have hX0 : 0 ≤ X := le_trans zero_le_one hX1
  have hbnd : |y - b| + max M 0 + 1 ≤ X * (-a / 2) := by
    have h₂ : (|y - b| + max M 0 + 1) / (-a / 2) ≤ X := by
      rw [hX]
      exact le_max_right _ _
    have hmul := mul_le_mul_of_nonneg_right h₂ hc.le
    rwa [div_mul_cancel₀ _ (ne_of_gt hc)] at hmul
  have hT : max M 0 + 1 ≤ X * (-a / 2) - |y - b| := by linarith
  have hT0 : 0 ≤ X * (-a / 2) - |y - b| := by
    have h0 : (0 : ℝ) ≤ max M 0 + 1 := by
      have := le_max_right M (0 : ℝ)
      linarith
    linarith
  refine ⟨X, ?_⟩
  have hvalue : X * (X * (-a / 2) - |y - b|)
      ≤ y * X - (a * X ^ 2 / 2 + b * X) := by
    have h1 : -(|y - b| * X) ≤ (y - b) * X := by
      have h₂ := neg_abs_le (y - b)
      have h₃ := mul_le_mul_of_nonneg_right h₂ hX0
      simpa [neg_mul] using h₃
    nlinarith
  calc M ≤ max M 0 := le_max_left M 0
    _ ≤ max M 0 + 1 := by linarith
    _ ≤ X * (-a / 2) - |y - b| := hT
    _ = 1 * (X * (-a / 2) - |y - b|) := by ring
    _ ≤ X * (X * (-a / 2) - |y - b|) := mul_le_mul_of_nonneg_right hX1 hT0
    _ ≤ y * X - (a * X ^ 2 / 2 + b * X) := hvalue

-- ============================================================
-- §3. Линейный случай a = 0
-- ============================================================

/-- Сопряжённая к линейной функции b·x в точке y = b равна нулю:
значения y·x − b·x = (y−b)·x тождественно равны нулю, sup {0} = 0. -/
theorem ltransform_linear_eq {b y : ℝ} (h : y = b) :
    ltransform (fun x => b * x) y = 0 := by
  have hset : Set.range (fun x : ℝ => y * x - b * x) = {(0 : ℝ)} := by
    ext t
    constructor
    · rintro ⟨x, rfl⟩
      simp [h]
    · rintro rfl
      exact ⟨0, by simp [h]⟩
  unfold ltransform
  show sSup (Set.range (fun x : ℝ => y * x - b * x)) = 0
  rw [hset, csSup_singleton]

/-- При y ≠ b сопряжённая к линейной функции b·x неограничена сверху:
значения равны (y−b)·x, что при x → ±∞ уходит в +∞ (знак направления
зависит от знака y − b). Формулировка — строгая: ∀ M ∃ x, M ≤ y·x − b·x. -/
theorem ltransform_linear_unbounded {b y : ℝ} (h : y ≠ b) :
    ∀ M, ∃ x, M ≤ y * x - b * x := by
  intro M
  rcases lt_or_gt_of_ne h with hlt | hgt
  · have hc : y - b < 0 := by linarith
    have hb' : y - b ≠ 0 := ne_of_lt hc
    refine ⟨min (M / (y - b)) 0, ?_⟩
    have hle : M ≤ (y - b) * min (M / (y - b)) 0 := by
      have h' : min (M / (y - b)) 0 ≤ M / (y - b) := min_le_left _ _
      have hmul := mul_le_mul_of_nonpos_left h' hc.le
      rwa [mul_div_cancel₀ M hb'] at hmul
    calc M ≤ (y - b) * min (M / (y - b)) 0 := hle
      _ = y * min (M / (y - b)) 0 - b * min (M / (y - b)) 0 := by ring
  · have hc : 0 < y - b := by linarith
    have hb' : y - b ≠ 0 := ne_of_gt hc
    refine ⟨max (M / (y - b)) 0, ?_⟩
    have hle : M ≤ (y - b) * max (M / (y - b)) 0 := by
      have h' : M / (y - b) ≤ max (M / (y - b)) 0 := le_max_left _ _
      have hmul := mul_le_mul_of_nonneg_left h' hc.le
      rwa [mul_div_cancel₀ M hb'] at hmul
    calc M ≤ (y - b) * max (M / (y - b)) 0 := hle
      _ = y * max (M / (y - b)) 0 - b * max (M / (y - b)) 0 := by ring

end LegendreQuadratic
