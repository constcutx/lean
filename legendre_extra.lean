import Mathlib
import legendre_transform

-- ============================================================
-- legendre_extra.lean — ДОПОЛНЕНИЕ К ПРЕОБРАЗОВАНИЮ ЛЕЖАНДРА
-- (продолжение legendre_transform.lean)
--
-- МАТЕМАТИКА. Пусть (L f)(y) = sup_x (y·x − f x) — преобразование
-- Лежандра (выпукло-сопряжённая функция) f : ℝ → ℝ. Здесь доказаны
-- три дополнительных сюжета.
--
--   (1) СОПРЯЖЁННАЯ К −log x НА (0, ∞). Пару «eˣ ↔ y·log y − y» из
--       legendre_transform.lean дополняет партнёр: при y < 0
--
--           sup_{x>0} (y·x + log x) = −1 − log(−y),
--
--       максимум достигается в x = −1/y; при y ≥ 0 значения y·x + log x
--       неограничены сверху (строгая форма «sup = +∞», ср. с
--       ltransform_abs_unbounded в базовом файле). Вместе с §2 это
--       показывает, что −log — естественный «отрицательный» партнёр
--       экспоненты.
--   (2) ReLU = max(x, 0): сопряжённая равна 0 при 0 ≤ y ≤ 1 (как у |x|),
--       а при y < 0 или y > 1 — неограничена.
--   (3) ИНВОЛЮТИВНОСТЬ на x²/2: L(L(x²/2)) = x²/2, то есть на гладком
--       строго выпуклом примере сопряжение Лежандра — инволюция.
--
-- СОДЕРЖАНИЕ (нумерация §1–§4):
--   §1  Сопряжённая к −log x на (0, ∞): ltransformOn_neg_log,
--       ltransformOn_neg_log_unbounded
--   §2  ReLU: ltransform_relu, ltransform_relu_unbounded
--   §3  Инволюция: ltransform_sq_half_involution
--   §4  Числовые витрины: ltransformOn_neg_log_at_minus_one,
--       ltransformOn_neg_log_at_minus_e
--
-- Зарезервированный §5 («сопряжённая к −c·log x» на другом масштабе)
-- намеренно не заполнен: формула требовала бы отдельной аккуратной
-- проверки, сомнительные утверждения в файл не добавлялись.
--
-- Все утверждения доказаны полностью; файл machine-checked (rc=0).
-- Опорные факты берутся из legendre_transform.lean (ltransform,
-- ltransformOn, ltransform_le, ltransform_sq_half) и из mathlib
-- (Real.log_le_sub_one_of_pos, Real.log_mul, Real.log_inv,
-- csSup_eq_of_forall_le_of_forall_lt_exists_gt).
-- ============================================================

namespace LegendreExtra

noncomputable section

open LegendreTransform

-- ============================================================
-- §1. Сопряжённая к −log x на положительной полуоси
-- ============================================================

/-- Сопряжённая к −log x на (0, ∞): при y < 0
`sup_{x>0} (y·x + log x) = −1 − log(−y)`; максимум достигается в x = −1/y.
Верхняя оценка — `log u ≤ u − 1` для u = (−y)·x вместе с `log((−y)·x) =
log(−y) + log x`. -/
theorem ltransformOn_neg_log {y : ℝ} (hy : y < 0) :
    ltransformOn (Set.Ioi 0) (fun x => -Real.log x) y = -1 - Real.log (-y) := by
  have hypos : 0 < -y := neg_pos.mpr hy
  have hyne : y ≠ 0 := ne_of_lt hy
  have hxinv : (-1 / y : ℝ) = (-y)⁻¹ := by rw [neg_div, one_div, inv_neg]
  have hx0 : (-1 / y) ∈ Set.Ioi 0 := by
    show (0 : ℝ) < -1 / y
    rw [hxinv]
    exact inv_pos.mpr hypos
  have hval : y * (-1 / y) - (-Real.log (-1 / y)) = -1 - Real.log (-y) := by
    have h1 : y * (-1 / y) = -1 := by
      rw [hxinv, inv_neg, mul_neg, mul_inv_cancel₀ hyne]
    have h2 : Real.log (-1 / y) = -Real.log (-y) := by
      rw [hxinv, Real.log_inv]
    rw [h1, h2]
    ring
  refine csSup_eq_of_forall_le_of_forall_lt_exists_gt ?_ ?_ ?_
  · exact ⟨y * (-1 / y) - (-Real.log (-1 / y)), ⟨-1 / y, hx0, rfl⟩⟩
  · rintro a ⟨x, hx, rfl⟩
    have hxpos : 0 < x := hx
    have hux : 0 < (-y) * x := mul_pos hypos hxpos
    have hlog := Real.log_le_sub_one_of_pos hux
    rw [Real.log_mul (ne_of_gt hypos) (ne_of_gt hxpos)] at hlog
    have hneg : (-y) * x = -(y * x) := by ring
    linarith
  · intro w hw
    exact ⟨y * (-1 / y) - (-Real.log (-1 / y)), ⟨-1 / y, hx0, rfl⟩,
      by rw [hval]; exact hw⟩

/-- Строгая форма утверждения «sup_{x>0} (y·x + log x) = +∞» при y ≥ 0:
для любого M найдётся x > 0 со значением не меньше M. При y = 0 годится
x = eᴹ; при y > 0 — x = 1 (если M < 0) либо x = max 1 (2(M+1)/y). -/
theorem ltransformOn_neg_log_unbounded {y : ℝ} (hy : 0 ≤ y) :
    ∀ M, ∃ x ∈ Set.Ioi 0, M ≤ y * x + Real.log x := by
  intro M
  rcases eq_or_lt_of_le hy with rfl | hypos
  · exact ⟨Real.exp M, Real.exp_pos M, by rw [zero_mul, Real.log_exp]; linarith⟩
  · by_cases hM : M < 0
    · refine ⟨1, by norm_num, ?_⟩
      rw [Real.log_one, mul_one]
      linarith
    · have hM0 : 0 ≤ M := le_of_not_gt hM
      have hxmem : max 1 (2 * (M + 1) / y) ∈ Set.Ioi 0 := by
        show (0 : ℝ) < max 1 (2 * (M + 1) / y)
        exact lt_of_lt_of_le one_pos (le_max_left 1 (2 * (M + 1) / y))
      refine ⟨max 1 (2 * (M + 1) / y), hxmem, ?_⟩
      have hx1 : 1 ≤ max 1 (2 * (M + 1) / y) := le_max_left _ _
      have hlogx : 0 ≤ Real.log (max 1 (2 * (M + 1) / y)) := Real.log_nonneg hx1
      have hbigc : 2 * (M + 1) / y ≤ max 1 (2 * (M + 1) / y) := le_max_right _ _
      have hyx : 2 * (M + 1) ≤ y * max 1 (2 * (M + 1) / y) := by
        have h := mul_le_mul_of_nonneg_left hbigc hypos.le
        rwa [mul_div_cancel₀ (2 * (M + 1)) (ne_of_gt hypos)] at h
      linarith

-- ============================================================
-- §2. ReLU: сопряжённая к max(x, 0)
-- ============================================================

/-- Сопряжённая к ReLU = max(x, 0): при 0 ≤ y ≤ 1 имеем
`sup_x (y·x − max(x, 0)) = 0` (как у |x|); максимум достигается в x = 0.
На x ≤ 0: y·x ≤ 0; на x ≥ 0: y·x − x = (y − 1)·x ≤ 0. -/
theorem ltransform_relu {y : ℝ} (hy : 0 ≤ y) (hy1 : y ≤ 1) :
    ltransform (fun x => max x 0) y = 0 := by
  have hle : ∀ x : ℝ, y * x - max x 0 ≤ 0 := by
    intro x
    rcases le_or_gt x 0 with hx | hx
    · rw [max_eq_right hx]
      have h := mul_nonpos_of_nonneg_of_nonpos hy hx
      linarith
    · rw [max_eq_left hx.le]
      have h1 : (y - 1) * x ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hx.le
      have h2 : y * x - x = (y - 1) * x := by ring
      linarith
  have hbdd : BddAbove (Set.range (fun x : ℝ => y * x - max x 0)) :=
    ⟨0, by rintro t ⟨x, rfl⟩; exact hle x⟩
  have h0 : (0 : ℝ) ∈ Set.range (fun x : ℝ => y * x - max x 0) := by
    refine ⟨0, ?_⟩
    simp
  exact le_antisymm (ltransform_le hle) (le_csSup hbdd h0)

/-- Строгая форма утверждения «sup_x (y·x − max(x, 0)) = +∞» при y < 0
или y > 1: для любого M найдётся x со значением не меньше M.
При y < 0 берём x = min (M/y) 0 (там y·x ≥ M и max(x, 0) = 0),
при y > 1 — x = max 0 (M/(y − 1)) (там (y−1)·x ≥ M и max(x, 0) = x). -/
theorem ltransform_relu_unbounded {y : ℝ} (hy : y < 0 ∨ 1 < y) :
    ∀ M, ∃ x, M ≤ y * x - max x 0 := by
  intro M
  rcases hy with hy | hy
  · have hyne : y ≠ 0 := ne_of_lt hy
    refine ⟨min (M / y) 0, ?_⟩
    have hx0 : min (M / y) 0 ≤ 0 := min_le_right _ _
    have hle : min (M / y) 0 ≤ M / y := min_le_left _ _
    have h2 : y * (M / y) ≤ y * min (M / y) 0 := mul_le_mul_of_nonpos_left hle hy.le
    rw [mul_div_cancel₀ M hyne] at h2
    rw [max_eq_right hx0, sub_zero]
    exact h2
  · have hy1 : 0 < y - 1 := by linarith
    refine ⟨max 0 (M / (y - 1)), ?_⟩
    have hx0 : 0 ≤ max 0 (M / (y - 1)) := le_max_left _ _
    have hle : M / (y - 1) ≤ max 0 (M / (y - 1)) := le_max_right _ _
    have h2 : (y - 1) * (M / (y - 1)) ≤ (y - 1) * max 0 (M / (y - 1)) :=
      mul_le_mul_of_nonneg_left hle hy1.le
    rw [mul_div_cancel₀ M (ne_of_gt hy1)] at h2
    rw [max_eq_left hx0]
    have h3 : y * max 0 (M / (y - 1)) - max 0 (M / (y - 1))
        = (y - 1) * max 0 (M / (y - 1)) := by ring
    linarith

-- ============================================================
-- §3. Инволютивность на x²/2
-- ============================================================

/-- Инволютивность на x²/2: сопряжённая к сопряжённой функции x²/2 снова
равна x²/2. Дважды применяем ltransform_sq_half из legendre_transform.lean:
`(L f) = f` как функции, затем ещё раз. -/
theorem ltransform_sq_half_involution :
    LegendreTransform.ltransform (LegendreTransform.ltransform (fun x => x ^ 2 / 2)) =
      fun y => y ^ 2 / 2 := by
  funext y
  have hfun : LegendreTransform.ltransform (fun x => x ^ 2 / 2) = fun x => x ^ 2 / 2 :=
    funext LegendreTransform.ltransform_sq_half
  rw [hfun]
  exact LegendreTransform.ltransform_sq_half y

-- ============================================================
-- §4. Числовые витрины
-- ============================================================

/-- Витрина: (L_on (−log))(−1) = −1 − log 1 = −1. -/
theorem ltransformOn_neg_log_at_minus_one :
    ltransformOn (Set.Ioi 0) (fun x => -Real.log x) (-1) = -1 := by
  rw [ltransformOn_neg_log (by norm_num : (-1 : ℝ) < 0), neg_neg, Real.log_one]
  norm_num

/-- Витрина: (L_on (−log))(−e) = −1 − log e = −2. -/
theorem ltransformOn_neg_log_at_minus_e :
    ltransformOn (Set.Ioi 0) (fun x => -Real.log x) (-Real.exp 1) = -2 := by
  have hy : -Real.exp 1 < 0 := neg_lt_zero.mpr (Real.exp_pos 1)
  rw [ltransformOn_neg_log hy, neg_neg, Real.log_exp]
  norm_num

end

end LegendreExtra
