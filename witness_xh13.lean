import witness_half

/-!
# witness_xh13.lean — численная сверка xh_main для p = 13 (k = 2, half-reptend)

Витрина-сверка теоремы XAltHalf.xh_main  X = (b+1)·Re B₁,ψ₄  (DFT-3, k = 2)
на частном случае p = 13, b = 10 в чисто ℤ-записи. Тяжёлая цепочка
(x_alt_half.lean и её зависимости) здесь НЕ импортируется — только лёгкий
witness_half.lean (определения цифр периода и численные суммы, два небольших
Mathlib-импорта).

Контекст: 1/13 = 0.(076923), T = ord_10(13) = 6 = (13−1)/2 (half-reptend,
13 ≡ 5 (mod 8)); ψ₄ — характер порядка 4 по модулю 13. Знакопеременная сумма
цифр периода
    X = Σ_{i<6} d_i·(−1)^i = 0 − 7 + 6 − 9 + 2 − 3 = −11,
и по xh_main  X = (b+1)·Re B₁,ψ₄ = 11·(−1), т.е. Re B₁,ψ₄ = X/11 = −1.

Содержание (namespace WitnessXh13, префикс w13_):
  • w13_d / w13_sgn  — копии WitnessHalf.whf_d13 / whf_sgn (цифры, знак);
  • w13_X            — X = −11 (decide, как whf_X13);
  • w13_link         — X = (b+1)·Re B₁,ψ₄ = 11·(−1) (b = 10 ⟹ Re B₁,ψ₄ = −1);
  • w13_half_formula — alias WitnessHalf.whf_ReB13 (сверка в записи witness_half);
  • w13_eq_whf       — локальная X совпадает с WitnessHalf-версией (decide).
Все вычисления — decide / rw + norm_num. БЕЗ sorry.
-/

namespace WitnessXh13

noncomputable section

open scoped BigOperators

-- ============================================================
-- определения (копии WitnessHalf.whf_d13 / whf_sgn с комментарием)
-- ============================================================

/-- Цифры периода 1/13 = 0.(076923): d = 0,7,6,9,2,3 (T = 6 = (p−1)/2);
копия WitnessHalf.whf_d13. -/
def w13_d : ℕ → ℕ
  | 0 => 0
  | 1 => 7
  | 2 => 6
  | 3 => 9
  | 4 => 2
  | 5 => 3
  | _ => 0

/-- Знак: w13_sgn i = (−1)^i (копия WitnessHalf.whf_sgn). -/
def w13_sgn (i : ℕ) : ℤ := (-1 : ℤ) ^ i

-- ============================================================
-- X = Σ_{i<6} d_i·(−1)^i  (decide, как whf_X13)
-- ============================================================

/-- p = 13, b = 10: X = Σ_{i∈range 6} d_i·(−1)^i = 0−7+6−9+2−3 = −11. -/
theorem w13_X : (∑ i ∈ Finset.range 6, (w13_d i : ℤ) * w13_sgn i) = -11 := by
  decide

-- ============================================================
-- X = (b+1)·Re B₁,ψ₄ (сверка xh_main в ℤ: b = 10, Re B₁,ψ₄ = X/11 = −1)
-- ============================================================

/-- X = (b+1)·Re B₁,ψ₄ = 11·(−1): множитель 11 = b+1 (b = 10), т.е.
Re B₁,ψ₄ = X/11 = −1 — численная сверка XAltHalf.xh_main в ℤ. -/
theorem w13_link : (∑ i ∈ Finset.range 6, (w13_d i : ℤ) * w13_sgn i) = (11 : ℤ) * -1 := by
  rw [w13_X]
  norm_num

-- ============================================================
-- сверка с witness_half.lean (alias WitnessHalf.whf_ReB13)
-- ============================================================

/-- Та же витрина в записи witness_half.lean: alias WitnessHalf.whf_ReB13
(сигнатура: (∑ i ∈ range 6, (whf_d13 i : ℤ) * whf_sgn i) = (11 : ℤ) * -1). -/
theorem w13_half_formula :
    (∑ i ∈ Finset.range 6, (WitnessHalf.whf_d13 i : ℤ) * (WitnessHalf.whf_sgn i)) =
      (11 : ℤ) * -1 :=
  WitnessHalf.whf_ReB13

/-- Локальная X (w13_d/w13_sgn) совпадает с X в записи witness_half
(whf_d13/whf_sgn) — копии цифр и знака согласованы с оригиналом. -/
theorem w13_eq_whf :
    (∑ i ∈ Finset.range 6, (w13_d i : ℤ) * w13_sgn i) =
      (∑ i ∈ Finset.range 6, (WitnessHalf.whf_d13 i : ℤ) * (WitnessHalf.whf_sgn i)) := by
  decide

end

end WitnessXh13
