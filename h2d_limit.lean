import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-!
# h2d_limit.lean — КИРПИЧ H2d: ПРЕДЕЛЬНЫЙ ОБМЕН для разности ζ(s,a) − ζ(s) при s → 1⁺

Задача (гипотеза H2d): при 0 < a ≤ 1
  lim_{s→1⁺} [hurwitzZeta a s − riemannZeta s] = 1/a + Σ_{n≥1} [1/(n+a) − 1/n]
(ряд-представления H2a для s > 1; в mathlib покрыты hasSum-леммами, см. ниже).

Стратегия (mathlib @5aedf732, Lean 4.34.0-rc2):
1. Для Re s > 1 mathlib УЖЕ даёт ряд-представления:
   `HurwitzZeta.hasSum_hurwitzZeta_of_one_lt_re` (a ∈ [0,1]) и (при a = 0, через
   `HurwitzZeta.hurwitzZeta_zero`) риманов случай: оба ряда индексированы n : ℕ, n ≥ 0;
   n = 0-член римановой стороны равен 1/(0^s) = 0, так что «1/a» возникает автоматически
   из n = 0-члена Гурвица. Поэтому разность дзет-функций при вещественном s > 1 равна
   tsum-по-ℕ разностных членов `h2dDiff a s n = 1/((n+a)^s) − 1/(n^s)`.
2. Предельный обмен делается ОДНОЙ леммой Таннери
   `tendsto_tsum_of_dominated_convergence` (Mathlib/Analysis/Normed/Group/Tannery.lean):
   для s ∈ (1,2] член оценивается через теорему Лагранжа на ℝ (производная x ↦ x^{−s}):
   |(n+a)^{−s} − n^{−s}| ≤ s·a·n^{−s−1} ≤ 2a·n^{−2}
   (`h2d_abs_rpow_diff_mvt`, `h2d_abs_rpow_diff_le_quarter`), а n = 0-член — отдельно
   (≤ a^{−2}); итоговая суммируемая мажоранта `h2dBound a n = (a^{-2} + 8a)·(n+1)^{−2}`.
3. Поточечный предел членов при s → 1⁺ — из непрерывности x ↦ c^x (c > 0) в 1
   (`Real.hasStrictDerivAt_const_rpow`), перенос ℂ ↔ ℝ — через `Complex.ofReal_cpow`,
   `Complex.ofReal_inv`, `Complex.norm_real`.
4. Результат: `H2D.h2d_limit_gt` — Tendsto разности дзет вдоль 𝓝[>] 1 к
   `∑' n, h2dDiff a 1 n` (n = 0-член равен 1/(a:ℂ) − 1/(0:ℂ) = 1/a, n ≥ 1-члены — 1/(n+a) − 1/n;
   классическая форма 1/a + Σ_{n≥1}[...] — см. `h2d_value_unfolded`).

Замечание для H2e/glueGoal: это ровно «предельный обмен» H2d; ряд-представления (H2a)
покрыты для a ∈ [0,1] леммами hasSum_hurwitzZeta_of_one_lt_re + hurwitzZeta_zero; сборка
константного члена −ψ(a) (H2) остаётся задачей отождествления присвоенного значения
`hurwitzZeta a 1` (см. hurwitz_s1.lean §5 [B]).
-/

noncomputable section

open scoped Topology
open Filter Set
open Complex

namespace H2D

-- =====================================================================
-- §1. #CHECK-ПРОТОКОЛ (все имена компилируются; mathlib @5aedf732)
-- =====================================================================
#check tendsto_tsum_of_dominated_convergence
#check continuous_tsum
#check HurwitzZeta.hasSum_hurwitzZeta_of_one_lt_re
#check HurwitzZeta.hurwitzZeta_zero
#check riemannZeta
#check Real.summable_nat_pow_inv
#check summable_nat_add_iff
#check exists_deriv_eq_slope
#check Real.hasStrictDerivAt_const_rpow
#check Real.differentiableAt_rpow_const_of_ne
#check Real.differentiableOn_rpow_const
#check Real.deriv_rpow_const
#check Real.rpow_neg
#check Real.rpow_one
#check Real.rpow_natCast
#check Real.rpow_nonneg
#check Real.rpow_le_rpow_of_nonpos
#check Real.rpow_le_one_of_one_le_of_nonpos
#check Real.rpow_le_rpow_left_iff_of_base_lt_one
#check Complex.ofReal_cpow
#check Complex.cpow_one
#check Complex.norm_real
#check Complex.ofReal_inv
#check Complex.ofReal_sub
#check Real.norm_eq_abs

-- =====================================================================
-- §2. ОПРЕДЕЛЕНИЯ
-- =====================================================================

/-- Разностный член ряда (комплексный, n ≥ 0; n = 0-член равен 1/(a^s) − 1/(0^s) = a^{−s}):
`1/((n+a)^s) − 1/(n^s)`, показатель — вещественный s, поднятый в ℂ. -/
def h2dDiff (a : ℝ) (s : ℝ) (n : ℕ) : ℂ :=
  (1 : ℂ) / (((↑n : ℝ) + a : ℝ) : ℂ) ^ (s : ℂ) -
    (1 : ℂ) / (((↑n : ℝ) : ℂ) ^ (s : ℂ))

/-- Вещественное представление того же члена: `((n+a)^s)⁻¹ − (n^s)⁻¹` (корректно и при
n = 0: (0)^s = 0 для s ≠ 0, т.е. член равен (a^s)⁻¹ − 0). -/
def h2dDiffReal (a : ℝ) (s : ℝ) (n : ℕ) : ℝ :=
  (((↑n : ℝ) + a : ℝ) ^ s)⁻¹ - ((↑n : ℝ) ^ s)⁻¹

/-- Суммируемая мажоранта: `(a^{−2} + 8a)·(n+1)^{−2}` (n = 0-член ≤ a^{−2} ≤ a^{−2} + 8a;
n ≥ 1-член ≤ 2a·n^{−2} ≤ 8a·(n+1)^{−2} ≤ (a^{−2} + 8a)·(n+1)^{−2}). -/
def h2dBound (a : ℝ) (n : ℕ) : ℝ :=
  (((a : ℝ) ^ 2)⁻¹ + 8 * a) * (((↑(n + 1) : ℝ) ^ 2)⁻¹)

-- =====================================================================
-- §3. ВЕЩЕСТВЕННАЯ ОЦЕНКА (Лагранж на ℝ для x ↦ x^{−s})
-- =====================================================================

/-- Лагранж на [x, x+a] для f(y) = y^{−s}: |(x+a)^{−s} − x^{−s}| ≤ s·a·x^{−s−1}
(1 ≤ s, 0 < a, 1 ≤ x). -/
lemma h2d_abs_rpow_diff_mvt {s a : ℝ} (hs1 : 1 ≤ s) (ha0 : 0 < a) {x : ℝ} (hx1 : 1 ≤ x) :
    |(x + a) ^ (-s) - x ^ (-s)| ≤ s * a * x ^ (-s - 1) := by
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  have hlt : x < x + a := by linarith
  have hcont : ContinuousOn (fun y : ℝ => y ^ (-s)) (Icc x (x + a)) := by
    intro y hy
    have hy0 : 0 < y := lt_of_lt_of_le hx0 hy.1
    have hyne : y ≠ 0 := by
      rintro rfl
      linarith
    exact (Real.differentiableAt_rpow_const_of_ne (-s) hyne).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ (fun y : ℝ => y ^ (-s)) (Ioo x (x + a)) := by
    refine (Real.differentiableOn_rpow_const (-s)).mono ?_
    intro y hy
    have hy0 : 0 < y := lt_of_lt_of_le hx0 (le_of_lt hy.1)
    rintro hyeq
    simp at hyeq
    linarith
  rcases exists_deriv_eq_slope (fun y : ℝ => y ^ (-s)) hlt hcont hdiff with ⟨c, hcmem, hc⟩
  have hc' : (x + a) ^ (-s) - x ^ (-s) = a * deriv (fun y : ℝ => y ^ (-s)) c := by
    have hba : (x + a) - x = a := by ring
    have hmain : deriv (fun y : ℝ => y ^ (-s)) c = ((x + a) ^ (-s) - x ^ (-s)) / a := by
      simpa [hba] using hc
    rw [hmain]
    field_simp [ha0.ne']
  have hc0 : 0 < c := lt_of_lt_of_le hx0 (le_of_lt hcmem.1)
  have hcx : x ≤ c := le_of_lt hcmem.1
  calc
    |(x + a) ^ (-s) - x ^ (-s)| = |a * deriv (fun y : ℝ => y ^ (-s)) c| := by rw [hc']
    _ = a * |deriv (fun y : ℝ => y ^ (-s)) c| := by rw [abs_mul, abs_of_pos ha0]
    _ = a * s * c ^ (-s - 1) := by
      rw [Real.deriv_rpow_const c (-s)]
      rw [abs_mul, abs_neg]
      rw [abs_of_pos (by linarith : (0 : ℝ) < s)]
      rw [abs_of_nonneg (Real.rpow_nonneg (le_of_lt hc0) (-s - 1))]
      ring
    _ ≤ a * s * x ^ (-s - 1) := by
      have hmono : c ^ (-s - 1) ≤ x ^ (-s - 1) :=
        Real.rpow_le_rpow_of_nonpos hx0 hcx (by linarith : -s - 1 ≤ 0)
      exact mul_le_mul_of_nonneg_left hmono (mul_nonneg ha0.le (by linarith))
    _ = s * a * x ^ (-s - 1) := by ring

/-- Уточнение при s ≤ 2: |(x+a)^{−s} − x^{−s}| ≤ 2a·x^{−2} (1 ≤ x). -/
lemma h2d_abs_rpow_diff_le_quarter {s a : ℝ} (hs1 : 1 ≤ s) (hs2 : s ≤ 2) (ha0 : 0 < a)
    {x : ℝ} (hx1 : 1 ≤ x) :
    |(x + a) ^ (-s) - x ^ (-s)| ≤ 2 * a * x ^ (-2 : ℝ) := by
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  have h0 : 0 ≤ s * a := mul_nonneg (by linarith) ha0.le
  calc
    |(x + a) ^ (-s) - x ^ (-s)| ≤ s * a * x ^ (-s - 1) := h2d_abs_rpow_diff_mvt hs1 ha0 hx1
    _ ≤ s * a * x ^ (-2 : ℝ) := by
      have hsplit : x ^ (-s - 1) = x ^ (-2 : ℝ) * x ^ (1 - s) := by
        rw [← Real.rpow_add hx0]
        congr 1
        ring
      rw [hsplit]
      have hxpow1 : x ^ (1 - s) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith)
      calc
        s * a * (x ^ (-2 : ℝ) * x ^ (1 - s)) ≤ s * a * (x ^ (-2 : ℝ) * 1) := by
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hxpow1 (Real.rpow_nonneg hx0.le (-2 : ℝ))) h0
        _ = s * a * x ^ (-2 : ℝ) := by ring
    _ ≤ 2 * a * x ^ (-2 : ℝ) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs2 ha0.le)
        (Real.rpow_nonneg hx0.le (-2 : ℝ))

/-- Элементарное сравнение (x²)⁻¹ ≤ 4·((x+1)²)⁻¹ для x ≥ 1 (нужно для перехода
2a·n^{−2} ≤ 8a·(n+1)^{−2}). -/
lemma h2d_inv_sq_rel {x : ℝ} (hx1 : 1 ≤ x) : (x ^ 2)⁻¹ ≤ 4 * (((x + 1) ^ 2)⁻¹) := by
  have hsq1 : 0 < (x + 1) ^ 2 := sq_pos_of_ne_zero (by nlinarith : x + 1 ≠ 0)
  have hlin : x + 1 ≤ 2 * x := by nlinarith
  have hnonneg : 0 ≤ x + 1 := by nlinarith
  have hpow : (x + 1) ^ 2 ≤ (2 * x) ^ 2 := pow_le_pow_left₀ hnonneg hlin 2
  have hsq2 : 0 < (2 * x) ^ 2 := sq_pos_of_ne_zero (by nlinarith : 2 * x ≠ 0)
  have hstep : ((2 * x) ^ 2)⁻¹ ≤ ((x + 1) ^ 2)⁻¹ := (inv_le_inv₀ hsq2 hsq1).2 hpow
  calc
    (x ^ 2)⁻¹ = 4 * (((2 * x) ^ 2)⁻¹) := by
      have hxne : x ≠ 0 := by nlinarith
      rw [show (2 * x) ^ 2 = 4 * x ^ 2 by ring]
      field_simp [hxne]
    _ ≤ 4 * (((x + 1) ^ 2)⁻¹) := by
      exact mul_le_mul_of_nonneg_left hstep (by norm_num)

-- =====================================================================
-- §4. МОСТ ℂ ↔ ℝ ДЛЯ ЧЛЕНОВ
-- =====================================================================

/-- Комплексный член — это поднятие вещественного: `h2dDiff a s n = ↑(h2dDiffReal a s n)`. -/
lemma h2dDiff_eq_ofReal {a s : ℝ} (ha0 : 0 < a) (n : ℕ) :
    h2dDiff a s n = (h2dDiffReal a s n : ℂ) := by
  unfold h2dDiff h2dDiffReal
  have hx1 : 0 ≤ (↑n : ℝ) + a := add_nonneg (Nat.cast_nonneg n) ha0.le
  have hx2 : 0 ≤ (↑n : ℝ) := Nat.cast_nonneg n
  have h1 : (1 : ℂ) / (((↑n : ℝ) + a : ℝ) : ℂ) ^ (s : ℂ) =
      (((((↑n : ℝ) + a : ℝ) ^ s)⁻¹ : ℝ) : ℂ) := by
    rw [one_div, ← Complex.ofReal_cpow hx1 s, ← Complex.ofReal_inv]
  have h2 : (1 : ℂ) / (((↑n : ℝ) : ℂ) ^ (s : ℂ)) = ((((↑n : ℝ) ^ s)⁻¹ : ℝ) : ℂ) := by
    rw [one_div, ← Complex.ofReal_cpow hx2 s, ← Complex.ofReal_inv]
  rw [h1, h2, ← Complex.ofReal_sub]

/-- Норма комплексного члена равна модулю вещественного. -/
lemma h2d_norm_eq_abs {a s : ℝ} (ha0 : 0 < a) (n : ℕ) :
    ‖h2dDiff a s n‖ = |h2dDiffReal a s n| := by
  rw [h2dDiff_eq_ofReal ha0 n, Complex.norm_real, Real.norm_eq_abs]

-- =====================================================================
-- §5. МАЖОРАНТА (n ≥ 1 — Лагранж; n = 0 — отдельно) И ЕЁ СУММИРУЕМОСТЬ
-- =====================================================================

/-- Суммируемость `(n+1)^{−2}`. -/
lemma h2d_summable_shift_sq : Summable (fun n : ℕ => (((↑(n + 1) : ℝ) ^ 2)⁻¹)) := by
  exact (summable_nat_add_iff (G := ℝ) (f := fun k : ℕ => ((k : ℝ) ^ 2)⁻¹) 1).2
    (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < (2 : ℕ)))

/-- Суммируемость мажоранты. -/
lemma h2d_summable_bound (a : ℝ) : Summable (h2dBound a) := by
  unfold h2dBound
  exact Summable.mul_left (((a : ℝ) ^ 2)⁻¹ + 8 * a) h2d_summable_shift_sq

/-- Оценка n = 0-члена: |1/(a^s) − 1/(0^s)| ≤ a^{−2} при a ∈ (0,1], s ∈ [1,2]. -/
lemma h2d_diff_zero_bound {a s : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) (hs1 : 1 ≤ s) (hs2 : s ≤ 2) :
    |h2dDiffReal a s 0| ≤ ((a : ℝ) ^ 2)⁻¹ := by
  have hsne : s ≠ 0 := (by linarith : (0 : ℝ) < s).ne'
  have hz0 : (((0 : ℝ) ^ s)⁻¹) = 0 := by
    rw [Real.zero_rpow hsne, inv_zero]
  unfold h2dDiffReal
  have hb : (((↑(0 : ℕ) : ℝ) + a : ℝ)) = a := by rw [Nat.cast_zero, zero_add]
  have hz : (((↑(0 : ℕ) : ℝ) ^ s)⁻¹) = 0 := by simpa using hz0
  rw [hb, hz, sub_zero]
  have hnonneg : 0 ≤ ((a : ℝ) ^ s)⁻¹ := inv_nonneg.mpr (Real.rpow_nonneg ha0.le s)
  rw [abs_of_nonneg hnonneg]
  -- (a^s)⁻¹ ≤ (a²)⁻¹: a ≤ 1, s ≤ 2
  have ha2 : (a : ℝ) ^ 2 ≤ (a : ℝ) ^ s := by
    by_cases haeq : a = 1
    · rw [haeq]
      simp [Real.one_rpow]
    · have ha1lt : a < 1 := lt_of_le_of_ne ha1 haeq
      have hle : (a : ℝ) ^ (2 : ℝ) ≤ (a : ℝ) ^ s :=
        (Real.rpow_le_rpow_left_iff_of_base_lt_one ha0 ha1lt).2 hs2
      simpa [Real.rpow_natCast] using hle
  have ha2pos : 0 < (a : ℝ) ^ 2 := sq_pos_of_ne_zero ha0.ne'
  exact (inv_le_inv₀ (Real.rpow_pos_of_pos ha0 s) ha2pos).2 ha2

/-- Главная мажорантная лемма: ‖h2dDiff a s n‖ ≤ h2dBound a n для s ∈ [1,2]. -/
lemma h2d_norm_bound {a s : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) (hs1 : 1 ≤ s) (hs2 : s ≤ 2) :
    ∀ n : ℕ, ‖h2dDiff a s n‖ ≤ h2dBound a n := by
  intro n
  rw [h2d_norm_eq_abs ha0 n]
  cases n with
  | zero =>
      have h0 : |h2dDiffReal a s 0| ≤ ((a : ℝ) ^ 2)⁻¹ := h2d_diff_zero_bound ha0 ha1 hs1 hs2
      unfold h2dBound
      simp
      exact le_trans h0 (by nlinarith [ha0] : ((a : ℝ) ^ 2)⁻¹ ≤ ((a : ℝ) ^ 2)⁻¹ + 8 * a)
  | succ m =>
      have hx1 : (1 : ℝ) ≤ (↑(m + 1) : ℝ) := by
        exact_mod_cast (show (1 : ℕ) ≤ m + 1 by omega)
      have hxpow : (↑(m + 1) : ℝ) ^ (-2 : ℝ) = (((↑(m + 1) : ℝ) ^ 2)⁻¹) := by
        rw [Real.rpow_neg (by positivity : 0 ≤ (↑(m + 1) : ℝ))]
        simp
      have hmain : |h2dDiffReal a s (m + 1)| ≤ 2 * a * (((↑(m + 1) : ℝ) ^ 2)⁻¹) := by
        unfold h2dDiffReal
        have hrew1 : ((((↑(m + 1) : ℝ) + a : ℝ) ^ s)⁻¹) = ((↑(m + 1) : ℝ) + a : ℝ) ^ (-s) := by
          rw [← Real.rpow_neg (by positivity : 0 ≤ ((↑(m + 1) : ℝ) + a : ℝ))]
        have hrew2 : (((↑(m + 1) : ℝ) ^ s)⁻¹) = (↑(m + 1) : ℝ) ^ (-s) := by
          rw [← Real.rpow_neg (by positivity : 0 ≤ (↑(m + 1) : ℝ))]
        calc
          |((((↑(m + 1) : ℝ) + a : ℝ) ^ s)⁻¹ - ((↑(m + 1) : ℝ) ^ s)⁻¹)| =
              |((↑(m + 1) : ℝ) + a : ℝ) ^ (-s) - (↑(m + 1) : ℝ) ^ (-s)| := by rw [hrew1, hrew2]
          _ ≤ 2 * a * (↑(m + 1) : ℝ) ^ (-2 : ℝ) := h2d_abs_rpow_diff_le_quarter hs1 hs2 ha0 hx1
          _ = 2 * a * (((↑(m + 1) : ℝ) ^ 2)⁻¹) := by rw [hxpow]
      have hb : (↑(m + 1) : ℝ) + 1 = (↑(m + 2) : ℝ) := by
        push_cast
        ring
      have hle1 : 2 * a * (((↑(m + 1) : ℝ) ^ 2)⁻¹) ≤ 8 * a * (((↑(m + 2) : ℝ) ^ 2)⁻¹) := by
        have hrel : (((↑(m + 1) : ℝ) ^ 2)⁻¹) ≤ 4 * (((↑(m + 2) : ℝ) ^ 2)⁻¹) := by
          calc
            (((↑(m + 1) : ℝ) ^ 2)⁻¹) ≤ 4 * ((((↑(m + 1) : ℝ) + 1) ^ 2)⁻¹) := h2d_inv_sq_rel hx1
            _ = 4 * (((↑(m + 2) : ℝ) ^ 2)⁻¹) := by rw [hb]
        calc
          2 * a * (((↑(m + 1) : ℝ) ^ 2)⁻¹) ≤ 2 * a * (4 * (((↑(m + 2) : ℝ) ^ 2)⁻¹)) := by
            exact mul_le_mul_of_nonneg_left hrel (by positivity : 0 ≤ 2 * a)
          _ = 8 * a * (((↑(m + 2) : ℝ) ^ 2)⁻¹) := by ring
      have hle2 : 8 * a * (((↑(m + 2) : ℝ) ^ 2)⁻¹) ≤ h2dBound a (m + 1) := by
        unfold h2dBound
        exact mul_le_mul_of_nonneg_right
          (by nlinarith [inv_nonneg.mpr (sq_nonneg (a : ℝ))] : 8 * a ≤ ((a : ℝ) ^ 2)⁻¹ + 8 * a)
          (by positivity : 0 ≤ (((↑(m + 2) : ℝ) ^ 2)⁻¹))
      exact le_trans (le_trans hmain hle1) hle2

-- =====================================================================
-- §6. ПОТОЧЕЧНЫЕ ПРЕДЕЛЫ ПРИ s → 1⁺
-- =====================================================================

/-- s ↦ c^s → c при s → 1 (c > 0; фильтр 𝓝[>] 1). -/
lemma h2d_tendsto_const_rpow_gt {c : ℝ} (hc0 : 0 < c) :
    Tendsto (fun s : ℝ => c ^ s) (𝓝[>] (1 : ℝ)) (𝓝 c) := by
  have h := (Real.hasStrictDerivAt_const_rpow hc0 (1 : ℝ)).hasDerivAt.continuousAt.tendsto
  have h' : Tendsto (fun s : ℝ => c ^ s) (𝓝 (1 : ℝ)) (𝓝 c) := by
    simpa [Real.rpow_one] using h
  exact h'.mono_left nhdsWithin_le_nhds

/-- Поточечный предел вещественных членов при s → 1⁺. -/
lemma h2dDiffReal_tendsto (a : ℝ) (ha0 : 0 < a) (n : ℕ) :
    Tendsto (fun s : ℝ => h2dDiffReal a s n) (𝓝[>] (1 : ℝ)) (𝓝 (h2dDiffReal a 1 n)) := by
  cases n with
  | zero =>
      -- n = 0: член = (a^s)⁻¹ − ((0)^s)⁻¹; второй кусок тождественно 0 вблизи 1
      have h1 : Tendsto (fun s : ℝ => ((a : ℝ) ^ s)⁻¹) (𝓝[>] (1 : ℝ)) (𝓝 ((a : ℝ)⁻¹)) :=
        (h2d_tendsto_const_rpow_gt ha0).inv₀ ha0.ne'
      have hz : Tendsto (fun s : ℝ => ((0 : ℝ) ^ s)⁻¹) (𝓝[>] (1 : ℝ)) (𝓝 (0 : ℝ)) := by
        refine (Filter.tendsto_congr' ?_).2 tendsto_const_nhds
        filter_upwards [self_mem_nhdsWithin] with s hs
        have hs1 : 1 < s := hs
        have hsne : s ≠ 0 := (by linarith : (0 : ℝ) < s).ne'
        rw [Real.zero_rpow hsne, inv_zero]
      have hfin := h1.sub hz
      unfold h2dDiffReal
      simpa [Real.rpow_one, Real.zero_rpow (by norm_num : (1 : ℝ) ≠ 0)] using hfin
  | succ m =>
      let u : ℝ := (↑(m + 1) : ℝ) + a
      let v : ℝ := (↑(m + 1) : ℝ)
      have hmpos : (0 : ℝ) < (↑(m + 1) : ℝ) := by
        exact_mod_cast (show (0 : ℕ) < m + 1 by omega)
      have hu0 : 0 < u := by
        dsimp [u]
        exact add_pos hmpos ha0
      have hv0 : 0 < v := by
        dsimp [v]
        exact hmpos
      have hA : Tendsto (fun s : ℝ => u ^ s) (𝓝[>] (1 : ℝ)) (𝓝 u) :=
        h2d_tendsto_const_rpow_gt hu0
      have hB : Tendsto (fun s : ℝ => v ^ s) (𝓝[>] (1 : ℝ)) (𝓝 v) :=
        h2d_tendsto_const_rpow_gt hv0
      have hAu : Tendsto (fun s : ℝ => (u ^ s)⁻¹) (𝓝[>] (1 : ℝ)) (𝓝 (u⁻¹)) :=
        hA.inv₀ hu0.ne'
      have hBv : Tendsto (fun s : ℝ => (v ^ s)⁻¹) (𝓝[>] (1 : ℝ)) (𝓝 (v⁻¹)) :=
        hB.inv₀ hv0.ne'
      have hfin := hAu.sub hBv
      dsimp [u, v] at hfin
      simpa [h2dDiffReal, Real.rpow_one] using hfin

/-- Поточечный предел комплексных членов при s → 1⁺ (нужен для Таннери). -/
lemma h2dDiff_tendsto (a : ℝ) (ha0 : 0 < a) (n : ℕ) :
    Tendsto (fun s : ℝ => h2dDiff a s n) (𝓝[>] (1 : ℝ)) (𝓝 (h2dDiff a 1 n)) := by
  have hr := h2dDiffReal_tendsto a ha0 n
  have hc : Tendsto (fun s : ℝ => (h2dDiffReal a s n : ℂ)) (𝓝[>] (1 : ℝ))
      (𝓝 ((h2dDiffReal a 1 n : ℂ))) :=
    (Complex.continuous_ofReal.tendsto _).comp hr
  have hfun : (fun s : ℝ => h2dDiff a s n) = fun s : ℝ => (h2dDiffReal a s n : ℂ) := by
    funext s
    exact h2dDiff_eq_ofReal ha0 n
  have hval : h2dDiff a 1 n = (h2dDiffReal a 1 n : ℂ) := h2dDiff_eq_ofReal ha0 n
  simpa [hfun, hval] using hc

-- =====================================================================
-- §7. ПРЕДЕЛЬНЫЙ ОБМЕН (Таннери): Σ_n h2dDiff a s n → Σ_n h2dDiff a 1 n
-- =====================================================================

/-- (H2d, ядро — теорема Таннери) обмен предела и суммы по n ≥ 0 при s → 1⁺:
`lim_s Σ_n [1/((n+a)^s) − 1/(n^s)] = Σ_n [1/((n+a)^1) − 1/(n^1)]`, мажоранта
`h2dBound a n = (a^{−2} + 8a)·(n+1)^{−2}` суммируема и не зависит от s ∈ (1,2]. -/
theorem h2d_tannery_exchange (a : ℝ) (ha0 : 0 < a) (ha1 : a ≤ 1) :
    Tendsto (fun s : ℝ => ∑' n : ℕ, h2dDiff a s n) (𝓝[>] (1 : ℝ))
      (𝓝 (∑' n : ℕ, h2dDiff a 1 n)) := by
  refine tendsto_tsum_of_dominated_convergence (f := fun s n => h2dDiff a s n)
    (g := fun n => h2dDiff a 1 n) (bound := h2dBound a) (h2d_summable_bound a)
    (fun n => h2dDiff_tendsto a ha0 n) ?_
  filter_upwards [self_mem_nhdsWithin,
    (show Set.Iio (2 : ℝ) ∈ 𝓝[>] (1 : ℝ) from nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2)))]
    with s hs_gt hs_lt n
  exact h2d_norm_bound ha0 ha1 (le_of_lt hs_gt) (le_of_lt hs_lt) n

-- =====================================================================
-- §8. СВЯЗЬ С ДЗЕТА-ФУНКЦИЯМИ (hasSum-представления для Re s > 1)
-- =====================================================================

/-- Согласование баз: (↑n : ℂ) + (a : ℂ) = (((↑n : ℝ) + a : ℝ) : ℂ). -/
lemma h2d_nat_add_ofReal (n : ℕ) (a : ℝ) : ((↑n : ℂ) + (a : ℂ)) = (((↑n : ℝ) + a : ℝ) : ℂ) := by
  calc
    (↑n : ℂ) + (a : ℂ) = (((↑n : ℝ) : ℂ) + (a : ℂ)) := by rw [← Complex.ofReal_natCast]
    _ = (((↑n : ℝ) + a : ℝ) : ℂ) := by rw [← Complex.ofReal_add]

/-- Согласование баз: (↑n : ℂ) = ((↑n : ℝ) : ℂ). -/
lemma h2d_nat_ofReal (n : ℕ) : ((↑n : ℂ)) = ((↑n : ℝ) : ℂ) := by
  exact (Complex.ofReal_natCast n).symm

/-- При вещественном s > 1 разность дзет равна tsum-разностных членов. -/
lemma h2d_zeta_eq_tsum (a : ℝ) (ha0 : 0 < a) (ha1 : a ≤ 1) {s : ℝ} (hs1 : 1 < s) :
    HurwitzZeta.hurwitzZeta a (s : ℂ) - riemannZeta (s : ℂ) = ∑' n : ℕ, h2dDiff a s n := by
  have hsℂ : (1 : ℝ) < (s : ℂ).re := by simpa using hs1
  have hA : HasSum (fun n : ℕ => (1 : ℂ) / ((↑n : ℂ) + (a : ℂ)) ^ (s : ℂ))
      (HurwitzZeta.hurwitzZeta a (s : ℂ)) :=
    HurwitzZeta.hasSum_hurwitzZeta_of_one_lt_re ⟨le_of_lt ha0, ha1⟩ hsℂ
  have hB0 : HasSum (fun n : ℕ => (1 : ℂ) / ((↑n : ℂ) + ((0 : ℝ) : ℂ)) ^ (s : ℂ))
      (HurwitzZeta.hurwitzZeta ((0 : ℝ)) (s : ℂ)) :=
    HurwitzZeta.hasSum_hurwitzZeta_of_one_lt_re (a := 0) (by simp) hsℂ
  have hB : HasSum (fun n : ℕ => (1 : ℂ) / ((↑n : ℂ) ^ (s : ℂ))) (riemannZeta (s : ℂ)) := by
    simpa [HurwitzZeta.hurwitzZeta_zero] using hB0
  have hD : HasSum (fun n : ℕ => h2dDiff a s n)
      (HurwitzZeta.hurwitzZeta a (s : ℂ) - riemannZeta (s : ℂ)) := by
    have hfun : (fun n : ℕ => (((↑n : ℂ) + (a : ℂ)) ^ (s : ℂ))⁻¹ -
        (((↑n : ℂ) ^ (s : ℂ))⁻¹)) = fun n : ℕ => h2dDiff a s n := by
      funext n
      unfold h2dDiff
      rw [one_div, one_div, ← h2d_nat_add_ofReal n a, ← h2d_nat_ofReal n]
    simpa [hfun] using hA.sub hB
  exact hD.tsum_eq.symm

/-- (H2d, главная теорема) lim_{s→1⁺} [ζ(s,a) − ζ(s)] = ∑' n, h2dDiff a 1 n
(n = 0-член ряда в пределе равен 1/(a:ℂ) − 1/(0:ℂ) = 1/a, n ≥ 1-члены — 1/(n+a) − 1/n;
0 < a ≤ 1). -/
theorem h2d_limit_gt (a : ℝ) (ha0 : 0 < a) (ha1 : a ≤ 1) :
    Tendsto (fun s : ℝ => (HurwitzZeta.hurwitzZeta a (s : ℂ) - riemannZeta (s : ℂ)))
      (𝓝[>] (1 : ℝ)) (𝓝 (∑' n : ℕ, h2dDiff a 1 n)) := by
  have heq : (fun s : ℝ => (HurwitzZeta.hurwitzZeta a (s : ℂ) - riemannZeta (s : ℂ))) =ᶠ[𝓝[>] (1 : ℝ)]
      (fun s : ℝ => ∑' n : ℕ, h2dDiff a s n) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact h2d_zeta_eq_tsum a ha0 ha1 hs
  exact (Filter.tendsto_congr' heq).2 (h2d_tannery_exchange a ha0 ha1)

/-- Значение предела в «развёрнутой» форме: явно выписанный n = 0-член 1/a и
обычные обратные (без cpow) при n ≥ 1:
`∑' n, h2dDiff a 1 n = 1/a + ∑' n, (1/((n+1)+a) − 1/(n+1))`. -/
lemma h2d_value_unfolded (a : ℝ) (ha0 : 0 < a) (ha1 : a ≤ 1) :
    (∑' n : ℕ, h2dDiff a 1 n) =
      (1 : ℂ) / (a : ℂ) + ∑' n : ℕ, ((1 : ℂ) / (((↑(n + 1) : ℝ) + a : ℝ) : ℂ) -
        (1 : ℂ) / ((↑(n + 1) : ℝ) : ℂ)) := by
  have hsum0 : Summable (fun n : ℕ => h2dDiff a 1 n) :=
    (h2d_summable_bound a).of_norm_bounded (fun n => h2d_norm_bound ha0 ha1 le_rfl (by norm_num : (1 : ℝ) ≤ 2) n)
  rw [hsum0.tsum_eq_zero_add]
  simp [h2dDiff, Complex.cpow_one, add_comm]

end H2D
