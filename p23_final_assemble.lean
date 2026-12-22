import p23_final_tmp
import p23_cube_tmp
import p23_primes_tmp

-- ============================================================================
-- p23_final_assemble.lean : ФИНАЛЬНАЯ СБОРКА теоремы A2.
-- classNumber K23 = 3 — БЕЗ каких-либо гипотез.
--
-- Ингредиенты (все rc=0, 0 sorry):
--   p23_final_tmp   (каркас + Минковский): classNumber_eq_three_of_primes
--                    берёт h2, h3 (перечисления), hQ3inv, hQ3b (классы Q3),
--                    hP2cube ([P2]³ = 1);
--   p23_cube_tmp    (куб): mk0_P2_pow_three_eq_one : (mk0 ⟨P2, _⟩) ^ 3 = 1 = hP2cube;
--   p23_primes_tmp  (перечисление): primesOver_two_eq / primesOver_three_eq
--                    (h2/h3), mk0_Q3_inv_P2 ([Q3KD] = c2⁻¹ = hQ3inv),
--                    mk0_Q3b_in_or_inv (hQ3b).
-- ============================================================================

open scoped Polynomial NumberField Matrix nonZeroDivisors
open Polynomial

noncomputable section

namespace WitnessP23

/-- A2: число классов идеалов K23 = ℚ(√−23) равно 3. Полное доказательство:
    Минковский (норма < 4), перечисление простых над 2 и 3 (Kummer–Dedekind),
    порядок [P2] = 3 через P2³ = (2−ω) главный. -/
theorem classNumber_K23_eq_three : NumberField.classNumber K23 = 3 := by
  have hQ3inv' : cQ3 = c2⁻¹ := by
    simpa [cQ3, c2] using mk0_Q3_inv_P2
  have hQ3b' : cQ3b = c2 ∨ cQ3b = c2⁻¹ := by
    simpa [cQ3b, c2] using mk0_Q3b_in_or_inv
  have hP2cube' : c2 ^ 3 = 1 := by
    simpa [c2] using mk0_P2_pow_three_eq_one
  exact classNumber_eq_three_of_primes primesOver_two_eq primesOver_three_eq
    hQ3inv' hQ3b' hP2cube'

end WitnessP23
