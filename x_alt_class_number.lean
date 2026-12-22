import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

import witness_hminus
import witness_p7
import witness_p19

/-!
# x_alt_class_number.lean — ФИНАЛЬНАЯ СБОРКА (волна 6-D, res-η1)

«Вишенка» проекта: знакопеременная сумма цифр периода 1/p РАВНА
−(b+1)·classNumber(ℚ(√−p)) при b = 10, machine-checked для p = 7 и p = 19.

Сборка из трёх источников (все rc=0, без sorry):
  • WitnessHminus.wh_main7 / wh_main19 — X_{T/2} = −(10+1)·h₋(p), где
    h₋(p) := −(1/p)·Σ_{a=0}^{p−1} (a/p)·a — сумма Дирихле (h₋ = h(−p)),
    с численными значениями wh_hminus7 = 1, wh_hminus19 = 1;
  • WitnessP7.witness7_classNumber_one  — NumberField.classNumber K7  = 1,
    K7  = ℚ[X]/(X²−X+2) ≅ ℚ(√−7)   (безусловно, граница Минковского);
  • WitnessP19.witness19_classNumber_one — NumberField.classNumber K19 = 1,
    K19 = ℚ[X]/(X²−X+5) ≅ ℚ(√−19)  (безусловно, Galois-Минковский).

Итог (цифры периодов 1/p: d7 = 142857, d19 = 052631578947368421):
  p =  7:  1−4+2−8+5−7   = −11 = −(10+1)·1 = −(b+1)·classNumber K7
  p = 19:  0−5+2−6+…+2−1 = −11 = −(10+1)·1 = −(b+1)·classNumber K19
-/

noncomputable section

namespace XAltClassNumber

/-- p = 7: X_{T/2} = Σ_{i<6} d_i·(−1)^i = −(10+1)·classNumber K7.
Сборка: wh_main7 (X = −(10+1)·h₋(7)) → wh_hminus7 (h₋(7) = 1) →
witness7_classNumber_one (classNumber K7 = 1). -/
theorem xcn_X7 :
    (∑ i ∈ Finset.range 6, (WitnessHminus.wh_d7 i : ℤ) * (WitnessHminus.wh_sgn i)) =
      -((10 + 1 : ℕ) : ℤ) * (NumberField.classNumber (WitnessP7.K7)) := by
  rw [WitnessHminus.wh_main7, WitnessHminus.wh_hminus7,
    WitnessP7.witness7_classNumber_one]
  norm_num

/-- p = 19: X_{T/2} = Σ_{i<18} d_i·(−1)^i = −(10+1)·classNumber K19.
Сборка: wh_main19 (X = −(10+1)·h₋(19)) → wh_hminus19 (h₋(19) = 1) →
witness19_classNumber_one (classNumber K19 = 1). -/
theorem xcn_X19 :
    (∑ i ∈ Finset.range 18, (WitnessHminus.wh_d19 i : ℤ) * (WitnessHminus.wh_sgn i)) =
      -((10 + 1 : ℕ) : ℤ) * (NumberField.classNumber (WitnessP19.K19)) := by
  rw [WitnessHminus.wh_main19, WitnessHminus.wh_hminus19,
    WitnessP19.witness19_classNumber_one]
  norm_num

end XAltClassNumber
