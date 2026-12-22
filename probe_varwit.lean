import Mathlib
import variance_th2

noncomputable section

open scoped BigOperators

namespace VarianceProbe

example : ConvS3Real.r3_d 37 3 5 = 1 := by decide

example : VarianceStart.variance 18 (ConvS3Real.r3_d 37 3) = 8 / 9 := by decide

example : VarianceStart.variance 36 (ConvS3Real.r3_d 37 2) = 1 / 4 := by decide

example : VarianceStart.variance 18 (ConvS3Real.r3_d 37 4) = 49 / 36 := by decide

example : VarianceStart.digitSumSq 18 (ConvS3Real.r3_d 37 4) = 65 := by decide

example : orderOf (2 : ZMod 37) = 36 := by
  rw [orderOf_eq_iff (by norm_num : 0 < 36)]
  constructor
  · decide
  · intro m hm hm0
    interval_cases m <;> decide

example : orderOf (3 : ZMod 37) = 18 := by
  rw [orderOf_eq_iff (by norm_num : 0 < 18)]
  constructor
  · decide
  · intro m hm hm0
    interval_cases m <;> decide

example : orderOf (4 : ZMod 37) = 18 := by
  rw [orderOf_eq_iff (by norm_num : 0 < 18)]
  constructor
  · decide
  · intro m hm hm0
    interval_cases m <;> decide

example : VarianceStart.T 4 37 = 5 / 4 := by decide

example : VarianceStart.T 3 37 = 2 / 3 := by decide

example : VarianceStart.T 2 37 = 1 / 4 := by decide

end VarianceProbe
