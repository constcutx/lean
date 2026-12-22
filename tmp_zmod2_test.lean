import Mathlib

example : (2 : ZMod 2) = 0 := by simpa using ZMod.natCast_self 2

example : (-1 : ZMod 2) = 1 := by
  have h2 : (2 : ZMod 2) = 0 := by simpa using ZMod.natCast_self 2
  rw [neg_eq_iff_add_eq_zero]
  have h : (1 : ZMod 2) + 1 = 2 := by ring
  rw [h, h2]

example (x : ZMod 2) : x + x = 0 := by
  have h2 : (2 : ZMod 2) = 0 := by simpa using ZMod.natCast_self 2
  calc x + x = 2 * x := by ring
    _ = 0 := by rw [h2, zero_mul]
