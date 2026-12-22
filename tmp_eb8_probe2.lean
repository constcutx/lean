import k2p_th3_close2

example : (8 : ZMod 8) = 0 := by decide

-- chi8_eq v5
example (t a : ℕ) :
    ZMod.χ₈ (((8 * t + a : ℕ) : ℤ)) = ZMod.χ₈ ((a : ℕ) : ℤ) := by
  have harg : ((((8 * t + a : ℕ) : ℤ)) : ZMod 8) = ((((a : ℕ) : ℤ)) : ZMod 8) := by
    rw [Int.cast_natCast, Int.cast_natCast]
    push_cast
    have h8 : (8 : ZMod 8) = 0 := by decide
    rw [h8, zero_mul, zero_add]
  exact congrArg ZMod.χ₈ harg

example : ZMod.χ₈ (((0 : ℕ) : ℤ)) = 0 := by
  rw [Int.cast_natCast, ZMod.χ₈_nat_eq_if_mod_eight]; norm_num
example : ZMod.χ₈ (((3 : ℕ) : ℤ)) = -1 := by
  rw [Int.cast_natCast, ZMod.χ₈_nat_eq_if_mod_eight]; norm_num
example : ZMod.χ₈ (((7 : ℕ) : ℤ)) = 1 := by
  rw [Int.cast_natCast, ZMod.χ₈_nat_eq_if_mod_eight]; norm_num
