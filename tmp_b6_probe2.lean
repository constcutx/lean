import berndt_pilot5

open scoped BigOperators

#check @OctalQuarter.gamma_eight_four_3mod8
#check @OctalQuarter.gamma_eight_four_7mod8
#check @OctalQuarter.gamma_ten_five_3mod8
#check @OctalQuarter.gamma_ten_five_7mod8
#check @OctalQuarter.chi_two_eq_neg_one_of_mod8_three
#check @OctalSpike.chiP_isQuadratic
#check @MulChar.one_apply
#check @MulChar.map_nonunit
#check @MulChar.apply_eq_zero_iff
#check @legendreSym.sq_one
#check @Finset.sum_filter
#check @Finset.sum_filter_add_sum_filter_not
#check @Finset.mul_sum
#check @Finset.sum_mul
#check @Finset.sum_sub_distrib
#check @Finset.sum_add_distrib
#check @Finset.sum_congr
#check @Nat.Prime.coprime_iff_not_dvd
#check @Nat.coprime_two_right
#check @Nat.totient

example : ZMod.χ₈ (3 : ZMod 8) = -1 := by decide
example : ZMod.χ₈ (7 : ZMod 8) = 1 := by decide
example : ZMod.χ₈ (1 : ZMod 8) = 1 := by decide
example : ZMod.χ₈ (5 : ZMod 8) = -1 := by decide
example : Nat.totient 2 = 1 := by decide
example : Nat.totient 4 = 2 := by decide
example : Nat.totient 5 = 4 := by decide
example : Nat.totient 10 = 4 := by decide

example (p : ℕ) (hp8 : p % 8 = 3) : ((p : ℕ) : ZMod 8) = 3 := by
  rw [ZMod.natCast_eq_natCast_iff']
  rw [hp8]
  norm_num

example (p : ℕ) [Fact p.Prime] (hp3 : p % 4 = 3) : (p : ℕ) ≠ 2 := by
  rintro rfl
  norm_num at hp3
