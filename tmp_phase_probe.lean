import Mathlib
import ramanujan_dft

open scoped BigOperators

example (P : ℕ) [Fact P.Prime] : NeZero P := inferInstance

#check @ZMod.card_units
#check @pow_injOn_Iio_orderOf
#check @IsCyclic.image_range_orderOf
#check @Subgroup.eq_top_of_card_eq
#check @Nat.card_zpowers
#check @Nat.Iio_eq_range
#check @Units.coeHom
#check @Units.val_pow_eq_pow_val
#check @Units.val_mkOfMulEqOne
#check @Units.mkOfMulEqOne
#check @AddChar.sum_eq_zero_of_ne_one
#check @ZMod.isPrimitive_stdAddChar
#check @AddChar.IsPrimitive.zmod_char_eq_one_iff
#check @AddChar.sum_mulShift
#check @ZMod.isUnit_iff_coprime
#check @isUnit_iff_ne_zero
#check @Finset.sum_image
#check @IsUnit.unit_spec
#check @orderOf_injective
#check @pow_orderOf_eq_one
#check @orderOf_dvd_iff_pow_eq_one
#check @RamanujanDFT.cU
#check @RamanujanDFT.sum_units_eq_sum_indicator
#check @IsUnit.of_mul_eq_one
#check @AddChar.sum_eq_card_of_eq_one
#check @Finset.sum_erase
#check @Finset.sum_filter
#check @AddChar.map_zero_eq_one
#check @AddChar.ne_one_iff
#check @ZMod.isUnit_iff
#check @ZMod.isUnit_iff_coprime
