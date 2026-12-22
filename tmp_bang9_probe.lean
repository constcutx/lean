import Mathlib
import zsigmondy_bang9

-- Служебный probe компоненты 9: сверка API mathlib, использованного в Ш2.
-- (Содержательные проверки — в zsigmondy_bang9.lean и tmp_bang9_audit.lean.)

#check @ZMod.orderOf_dvd_card_sub_one
#check @ZMod.intCast_zmod_eq_zero_iff_dvd
#check @ZMod.natCast_eq_zero_iff
#check @ZMod.natCast_eq_natCast_iff'
#check @IsPrimitiveRoot.iff_orderOf
#check @IsPrimitiveRoot.isRoot_cyclotomic
#check @Polynomial.isRoot_cyclotomic_iff
#check @IsOfFinOrder.orderOf_pow
#check @MvPolynomial.eval_expand
#check @MvPolynomial.eval_map
#check @MvPolynomial.eval₂_comp
#check @Nat.gcd_eq_right
#check @Nat.Prime.coprime_iff_not_dvd
#check @Nat.Coprime.gcd_eq_one
#check @div_eq_one_iff_eq
#check @orderOf_eq_one_iff
#check @orderOf_eq_prime
#check @orderOf_eq_prime_pow
#check @Nat.exists_prime_and_dvd
#check @Nat.div_mul_cancel
#check @Nat.div_lt_self
#check @Nat.div_dvd_of_dvd
#check @Int.natCast_dvd_natCast
#check @Nat.Prime.not_dvd_one
#check @orderOf_pow_dvd

-- Витрина API: мост Ш2 доступен после импорта.
#check @ZsigmondyBang9.dvd_eval_cyclotomic₂_iff_orderOf
#check @ZsigmondyBang9.dvd_eval_cyclotomic₂_one_iff
