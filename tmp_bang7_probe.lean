import zsigmondy_bang7

-- Проверочный файл компоненты 7 (Ш1): API слоя `cyclotomic₂` и его связи.

open ZsigmondyBang7

#check @ZsigmondyBang7.cyclotomic₂
#check @ZsigmondyBang7.isHomogeneous_cyclotomic₂
#check @ZsigmondyBang7.cyclotomic₂_ne_zero
#check @ZsigmondyBang7.map_cyclotomic₂
#check @ZsigmondyBang7.eval₂_cyclotomic₂_one
#check @ZsigmondyBang7.eval_cyclotomic₂_one
#check @ZsigmondyBang7.eval_cyclotomic₂
#check @ZsigmondyBang7.prod_cyclotomic₂_eq_X_pow_sub
#check @ZsigmondyBang7.eval_prod_cyclotomic₂
#check @ZsigmondyBang7.cyclotomic₂_dvd_X_pow_sub
#check @ZsigmondyBang7.eval_cyclotomic₂_dvd
#check @ZsigmondyBang7.cyclotomic₂_zero
#check @ZsigmondyBang7.cyclotomic₂_one
#check @ZsigmondyBang7.cyclotomic₂_two
#check @ZsigmondyBang7.cyclotomic₂_three
#check @ZsigmondyBang7.cyclotomic₂_four
#check @ZsigmondyBang7.cyclotomic₂_prime
#check @ZsigmondyBang7.cyclotomic₂_prime_pow_succ
#check @ZsigmondyBang7.cyclotomic₂_five
#check @ZsigmondyBang7.cyclotomic₂_six
#check @ZsigmondyBang7.prod_cyclotomic_eval_eq

-- Витрины как проверки ядром (rc=0):
example : MvPolynomial.eval ![(2 : ℤ), 1] (cyclotomic₂ 3 ℤ) = 7 := demo_three_two_one
example : MvPolynomial.eval ![(2 : ℤ), 1] (cyclotomic₂ 6 ℤ) = 3 := demo_six_two_one
example : (∏ d ∈ (6 : ℕ).divisors,
    MvPolynomial.eval ![(2 : ℤ), 1] (cyclotomic₂ d ℤ)) = 63 := demo_prod_six
example : (5 : ℤ) ∣ 2 ^ 4 - 1 := demo_dvd_four
example : (13 : ℤ) ∣ 3 ^ 3 - 1 := demo_dvd_three
example : (cyclotomic₂ 4 ℤ).IsHomogeneous 2 := demo_isHomogeneous
