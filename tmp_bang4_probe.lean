-- Проверочный файл-пробник компонента 4 (ZIGMONDY-4).
-- Запуск: python3 ath/lean/m2_compile.py tmp_bang4_probe.lean
import zsigmondy_bang4

open ZsigmondyBang ZsigmondyBang2 ZsigmondyBang4

-- Точные сигнатуры ключевых деклараций:
#check @ZsigmondyBang4.exists_primitivePrimeDivisor_mul_lt
#check @ZsigmondyBang4.exists_primitivePrimeDivisor_mul
#check @ZsigmondyBang4.exists_primitivePrimeDivisor_of_prime_pow_or_mul
#check @ZsigmondyBang4.odd_geom_sum
#check @ZsigmondyBang4.dvd_of_dvd_mul_prime_of_not_dvd
#check @ZsigmondyBang4.s_mul_pow_le_pow_of_prime_lt

-- Главная теорема в действии на конкретных n (без приведения свидетеля):
example : ∃ q, IsPrimitivePrimeDivisor 7 10 q := bang_ten 7 (by norm_num)
example : ∃ q, IsPrimitivePrimeDivisor 3 6 q := bang_six 3 (by norm_num)
example : ∃ q, IsPrimitivePrimeDivisor 2 14 q := bang_fourteen 2 (by norm_num)

-- Исключение (2, 6) подтверждено независимо (пилот):
example : ¬ ∃ q, IsPrimitivePrimeDivisor 2 6 q := no_primitive_two_six

-- Свидетель из нового семейства:
example : IsPrimitivePrimeDivisor 2 10 11 := witness_two_ten_eleven

-- Объединение семейств:
example : ∃ q, IsPrimitivePrimeDivisor 3 15 q :=
  exists_primitivePrimeDivisor_of_prime_pow_or_mul (a := 3) (n := 15) (by norm_num)
    (Or.inr ⟨3, 5, by norm_num, by norm_num, by norm_num, rfl, by rintro ⟨h, -⟩; norm_num at h⟩)

-- Свидетельство нового механизма: U(2,3,5) = 4681 и v_31(U) = 1.
example : (∑ i ∈ Finset.range 5, ((2 : ℕ) ^ 3) ^ i) = 4681 := demo_U_two_three_five
example : padicValNat 7 (∑ i ∈ Finset.range 7, ((2 : ℕ) ^ 3) ^ i) = 1 := demo_v_seven_U
