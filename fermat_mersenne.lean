import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Fermat
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.GroupTheory.OrderOfElement

/-!
# fermat_mersenne.lean — витрины узла «Ферма и Мерсенн» (LEAN-FERMA-MERSENNE)

Численные факты о числах Ферма `F(n) = 2^(2^n) + 1` и Мерсенна `M(n) = 2^n − 1`
переведены в machine-checked вид (Lean 4 + mathlib). 0 `sorry`, 0 `axiom`,
0 `native_decide` (`decide` — ядровый редукцией, всё проверяется ядром).

## Содержание

1. `F`, `M` — определения (совпадают с `Nat.fermatNumber` / `mersenne` из mathlib).
2. Значения и простоты: F₀=3, F₁=5, F₂=17, F₃=257, F₄=65537 — простые;
   F₅ = 4294967297 = 641·6700417, F₅ не простое; 641 и 6700417 простые.
   Дополнительно: сертификат Пепена для F₄ (через `Nat.pepin_primality`).
3. Порядки в ZMod: 2^(2^k) ≡ −1 (mod F_k) ⟹ ord_{F_k}(2) = 2^(k+1):
   ord₃(2)=2, ord₅(2)=4, ord₁₇(2)=8, ord₂₅₇(2)=16, ord₆₅₅₃₇(2)=32.
4. Мерсенн: M₂=3, M₃=7, M₅=31, M₇=127, M₁₃=8191, M₁₇=131071, M₁₉=524287 —
   все простые; ord_{M_n}(2) = n для n = 2, 3, 5, 7.
5. Делимость Fₙ ∣ M_{2^(n+1)} (общая лемма), в частности 65537 ∣ 2³²−1 —
   двумя путями: алгебраически (x+1 ∣ x²−1) и из ord₆₅₅₃₇(2)=32.
-/

noncomputable section

namespace FermatMersenne

/-- Факт простоты 2 (нужен для `orderOf_eq_prime_pow`/`orderOf_eq_prime` при p = 2). -/
instance fact_prime_two : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

-- =====================================================================
-- 1. Определения
-- =====================================================================

/-- Число Ферма: `F n = 2^(2^n) + 1`. -/
def F (n : ℕ) : ℕ := 2 ^ (2 ^ n) + 1

/-- Число Мерсенна: `M n = 2^n − 1`. -/
def M (n : ℕ) : ℕ := 2 ^ n - 1

theorem F_eq_fermatNumber (n : ℕ) : F n = Nat.fermatNumber n := rfl

theorem M_eq_mersenne (n : ℕ) : M n = mersenne n := rfl

-- =====================================================================
-- 2. Значения и простоты чисел Ферма
-- =====================================================================

theorem F_0 : F 0 = 3 := by norm_num [F]

theorem F_1 : F 1 = 5 := by norm_num [F]

theorem F_2 : F 2 = 17 := by norm_num [F]

theorem F_3 : F 3 = 257 := by norm_num [F]

theorem F_4 : F 4 = 65537 := by norm_num [F]

theorem F_5 : F 5 = 4294967297 := by norm_num [F]

theorem F_0_prime : (F 0).Prime := by norm_num [F]

theorem F_1_prime : (F 1).Prime := by norm_num [F]

theorem F_2_prime : (F 2).Prime := by norm_num [F]

theorem F_3_prime : (F 3).Prime := by norm_num [F]

theorem F_4_prime : (F 4).Prime := by norm_num [F]

/-- Сертификат Пепена для F₄: `3^(2^15) ≡ −1 (mod 65537)`. -/
theorem F_4_pepin : (3 : ZMod (F 4)) ^ (2 ^ (2 ^ 4 - 1)) = -1 := by
  have hpow : 2 ^ (2 ^ 4 - 1) = 32768 := by norm_num
  rw [hpow]
  rw [show F 4 = 65537 from F_4]
  reduce_mod_char

/-- Простота F₄ по тесту Пепена (`Nat.pepin_primality`) — независимый сертификат. -/
theorem F_4_prime_via_pepin : (F 4).Prime :=
  Nat.pepin_primality 4 F_4_pepin

-- =====================================================================
-- 3. Факторизация F₅ = 641 · 6700417
-- =====================================================================

theorem F_5_factor : F 5 = 641 * 6700417 := by norm_num [F]

theorem prime_641 : Nat.Prime 641 := by norm_num

theorem prime_6700417 : Nat.Prime 6700417 := by norm_num

theorem F_5_dvd_641 : 641 ∣ F 5 := ⟨6700417, F_5_factor⟩

theorem F_5_dvd_6700417 : 6700417 ∣ F 5 := ⟨641, by rw [F_5_factor, mul_comm]⟩

theorem F_5_not_prime : ¬ (F 5).Prime := by
  rw [F_5_factor]
  exact Nat.not_prime_of_mul_eq rfl (by norm_num) (by norm_num)

-- =====================================================================
-- 4. Порядки: 2^(2^k) ≡ −1 (mod F_k) ⟹ ord = 2^(k+1)
-- =====================================================================

/-- Общая лемма «ord = 2^(k+1)»: если `2^(2^k) ≡ −1 (mod n)` и `2 < n` (n ≠ 2,
    в частности n = F_k — простое), то `ord_n(2) = 2^(k+1)`.
    Минимальность: `x^(2^k) = −1 ≠ 1`, а из `x^(2^(k+1)) = 1` порядок делит
    `2^(k+1)`; `orderOf_eq_prime_pow` (mathlib) замыкает. -/
theorem orderOf_two_fermat {n k : ℕ} (hn : Nat.Prime n) (hn2 : 2 < n)
    (h : (2 : ZMod n) ^ (2 ^ k) = -1) :
    orderOf (2 : ZMod n) = 2 ^ (k + 1) := by
  have fpn : Fact (Nat.Prime n) := ⟨hn⟩
  have f2n : Fact (2 < n) := ⟨hn2⟩
  refine orderOf_eq_prime_pow (x := (2 : ZMod n)) (p := 2) (n := k) ?_ ?_
  · rw [h]
    exact ZMod.neg_one_ne_one
  · rw [pow_succ, pow_mul, h, neg_one_sq]

/-- Витрина: `2^1 ≡ −1 (mod 3)`. -/
theorem F_0_two_pow : (2 : ZMod 3) ^ (2 ^ 0) = -1 := by reduce_mod_char

/-- Витрина: `2^2 ≡ −1 (mod 5)`. -/
theorem F_1_two_pow : (2 : ZMod 5) ^ (2 ^ 1) = -1 := by reduce_mod_char

/-- Витрина: `2^4 ≡ −1 (mod 17)`. -/
theorem F_2_two_pow : (2 : ZMod 17) ^ (2 ^ 2) = -1 := by reduce_mod_char

/-- Витрина: `2^8 ≡ −1 (mod 257)`. -/
theorem F_3_two_pow : (2 : ZMod 257) ^ (2 ^ 3) = -1 := by reduce_mod_char

/-- Витрина: `2^16 ≡ −1 (mod 65537)`. -/
theorem F_4_two_pow : (2 : ZMod 65537) ^ (2 ^ 4) = -1 := by reduce_mod_char

theorem F_0_ord : orderOf (2 : ZMod (F 0)) = 2 := by
  change orderOf (2 : ZMod 3) = 2
  exact orderOf_two_fermat (n := 3) (k := 0) (by norm_num) (by norm_num) F_0_two_pow

theorem F_1_ord : orderOf (2 : ZMod (F 1)) = 4 := by
  change orderOf (2 : ZMod 5) = 4
  exact orderOf_two_fermat (n := 5) (k := 1) (by norm_num) (by norm_num) F_1_two_pow

theorem F_2_ord : orderOf (2 : ZMod (F 2)) = 8 := by
  change orderOf (2 : ZMod 17) = 8
  exact orderOf_two_fermat (n := 17) (k := 2) (by norm_num) (by norm_num) F_2_two_pow

theorem F_3_ord : orderOf (2 : ZMod (F 3)) = 16 := by
  change orderOf (2 : ZMod 257) = 16
  exact orderOf_two_fermat (n := 257) (k := 3) (by norm_num) (by norm_num) F_3_two_pow

/-- ord₆₅₅₃₇(2) = 32. -/
theorem F_4_ord : orderOf (2 : ZMod (F 4)) = 32 := by
  change orderOf (2 : ZMod 65537) = 32
  exact orderOf_two_fermat (n := 65537) (k := 4) (by norm_num) (by norm_num) F_4_two_pow

-- =====================================================================
-- 5. Числа Мерсенна: значения, простоты, порядки
-- =====================================================================

theorem M_2 : M 2 = 3 := by norm_num [M]

theorem M_3 : M 3 = 7 := by norm_num [M]

theorem M_5 : M 5 = 31 := by norm_num [M]

theorem M_7 : M 7 = 127 := by norm_num [M]

theorem M_13 : M 13 = 8191 := by norm_num [M]

theorem M_17 : M 17 = 131071 := by norm_num [M]

theorem M_19 : M 19 = 524287 := by norm_num [M]

theorem M_2_prime : (M 2).Prime := by norm_num [M]

theorem M_3_prime : (M 3).Prime := by norm_num [M]

theorem M_5_prime : (M 5).Prime := by norm_num [M]

theorem M_7_prime : (M 7).Prime := by norm_num [M]

theorem M_13_prime : (M 13).Prime := by norm_num [M]

theorem M_17_prime : (M 17).Prime := by norm_num [M]

theorem M_19_prime : (M 19).Prime := by norm_num [M]

/-- Витрины «2^n ≡ 1 (mod M_n)». -/
theorem M_2_two_pow : (2 : ZMod (M 2)) ^ 2 = 1 := by
  rw [M_2]
  reduce_mod_char

theorem M_3_two_pow : (2 : ZMod (M 3)) ^ 3 = 1 := by
  rw [M_3]
  reduce_mod_char

theorem M_5_two_pow : (2 : ZMod (M 5)) ^ 5 = 1 := by
  rw [M_5]
  reduce_mod_char

theorem M_7_two_pow : (2 : ZMod (M 7)) ^ 7 = 1 := by
  rw [M_7]
  reduce_mod_char

theorem M_13_two_pow : (2 : ZMod (M 13)) ^ 13 = 1 := by
  rw [M_13]
  reduce_mod_char

theorem M_17_two_pow : (2 : ZMod (M 17)) ^ 17 = 1 := by
  rw [M_17]
  reduce_mod_char

theorem M_19_two_pow : (2 : ZMod (M 19)) ^ 19 = 1 := by
  rw [M_19]
  reduce_mod_char

/-- Общая лемма: `2^p ≡ 1 (mod M_p)` и `2 ≠ 1` (p — простое) ⟹ `ord_{M_p}(2) = p`.
    Минимальность тривиальна: `2^1 = 2 ≠ 1`. -/
theorem orderOf_two_mersenne {p : ℕ} (hp : Nat.Prime p)
    (h1 : (2 : ZMod (mersenne p)) ^ p = 1) (hne : (2 : ZMod (mersenne p)) ≠ 1) :
    orderOf (2 : ZMod (mersenne p)) = p := by
  have fpp : Fact (Nat.Prime p) := ⟨hp⟩
  exact orderOf_eq_prime h1 hne

theorem M_2_ord : orderOf (2 : ZMod (M 2)) = 2 := by
  rw [M_2]
  exact orderOf_eq_prime (by reduce_mod_char) (by decide)

theorem M_3_ord : orderOf (2 : ZMod (M 3)) = 3 := by
  rw [M_3]
  have fp3 : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact orderOf_eq_prime (by reduce_mod_char) (by decide)

theorem M_5_ord : orderOf (2 : ZMod (M 5)) = 5 := by
  rw [M_5]
  have fp5 : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  exact orderOf_eq_prime (by reduce_mod_char) (by decide)

theorem M_7_ord : orderOf (2 : ZMod (M 7)) = 7 := by
  rw [M_7]
  have fp7 : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  exact orderOf_eq_prime (by reduce_mod_char) (by decide)

-- =====================================================================
-- 6. Делимость Fₙ ∣ M_{2^(n+1)}
-- =====================================================================

/-- Общая лемма: `F n = 2^(2^n) + 1` делит `M (2^(n+1)) = 2^(2^(n+1)) − 1`:
    `x + 1 ∣ x² − 1` при `x = 2^(2^n)`. -/
theorem F_dvd_M (n : ℕ) : F n ∣ M (2 ^ (n + 1)) := by
  have key : (2 : ℕ) ^ (2 ^ (n + 1)) = (2 ^ (2 ^ n)) ^ 2 := by
    rw [pow_succ, ← pow_mul]
  refine ⟨2 ^ (2 ^ n) - 1, ?_⟩
  rw [M, F, key]
  simpa using Nat.pow_two_sub_pow_two (2 ^ 2 ^ n) 1

/-- В терминах mathlib: `Nat.fermatNumber n ∣ mersenne (2^(n+1))`. -/
theorem fermatNumber_dvd_mersenne (n : ℕ) :
    Nat.fermatNumber n ∣ mersenne (2 ^ (n + 1)) := by
  rw [← F_eq_fermatNumber n, ← M_eq_mersenne (2 ^ (n + 1))]
  exact F_dvd_M n

/-- Витрина п.4: F₄ = 65537 делит `2^32 − 1`. -/
theorem F_4_dvd_M_32 : F 4 ∣ M 32 := by
  exact F_dvd_M 4

/-- То же в явном виде: `65537 ∣ 2^32 − 1`. -/
theorem F_4_dvd_M_32_num : (65537 : ℕ) ∣ 2 ^ 32 - 1 := by
  exact F_4_dvd_M_32

/-- F₄ ∣ 2³² − 1 «из п.2» (из ord₆₅₅₃₇(2) = 32): `2^32 ≡ 1 (mod 65537)`. -/
theorem F_4_dvd_M_32_via_ord : F 4 ∣ M 32 := by
  have h1 : (2 : ZMod (F 4)) ^ 32 = 1 := by
    rw [← F_4_ord]
    exact pow_orderOf_eq_one _
  have h2 : ((2 ^ 32 : ℕ) : ZMod (F 4)) = 1 := by
    push_cast
    exact h1
  have h3 : ((2 ^ 32 - 1 : ℕ) : ZMod (F 4)) = 0 := by
    rw [Nat.cast_sub (by norm_num : 1 ≤ 2 ^ 32), h2]
    simp
  have hdiv : F 4 ∣ 2 ^ 32 - 1 := (ZMod.natCast_eq_zero_iff (2 ^ 32 - 1) (F 4)).mp h3
  simpa [M] using hdiv

end FermatMersenne
