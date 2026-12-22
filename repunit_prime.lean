/-
# repunit_prime.lean — репьюнит-простые R₂ = 11, R₁₉, R₂₃  (план LEANIFY §6–7, агент A1)

Репьюнит:  R n = (10^n − 1) / 9  — число из n единиц.

## Закрыто (все доказательства замкнуты; проверки — только ядро Lean)

  * ten_pow_eq, nine_mul_R_add_one :  9 * R n + 1 = 10 ^ n;
  * R_two, R_nineteen, R_twentythree : численные значения R n;
  * prime_R2  : Nat.Prime (R 2)                    (R 2 = 11, norm_num);
  * prime_R19 : Nat.Prime (R 19)                   (теорема Люка, свидетель 3);
  * prime_R23 : Nat.Prime (R 23)                   (теорема Люка, свидетель 11);
  * ten_pow_R : (10 : ZMod (R n)) ^ n = 1 для всех n;
  * orderOf_ten_R2 / R19 / R23 : orderOf (10 : ZMod (R n)) = n  (n = 2, 19, 23);
  * R_dvd_R_iff : R a ∣ R b ↔ a ∣ b;
  * R_add, R_succ, R_pos, R_lt_of_lt — базовые леммы о R.

## Метод сертификата простоты

Теорема Люка (Mathlib `lucas_primality`): если a ∈ (ZMod p)* имеет порядок
p − 1, то есть a^(p−1) = 1 и a^((p−1)/q) ≠ 1 для всех простых q | p − 1,
то p простое. Свидетели (найдены перебором): a = 3 для R₁₉, a = 11 для R₂₃.
Модульные возведения в степень с показателями в 59–74 бита выполняет тактика
`reduce_mod_char` (быстрое модульное возведение в степень через Nat.powMod);
факт a^e ≡ c ≠ 1 (mod p) закрывается `decide`. Разложения n − 1 (norm_num):

    R₁₉ − 1 = 2·3²·5·7·11·13·19·37·52579·333667,
    R₂₃ − 1 = 2·5·11²·23·4093·21649·8779·513239.

Сборка (cwd = ath/lean):
    python3 m2_compile.py repunit_prime.lean --olean
-/

import Mathlib

namespace RepunitPrime

/-- Репьюнит: число из `n` единиц, `R n = (10 ^ n − 1) / 9`. -/
def R (n : ℕ) : ℕ := (10 ^ n - 1) / 9

-- ============================================================
-- §1. Базовые тождества: 9 * R n + 1 = 10 ^ n
-- ============================================================

/-- `10 ^ n ≡ 1 (mod 9)`: существует `k` с `10 ^ n = 9 * k + 1`. -/
theorem ten_pow_eq_nine_mul_add_one (n : ℕ) : ∃ k, 10 ^ n = 9 * k + 1 := by
  induction n with
  | zero => exact ⟨0, by norm_num⟩
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨10 * k + 1, by rw [pow_succ, hk]; ring⟩

/-- `9 ∣ 10 ^ n − 1`. -/
theorem nine_dvd_ten_pow_sub_one (n : ℕ) : 9 ∣ 10 ^ n - 1 := by
  obtain ⟨k, hk⟩ := ten_pow_eq_nine_mul_add_one n
  exact ⟨k, by omega⟩

/-- `9 * R n = 10 ^ n − 1`. -/
theorem nine_mul_R (n : ℕ) : 9 * R n = 10 ^ n - 1 := by
  rw [R]
  exact Nat.mul_div_cancel' (nine_dvd_ten_pow_sub_one n)

/-- `10 ^ n = 9 * R n + 1`. -/
theorem ten_pow_eq (n : ℕ) : 10 ^ n = 9 * R n + 1 := by
  have h := nine_mul_R n
  have hpos : 0 < 10 ^ n := pow_pos (by norm_num) n
  omega

/-- 🎯 Базовое тождество репьюнитов: `9 * R n + 1 = 10 ^ n`. -/
theorem nine_mul_R_add_one (n : ℕ) : 9 * R n + 1 = 10 ^ n := (ten_pow_eq n).symm

theorem R_zero : R 0 = 0 := by norm_num [R]
theorem R_one : R 1 = 1 := by norm_num [R]
theorem R_two : R 2 = 11 := by norm_num [R]
theorem R_nineteen : R 19 = 1111111111111111111 := by norm_num [R]
theorem R_twentythree : R 23 = 11111111111111111111111 := by norm_num [R]

-- ============================================================
-- §2. Леммы сложения/монотонности
-- ============================================================

/-- `R (a + b) = 9 R a R b + R a + R b`. -/
theorem R_add (a b : ℕ) : R (a + b) = 9 * R a * R b + R a + R b := by
  have ha := ten_pow_eq a
  have hb := ten_pow_eq b
  have hab := ten_pow_eq (a + b)
  rw [pow_add, ha, hb] at hab
  have key : (9 * R a + 1) * (9 * R b + 1) = 9 * (9 * R a * R b + R a + R b) + 1 := by
    ring
  rw [key] at hab
  omega

/-- `R (n + 1) = 10 * R n + 1`. -/
theorem R_succ (n : ℕ) : R (n + 1) = 10 * R n + 1 := by
  rw [R_add, R_one]
  ring

/-- `R n > 0` при `n > 0`. -/
theorem R_pos {n : ℕ} (h : 0 < n) : 0 < R n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  rw [R_succ]
  omega

/-- `R` строго монотонна. -/
theorem R_lt_of_lt {m n : ℕ} (h : m < n) : R m < R n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = m + (k + 1) := ⟨n - m - 1, by omega⟩
  rw [R_add]
  have hpos : 0 < R (k + 1) := R_pos (by omega)
  nlinarith [Nat.zero_le (R m), Nat.zero_le (R (k + 1)), hpos]

-- ============================================================
-- §3. R a ∣ R b ⟺ a ∣ b
-- ============================================================

/-- Если `m ∣ x` и `m ∣ x + y`, то `m ∣ y` (для ℕ без ограничений:
при `m = 0` обе посылки дают `x = y = 0`). -/
theorem dvd_of_dvd_add_left {m x y : ℕ} (hx : m ∣ x) (h : m ∣ x + y) : m ∣ y := by
  have h1 : m ∣ x + y - x := Nat.dvd_sub h hx
  rwa [show x + y - x = y by omega] at h1

/-- Из `R a ∣ R b` следует `R a ∣ R (b % a)` (спуск к остатку). -/
theorem R_dvd_R_mod (a b : ℕ) (h : R a ∣ R b) : R a ∣ R (b % a) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simpa [Nat.mod_zero] using h
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    rcases lt_or_ge b a with hlt | hge
    · rwa [Nat.mod_eq_of_lt hlt]
    · have hba : R b = R (a + (b - a)) := by
        congr 1
        omega
      have hb : R b = R a * (9 * R (b - a) + 1) + R (b - a) := by
        rw [hba, R_add]
        ring
      have h' : R a ∣ R (b - a) := by
        rw [hb] at h
        exact dvd_of_dvd_add_left (dvd_mul_right (R a) (9 * R (b - a) + 1)) h
      have hmod := ih (b - a) (by omega) h'
      rwa [← Nat.mod_eq_sub_mod hge] at hmod

/-- 🎯 `R a ∣ R b ↔ a ∣ b`. -/
theorem R_dvd_R_iff (a b : ℕ) : R a ∣ R b ↔ a ∣ b := by
  constructor
  · intro h
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · obtain ⟨k, hk⟩ := h
      rw [R_zero, zero_mul] at hk
      have hb : b = 0 := by
        by_contra hb
        exact absurd hk (ne_of_gt (R_pos (Nat.pos_of_ne_zero hb)))
      subst hb
      exact dvd_zero 0
    · have hmod := R_dvd_R_mod a b h
      have hlt : b % a < a := Nat.mod_lt b ha
      rcases Nat.eq_zero_or_pos (b % a) with h0 | hpos
      · exact Nat.dvd_of_mod_eq_zero h0
      · exfalso
        obtain ⟨k, hk⟩ := hmod
        have hRpos : 0 < R (b % a) := R_pos hpos
        have hRlt : R (b % a) < R a := R_lt_of_lt hlt
        have hk1 : k < 1 := by
          by_contra hk1
          have h1 : 1 ≤ k := by omega
          have hle : R a * 1 ≤ R a * k := Nat.mul_le_mul_left (R a) h1
          omega
        have hk0 : k = 0 := by omega
        rw [hk0, mul_zero] at hk
        omega
  · rintro ⟨k, rfl⟩
    have hpow : 10 ^ a - 1 ∣ 10 ^ (a * k) - 1 :=
      Nat.pow_sub_one_dvd_pow_sub_one (x := 10) ⟨k, rfl⟩
    have h9 : 9 * R a ∣ 9 * R (a * k) := by
      rw [nine_mul_R a, nine_mul_R (a * k)]
      exact hpow
    exact (Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 9)).mp h9

-- ============================================================
-- §4. Простые делители R₁₉ − 1 и R₂₃ − 1
-- ============================================================

/-- Простое `q`, делящее простое `p`, равно `p`. -/
theorem prime_eq_of_dvd_prime {q p : ℕ} (hq : q.Prime) (hp : p.Prime) (h : q ∣ p) : q = p :=
  (Nat.prime_dvd_prime_iff_eq hq hp).mp h

/-- Простое `q`, делящее `p ^ k` для простого `p`, равно `p`. -/
theorem prime_eq_of_dvd_prime_pow {q p k : ℕ} (hq : q.Prime) (hp : p.Prime) (h : q ∣ p ^ k) :
    q = p :=
  prime_eq_of_dvd_prime hq hp (hq.dvd_of_dvd_pow h)

/-- Разложение `R₁₉ − 1` в произведение простых. -/
theorem R19_sub_one_factor :
    R 19 - 1 = 2 * 3 ^ 2 * 5 * 7 * 11 * 13 * 19 * 37 * 52579 * 333667 := by
  rw [R_nineteen]
  norm_num

/-- Разложение `R₂₃ − 1` в произведение простых. -/
theorem R23_sub_one_factor :
    R 23 - 1 = 2 * 5 * 11 ^ 2 * 23 * 4093 * 21649 * 8779 * 513239 := by
  rw [R_twentythree]
  norm_num

theorem prime_52579 : Nat.Prime 52579 := by norm_num
theorem prime_333667 : Nat.Prime 333667 := by norm_num
theorem prime_4093 : Nat.Prime 4093 := by norm_num
theorem prime_21649 : Nat.Prime 21649 := by norm_num
theorem prime_8779 : Nat.Prime 8779 := by norm_num
theorem prime_513239 : Nat.Prime 513239 := by norm_num

/-- Любой простой делитель `1111111111111111110 = R₁₉ − 1` — из списка. -/
theorem prime_dvd_R19_sub_one_lit (q : ℕ) (hq : q.Prime) (h : q ∣ 1111111111111111110) :
    q ∈ [2, 3, 5, 7, 11, 13, 19, 37, 52579, 333667] := by
  have hfac : 1111111111111111110 =
      2 * (3 ^ 2 * (5 * (7 * (11 * (13 * (19 * (37 * (52579 * 333667)))))))) := by
    norm_num
  rw [hfac] at h
  rcases hq.dvd_mul.mp h with h2 | h
  · rw [prime_eq_of_dvd_prime hq (by norm_num : Nat.Prime 2) h2]; simp
  rcases hq.dvd_mul.mp h with h3 | h
  · rw [prime_eq_of_dvd_prime_pow hq (by norm_num : Nat.Prime 3) h3]; simp
  rcases hq.dvd_mul.mp h with h5 | h
  · rw [prime_eq_of_dvd_prime hq (by norm_num : Nat.Prime 5) h5]; simp
  rcases hq.dvd_mul.mp h with h7 | h
  · rw [prime_eq_of_dvd_prime hq (by norm_num : Nat.Prime 7) h7]; simp
  rcases hq.dvd_mul.mp h with h11 | h
  · rw [prime_eq_of_dvd_prime hq (by norm_num : Nat.Prime 11) h11]; simp
  rcases hq.dvd_mul.mp h with h13 | h
  · rw [prime_eq_of_dvd_prime hq (by norm_num : Nat.Prime 13) h13]; simp
  rcases hq.dvd_mul.mp h with h19 | h
  · rw [prime_eq_of_dvd_prime hq (by norm_num : Nat.Prime 19) h19]; simp
  rcases hq.dvd_mul.mp h with h37 | h
  · rw [prime_eq_of_dvd_prime hq (by norm_num : Nat.Prime 37) h37]; simp
  rcases hq.dvd_mul.mp h with h52579 | h
  · rw [prime_eq_of_dvd_prime hq prime_52579 h52579]; simp
  rw [prime_eq_of_dvd_prime hq prime_333667 h]; simp

/-- Любой простой делитель `R 19 − 1` — из списка. -/
theorem prime_dvd_R19_sub_one (q : ℕ) (hq : q.Prime) (h : q ∣ R 19 - 1) :
    q ∈ [2, 3, 5, 7, 11, 13, 19, 37, 52579, 333667] := by
  have h1 : R 19 - 1 = 1111111111111111110 := by
    rw [R_nineteen]
  rw [h1] at h
  exact prime_dvd_R19_sub_one_lit q hq h

/-- Любой простой делитель `11111111111111111111110 = R₂₃ − 1` — из списка. -/
theorem prime_dvd_R23_sub_one_lit (q : ℕ) (hq : q.Prime)
    (h : q ∣ 11111111111111111111110) :
    q ∈ [2, 5, 11, 23, 4093, 21649, 8779, 513239] := by
  have hfac : 11111111111111111111110 =
      2 * (5 * (11 ^ 2 * (23 * (4093 * (21649 * (8779 * 513239)))))) := by
    norm_num
  rw [hfac] at h
  rcases hq.dvd_mul.mp h with h2 | h
  · rw [prime_eq_of_dvd_prime hq (by norm_num : Nat.Prime 2) h2]; simp
  rcases hq.dvd_mul.mp h with h5 | h
  · rw [prime_eq_of_dvd_prime hq (by norm_num : Nat.Prime 5) h5]; simp
  rcases hq.dvd_mul.mp h with h11 | h
  · rw [prime_eq_of_dvd_prime_pow hq (by norm_num : Nat.Prime 11) h11]; simp
  rcases hq.dvd_mul.mp h with h23 | h
  · rw [prime_eq_of_dvd_prime hq (by norm_num : Nat.Prime 23) h23]; simp
  rcases hq.dvd_mul.mp h with h4093 | h
  · rw [prime_eq_of_dvd_prime hq prime_4093 h4093]; simp
  rcases hq.dvd_mul.mp h with h21649 | h
  · rw [prime_eq_of_dvd_prime hq prime_21649 h21649]; simp
  rcases hq.dvd_mul.mp h with h8779 | h
  · rw [prime_eq_of_dvd_prime hq prime_8779 h8779]; simp
  rw [prime_eq_of_dvd_prime hq prime_513239 h]; simp

/-- Любой простой делитель `R 23 − 1` — из списка. -/
theorem prime_dvd_R23_sub_one (q : ℕ) (hq : q.Prime) (h : q ∣ R 23 - 1) :
    q ∈ [2, 5, 11, 23, 4093, 21649, 8779, 513239] := by
  have h1 : R 23 - 1 = 11111111111111111111110 := by
    rw [R_twentythree]
  rw [h1] at h
  exact prime_dvd_R23_sub_one_lit q hq h

-- ============================================================
-- §5. Простота R₂, R₁₉, R₂₃
-- ============================================================

/-- 🎯 `R₂ = 11` простое. -/
theorem prime_R2 : Nat.Prime (R 2) := by
  rw [R_two]
  norm_num

/-- `R₁₉ = 1111111111111111111` простое (теорема Люка, свидетель a = 3). -/
theorem prime_R19_lit : Nat.Prime 1111111111111111111 := by
  refine lucas_primality 1111111111111111111 3 ?_ ?_
  · reduce_mod_char
  · intro q hq hdvd
    have h1 : 1111111111111111111 - 1 = 1111111111111111110 := by norm_num
    rw [h1] at hdvd
    have hq' := prime_dvd_R19_sub_one_lit q hq hdvd
    fin_cases hq' <;> (reduce_mod_char; decide)

/-- `R₂₃ = 11111111111111111111111` простое (теорема Люка, свидетель a = 11). -/
theorem prime_R23_lit : Nat.Prime 11111111111111111111111 := by
  refine lucas_primality 11111111111111111111111 11 ?_ ?_
  · reduce_mod_char
  · intro q hq hdvd
    have h1 : 11111111111111111111111 - 1 = 11111111111111111111110 := by norm_num
    rw [h1] at hdvd
    have hq' := prime_dvd_R23_sub_one_lit q hq hdvd
    fin_cases hq' <;> (reduce_mod_char; decide)

/-- 🎯 `R₁₉` — простое (репьюнит-простое). -/
theorem prime_R19 : Nat.Prime (R 19) := by
  rw [R_nineteen]
  exact prime_R19_lit

/-- 🎯 `R₂₃` — простое (репьюнит-простое). -/
theorem prime_R23 : Nat.Prime (R 23) := by
  rw [R_twentythree]
  exact prime_R23_lit

-- ============================================================
-- §6. Порядок 10 в ZMod (R n):  ord_{R n}(10) = n
-- ============================================================

/-- `(10 : ZMod (R n)) ^ n = 1` — прямо из `R n ∣ 10 ^ n − 1`. -/
theorem ten_pow_R (n : ℕ) : (10 : ZMod (R n)) ^ n = 1 := by
  change (((10 : ℕ) : ZMod (R n)) ^ n) = 1
  rw [← Nat.cast_pow, ten_pow_eq n]
  push_cast
  rw [ZMod.natCast_self]
  ring

/-- 🎯 `ord_{R 2}(10) = 2`  (10 ≡ −1 mod 11). -/
theorem orderOf_ten_R2 : orderOf (10 : ZMod (R 2)) = 2 := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  refine orderOf_eq_prime ?_ ?_
  · simpa using ten_pow_R 2
  · rw [R_two]
    decide

/-- 🎯 `ord_{R 19}(10) = 19`  (10^19 ≡ 1 mod R₁₉ и 10 ≠ 1). -/
theorem orderOf_ten_R19 : orderOf (10 : ZMod (R 19)) = 19 := by
  have : Fact (Nat.Prime 19) := ⟨by norm_num⟩
  refine orderOf_eq_prime ?_ ?_
  · simpa using ten_pow_R 19
  · rw [R_nineteen]
    decide

/-- 🎯 `ord_{R 23}(10) = 23`. -/
theorem orderOf_ten_R23 : orderOf (10 : ZMod (R 23)) = 23 := by
  have : Fact (Nat.Prime 23) := ⟨by norm_num⟩
  refine orderOf_eq_prime ?_ ?_
  · simpa using ten_pow_R 23
  · rw [R_twentythree]
    decide

end RepunitPrime
