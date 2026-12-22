/-
  pairs_16form.lean — FORM16-LEAN: 2-адическая характеризация формы Q = a² + 16b²
  (LEANIFY §84, P2; снимает «мистику» инвертированной гипотезы Гаусса для 16-формы).

  Контекст (ath/research/orbit_pairs_deep.md, §4.2):
  для стыковочных пар (P, Q = 2P−1) (P, Q простые) наблюдалось:
  Q представимо в виде a² + 16b² ровно при Q ≡ 9 (mod 16)
  (4471 из 18474 пар до 10⁸; при Q ≡ 5, 13 (mod 16) — ни одной пары).
  Отчёт помечает 16-форму как «чисто 2-адическое условие, не глубинную теорему».
  Здесь это формализовано:

  §1. Квадраты по модулю 16: возможны только 0,1,4,9; нечётные дают 1 или 9;
       из 16 | n² следует 4 | n.
  §2. ГЛАВНАЯ 2-АДИЧЕСКАЯ ЛЕММА: для простого Q
          (∃ a b, Q = a² + 16b²)  ⟺  Q ≡ 1 ∨ 9 (mod 16).
       (⟸ — теорема Ферма о двух квадратах (mathlib: Nat.Prime.sq_add_sq)
        + разбор чётности квадратов по модулю 16; ⟹ — арифметика.)
  §3. Связь с v₂(P−1):  Q = 2P−1 ≡ 9 (mod 16)  ⟺  P ≡ 5 (mod 8)
       ⟺ v₂(P−1) = 2  (формы: padicValNat 2 (P−1) = 2 и 4 | P−1 ∧ ¬8 | P−1).
  §4. ВЕРДИКТ для статьи: для пары (P, Q = 2P−1), P,Q простые, Q ≢ 1 (mod 16):
          Q = a² + 16b²  ⟺  Q ≡ 9 (mod 16)  ⟺  P ≡ 5 (mod 8)  ⟺  v₂(P−1) = 2.
       (Для всех 18474 реальных пар до 10⁸ Q mod 16 ∈ {5,9,13}; QR-объяснение
        этого факта — в отчёте §5; формально — открытый остаток.)
  §5. Витрины: 4441 = 29² + 16·15², 12601 = 51² + 16·25², 24841 = 125² + 16·24²
       (первые подряд пары (2221,4441), (6301,12601), (12421,24841) отчёта),
       и негативные: 7933 ≡ 13, 1453 ≡ 13 (mod 16) — не представимы.

  0 sorry / axiom / native_decide.
-/
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic

set_option linter.style.haveILetI false

namespace Pairs16Form

-- ============================================================
-- §1. Квадраты по модулю 16
-- ============================================================

/-- Квадрат по модулю 16 принимает лишь значения 0, 1, 4, 9. -/
lemma sq_mod16 (n : ℕ) : n^2 % 16 = 0 ∨ n^2 % 16 = 1 ∨ n^2 % 16 = 4 ∨ n^2 % 16 = 9 := by
  have h : (n % 16)^2 % 16 = n^2 % 16 := (Nat.pow_mod n 2 16).symm
  have hlt : n % 16 < 16 := Nat.mod_lt n (by norm_num)
  interval_cases h16 : n % 16 <;> (norm_num at h; omega)

/-- Нечётный квадрат по модулю 16 равен 1 или 9. -/
lemma odd_sq_mod16 {n : ℕ} (h : n % 2 = 1) : n^2 % 16 = 1 ∨ n^2 % 16 = 9 := by
  have hsq2 : n^2 % 2 = 1 := by
    have h2 : (n % 2)^2 % 2 = n^2 % 2 := (Nat.pow_mod n 2 2).symm
    rw [h] at h2
    norm_num at h2
    omega
  rcases sq_mod16 n with h0 | h1 | h4 | h9
  · omega
  · exact Or.inl h1
  · omega
  · exact Or.inr h9

/-- 16 | n² ⟹ 4 | n (чётность 2-адической валюации квадрата). -/
lemma four_dvd_of_sq_mod16 (n : ℕ) (h : n^2 % 16 = 0) : 4 ∣ n := by
  have h16 : 16 ∣ n^2 := Nat.dvd_of_mod_eq_zero h
  have h2n : 2 ∣ n :=
    Nat.Prime.dvd_of_dvd_pow (p := 2) (by norm_num) (dvd_trans (by norm_num : 2 ∣ 16) h16)
  obtain ⟨m, rfl⟩ := h2n
  have hm4 : 4 ∣ m^2 := by
    have h16' : 16 ∣ 4 * m^2 := by
      rw [show (2 * m)^2 = 4 * m^2 by ring] at h16
      exact h16
    obtain ⟨t, ht⟩ := h16'
    exact ⟨t, by omega⟩
  have h2m : 2 ∣ m :=
    Nat.Prime.dvd_of_dvd_pow (p := 2) (by norm_num) (dvd_trans (by norm_num : 2 ∣ 4) hm4)
  obtain ⟨k, rfl⟩ := h2m
  exact ⟨k, by ring⟩

-- ============================================================
-- §2. Главная 2-адическая лемма
-- ============================================================

/-- Ключевой разбор: если u² + v² = Q и Q ≡ 1 или 9 (mod 16),
то хотя бы один из квадратов делится на 16. -/
lemma zero_of_sum_sq_mod16 {u v Q : ℕ} (huv : u^2 + v^2 = Q)
    (hQ : Q % 16 = 1 ∨ Q % 16 = 9) : u^2 % 16 = 0 ∨ v^2 % 16 = 0 := by
  have hsum : (u^2 + v^2) % 16 = (u^2 % 16 + v^2 % 16) % 16 := Nat.add_mod _ _ _
  rcases hQ with h1 | h9
  · rcases sq_mod16 u with hu | hu | hu | hu <;>
    rcases sq_mod16 v with hv | hv | hv | hv <;>
      (rw [hu, hv] at hsum; norm_num at hsum; omega)
  · rcases sq_mod16 u with hu | hu | hu | hu <;>
    rcases sq_mod16 v with hv | hv | hv | hv <;>
      (rw [hu, hv] at hsum; norm_num at hsum; omega)

/-- ⟸ ГЛАВНОЙ ЛЕММЫ: простое Q ≡ 1 или 9 (mod 16) представимо как a² + 16b².
Использует Ферма (mathlib): Q = u² + v², затем разбор чётности по модулю 16. -/
theorem eq_sq_add_sq16_of_mod16 (Q : ℕ) (hQ : Q.Prime) (h : Q % 16 = 1 ∨ Q % 16 = 9) :
    ∃ a b : ℕ, Q = a^2 + 16*b^2 := by
  haveI : Fact Q.Prime := ⟨hQ⟩
  have h43 : Q % 4 ≠ 3 := by rcases h with h | h <;> omega
  obtain ⟨u, v, huv⟩ := Nat.Prime.sq_add_sq (p := Q) h43
  rcases zero_of_sum_sq_mod16 huv h with hu0 | hv0
  · obtain ⟨b, hb⟩ := four_dvd_of_sq_mod16 u hu0
    exact ⟨v, b, by rw [← huv, hb]; ring⟩
  · obtain ⟨b, hb⟩ := four_dvd_of_sq_mod16 v hv0
    exact ⟨u, b, by rw [← huv, hb]; ring⟩

/-- ⟹ ГЛАВНОЙ ЛЕММЫ: простое Q = a² + 16b² даёт Q ≡ 1 или 9 (mod 16). -/
theorem mod16_of_eq_sq_add_sq16 (Q a b : ℕ) (hQ : Q.Prime) (h : Q = a^2 + 16*b^2) :
    Q % 16 = 1 ∨ Q % 16 = 9 := by
  have ha_odd : a % 2 = 1 := by
    by_contra hcon
    have ha2 : a % 2 = 0 := by
      have := Nat.mod_lt a (by norm_num : 0 < 2)
      omega
    obtain ⟨c, rfl⟩ := Nat.dvd_of_mod_eq_zero ha2
    have hQeven : 2 ∣ Q := by
      rw [h]
      have hkey : (2*c)^2 + 16*b^2 = 2*(2*c^2 + 8*b^2) := by ring
      rw [hkey]
      exact dvd_mul_right 2 _
    rcases hQ.eq_two_or_odd with hQ2 | hQodd
    · have h2 : (2*c)^2 + 16*b^2 = 2 := by omega
      rw [show (2*c)^2 + 16*b^2 = 4*(c^2 + 4*b^2) by ring] at h2
      omega
    · have hmod := Nat.mod_eq_zero_of_dvd hQeven
      omega
  rcases odd_sq_mod16 ha_odd with h1 | h9
  · left
    have hQ16 : Q % 16 = a^2 % 16 := by
      rw [h, Nat.add_mod, Nat.mul_mod_right, Nat.add_zero, Nat.mod_mod_of_dvd _ (dvd_refl 16)]
    omega
  · right
    have hQ16 : Q % 16 = a^2 % 16 := by
      rw [h, Nat.add_mod, Nat.mul_mod_right, Nat.add_zero, Nat.mod_mod_of_dvd _ (dvd_refl 16)]
    omega

/-- ГЛАВНАЯ 2-АДИЧЕСКАЯ ЛЕММА: для простого Q
    Q = a² + 16b²  ⟺  Q ≡ 1 или 9 (mod 16).
Это снимает «мистику» 16-формы: она эквивалентна сравнению по модулю 16
(для пар Q = 2P−1: Q ≡ 1 (mod 4), поэтому остаётся ветвь Q ≡ 9 (mod 16)). -/
theorem prime_sq_add_sq16_iff (Q : ℕ) (hQ : Q.Prime) :
    (∃ a b : ℕ, Q = a^2 + 16*b^2) ↔ (Q % 16 = 1 ∨ Q % 16 = 9) :=
  ⟨fun ⟨a, b, h⟩ => mod16_of_eq_sq_add_sq16 Q a b hQ h, eq_sq_add_sq16_of_mod16 Q hQ⟩

-- ============================================================
-- §3. Связь с v₂(P−1)
-- ============================================================

/-- Q = 2P−1 ≡ 9 (mod 16)  ⟺  P ≡ 5 (mod 8). -/
theorem two_mul_sub_one_mod16_iff (P : ℕ) : (2*P - 1) % 16 = 9 ↔ P % 8 = 5 := by
  constructor
  · intro h
    have h2 : P = 8 * ((2*P - 1) / 16) + 5 := by omega
    omega
  · intro h
    obtain ⟨k, hk⟩ : ∃ k, P = 8*k + 5 := ⟨P / 8, by omega⟩
    have h2 : 2*P - 1 = 16*k + 9 := by omega
    omega

/-- v₂(P−1) = 2 в форме делимостей: 4 | P−1 ∧ ¬ 8 | P−1 ⟺ P ≡ 5 (mod 8)
(для нечётного P). -/
theorem v2_div_iff_mod8 (P : ℕ) (hP : P % 2 = 1) :
    (4 ∣ P - 1 ∧ ¬ 8 ∣ P - 1) ↔ P % 8 = 5 := by
  constructor
  · rintro ⟨h4, h8⟩
    obtain ⟨m, hm⟩ := h4
    have hm_odd : m % 2 = 1 := by
      by_contra hcon
      have hm2 : m % 2 = 0 := by
        have := Nat.mod_lt m (by norm_num : 0 < 2)
        omega
      obtain ⟨j, rfl⟩ := Nat.dvd_of_mod_eq_zero hm2
      exact h8 ⟨j, by omega⟩
    obtain ⟨j, hj⟩ : ∃ j, m = 2*j + 1 := ⟨m / 2, by omega⟩
    have hPj : P = 8*j + 5 := by omega
    omega
  · intro h5
    obtain ⟨k, hk⟩ : ∃ k, P = 8*k + 5 := ⟨P / 8, by omega⟩
    constructor
    · exact ⟨2*k + 1, by omega⟩
    · intro hd
      obtain ⟨t, ht⟩ := hd
      omega

/-- v₂(P−1) = 2  ⟺  P ≡ 5 (mod 8)  (для нечётного P) — форма padicValNat. -/
theorem padicValNat_two_iff (P : ℕ) (hP : P % 2 = 1) :
    padicValNat 2 (P - 1) = 2 ↔ P % 8 = 5 := by
  rcases eq_or_lt_of_le (show 1 ≤ P by omega) with h1 | hP1
  · rw [← h1]
    have hz : padicValNat 2 (1 - 1) = 0 := padicValNat_zero_right 2
    rw [hz]
    decide
  · have hne : P - 1 ≠ 0 := by omega
    have hiff : padicValNat 2 (P - 1) = 2 ↔ (4 ∣ P - 1 ∧ ¬ 8 ∣ P - 1) := by
      constructor
      · intro hv
        constructor
        · have h2 : 2 ≤ padicValNat 2 (P - 1) := by omega
          have h4 : (2:ℕ)^2 ∣ P - 1 :=
            (padicValNat_dvd_iff_le (p := 2) (a := P - 1) (n := 2) hne).mpr h2
          rwa [show (2:ℕ)^2 = 4 by norm_num] at h4
        · intro h8
          have h8' : (2:ℕ)^3 ∣ P - 1 := by
            rw [show (2:ℕ)^3 = 8 by norm_num]
            exact h8
          have h3 : 3 ≤ padicValNat 2 (P - 1) :=
            (padicValNat_dvd_iff_le (p := 2) (a := P - 1) (n := 3) hne).mp h8'
          omega
      · rintro ⟨h4, h8⟩
        have hle : 2 ≤ padicValNat 2 (P - 1) := by
          have h4' : (2:ℕ)^2 ∣ P - 1 := by
            rw [show (2:ℕ)^2 = 4 by norm_num]
            exact h4
          exact (padicValNat_dvd_iff_le (p := 2) (a := P - 1) (n := 2) hne).mp h4'
        have hlt : ¬ 3 ≤ padicValNat 2 (P - 1) := by
          intro h3
          have h8' : (2:ℕ)^3 ∣ P - 1 :=
            (padicValNat_dvd_iff_le (p := 2) (a := P - 1) (n := 3) hne).mpr h3
          exact h8 (by rwa [show (2:ℕ)^3 = 8 by norm_num] at h8')
        omega
    rw [hiff]
    exact v2_div_iff_mod8 P hP

-- ============================================================
-- §4. Вердикт для статьи
-- ============================================================

/-- Для простого Q (не равного 1 mod 16): Q = a²+16b² ⟺ Q ≡ 9 (mod 16).
Для пар Q = 2P−1: Q ≡ 9 ⟺ v₂(P−1) = 2. -/
theorem rep_iff_mod16_nine (Q : ℕ) (hQ : Q.Prime) (h16 : Q % 16 ≠ 1) :
    (∃ a b : ℕ, Q = a^2 + 16*b^2) ↔ Q % 16 = 9 := by
  rw [prime_sq_add_sq16_iff Q hQ]
  constructor
  · rintro (h | h)
    · exact absurd h h16
    · exact h
  · intro h
    exact Or.inr h

/-- ВЕРДИКТ (для статьи). Для пары (P, Q = 2P−1), P,Q простые, P нечётно,
    Q ≢ 1 (mod 16) — в частности для всех 18474 пар до 10⁸ (Q mod 16 ∈ {5,9,13}):
      Q = a² + 16b²  ⟺  Q ≡ 9 (mod 16)  ⟺  P ≡ 5 (mod 8)  ⟺  v₂(P−1) = 2. -/
theorem pair_verdict (P Q : ℕ) (_hP : P.Prime) (hQ : Q.Prime) (hQ2 : Q = 2*P - 1)
    (hodd : P % 2 = 1) (h16 : Q % 16 ≠ 1) :
    ((∃ a b : ℕ, Q = a^2 + 16*b^2) ↔ Q % 16 = 9) ∧
    (Q % 16 = 9 ↔ P % 8 = 5) ∧
    (P % 8 = 5 ↔ padicValNat 2 (P - 1) = 2) := by
  refine ⟨rep_iff_mod16_nine Q hQ h16, ?_, (padicValNat_two_iff P hodd).symm⟩
  rw [hQ2]
  exact two_mul_sub_one_mod16_iff P

-- ============================================================
-- §5. Витрины
-- ============================================================

/-- Витрина 1: 4441 = 29² + 16·15² (пара (2221, 4441)). -/
theorem showcase_4441 : 4441 = 29^2 + 16*15^2 ∧ Nat.Prime 4441 ∧ 4441 % 16 = 9 :=
  ⟨by norm_num, by norm_num, by norm_num⟩

/-- Витрина 2: 12601 = 51² + 16·25² (пара (6301, 12601)). -/
theorem showcase_12601 : 12601 = 51^2 + 16*25^2 ∧ Nat.Prime 12601 ∧ 12601 % 16 = 9 :=
  ⟨by norm_num, by norm_num, by norm_num⟩

/-- Витрина 3: 24841 = 125² + 16·24² (пара (12421, 24841)). -/
theorem showcase_24841 : 24841 = 125^2 + 16*24^2 ∧ Nat.Prime 24841 ∧ 24841 % 16 = 9 :=
  ⟨by norm_num, by norm_num, by norm_num⟩

/-- Витрины через главную лемму (существование представления даёт теория). -/
example : ∃ a b : ℕ, 4441 = a^2 + 16*b^2 :=
  eq_sq_add_sq16_of_mod16 4441 (by norm_num) (Or.inr (by norm_num))

example : ∃ a b : ℕ, 12601 = a^2 + 16*b^2 :=
  eq_sq_add_sq16_of_mod16 12601 (by norm_num) (Or.inr (by norm_num))

example : ∃ a b : ℕ, 24841 = a^2 + 16*b^2 :=
  eq_sq_add_sq16_of_mod16 24841 (by norm_num) (Or.inr (by norm_num))

/-- Негативная витрина: 7933 = 2·3967−1 ≡ 13 (mod 16) — не представимо. -/
theorem showcase_7933_not : ¬ ∃ a b : ℕ, 7933 = a^2 + 16*b^2 := by
  rintro ⟨a, b, h⟩
  have hmod := mod16_of_eq_sq_add_sq16 7933 a b (by norm_num) h
  rcases hmod with h | h <;> omega

/-- Негативная витрина: 1453 = 2·727−1 ≡ 13 (mod 16) — не представимо. -/
theorem showcase_1453_not : ¬ ∃ a b : ℕ, 1453 = a^2 + 16*b^2 := by
  rintro ⟨a, b, h⟩
  have hmod := mod16_of_eq_sq_add_sq16 1453 a b (by norm_num) h
  rcases hmod with h | h <;> omega

/-- Негативная витрина: 5077 = 2·2539−1 ≡ 5 (mod 16) — не представимо. -/
theorem showcase_5077_not : ¬ ∃ a b : ℕ, 5077 = a^2 + 16*b^2 := by
  rintro ⟨a, b, h⟩
  have hmod := mod16_of_eq_sq_add_sq16 5077 a b (by norm_num) h
  rcases hmod with h | h <;> omega

/-- Витрина через вердикт: 4441 представимо ⟺ 4441 ≡ 9 (mod 16). -/
example : ((∃ a b : ℕ, 4441 = a^2 + 16*b^2) ↔ 4441 % 16 = 9) :=
  rep_iff_mod16_nine 4441 (by norm_num) (by norm_num)

/-- Витрина через вердикт: 13 ≡ 13 (mod 16) — не представимо. -/
example : ((∃ a b : ℕ, 13 = a^2 + 16*b^2) ↔ 13 % 16 = 9) :=
  rep_iff_mod16_nine 13 (by norm_num) (by norm_num)

end Pairs16Form
