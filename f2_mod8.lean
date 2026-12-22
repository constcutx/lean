import Mathlib.NumberTheory.Fermat
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.NormNum.Prime

/-!
# F₂: квадратичное препятствие (мод 8)

Формализация фрагмента статьи «Binary cyclic numbers»
(Prop. «Quadratic obstruction»): если `p` — нечётное простое и
`orderOf (2 : ZMod p) = p - 1` (двойка — первообразный корень по модулю `p`),
то двойка — квадратичный НЕВЫЧЕТ по модулю `p`.

* **§1 (P0).** `(2 : ZMod p) ^ ((p - 1) / 2) = -1`; по критерию Эйлера
  `¬ IsSquare (2 : ZMod p)`; для символа Лежандра `legendreSym p 2 = -1`.
* **§2 (P1).** Следствие 2-го дополнительного закона к квадратичному закону
  взаимности: `p % 8 = 3 ∨ p % 8 = 5`; полная характеризация
  `¬ IsSquare (2 : ZMod p) ↔ p % 8 = 3 ∨ p % 8 = 5`
  и `legendreSym p 2 = -1 ↔ p % 8 = 3 ∨ p % 8 = 5`.
* **§3.** Свидетели `p = 11, 13, 19`: двойка — первообразный корень
  (`2⁵ ≡ 2⁶ ≡ 2⁹ ≡ −1` по модулям 11, 13, 19), и для них срабатывает §1.

Ключевые леммы mathlib:
`ZMod.pow_card_sub_one_eq_one` (малая теорема Ферма),
`ZMod.euler_criterion` (критерий Эйлера),
`ZMod.exists_sq_eq_two_iff` (второй дополнительный закон),
`legendreSym.eq_neg_one_iff'`, `sq_eq_one_iff`, `sq_one`,
`orderOf_dvd_iff_pow_eq_one`, `pow_orderOf_eq_one`,
`ZMod.neg_one_ne_one`, `Nat.mod_mod_of_dvd`, `Nat.dvd_prime`,
`ZMod.natCast_eq_zero_iff`.

Тактики: `norm_num`, `omega`, `interval_cases`, `decide` на конкретных
`ZMod p`; недоказанных утверждений и подозрительных аксиом нет.
-/

namespace F2Mod8

/-! ## §0. Вспомогательные факты -/

/-- Нечётное простое `p ≠ 2` не делит 2: `(2 : ZMod p) ≠ 0`. -/
lemma two_ne_zero_zmod {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have hpd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
  rcases (Nat.dvd_prime (by norm_num : Nat.Prime 2)).mp hpd with h1 | h2
  · exact Nat.Prime.ne_one (Fact.out : Nat.Prime p) h1
  · exact hp h2

/-- Для нечётного простого `p`: `2 * ((p - 1) / 2) = p - 1`. -/
lemma two_mul_half {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) : 2 * ((p - 1) / 2) = p - 1 := by
  have hodd : Odd p := Nat.Prime.odd_of_ne_two (Fact.out : Nat.Prime p) hp
  have h2 : 2 ∣ p - 1 := by
    obtain ⟨k, hk⟩ := hodd
    exact ⟨k, by omega⟩
  exact Nat.mul_div_cancel' h2

/-- Для нечётного простого `p`: `p / 2 = (p - 1) / 2`. -/
lemma div_two_eq_half {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) : p / 2 = (p - 1) / 2 := by
  obtain ⟨k, hk⟩ := Nat.Prime.odd_of_ne_two (Fact.out : Nat.Prime p) hp
  omega

/-! ## §1. ord(2) = p−1 ⟹ 2^((p−1)/2) = −1 и 2 — невычет -/

/-- **§1 (P0).** Если `p` — нечётное простое и `orderOf (2 : ZMod p) = p - 1`
(двойка — первообразный корень), то `2 ^ ((p - 1) / 2) = -1` в `ZMod p`.

Доказательство: `(2^((p-1)/2))^2 = 2^(p-1) = 1` (Ферма), но `2^((p-1)/2) ≠ 1`,
иначе `orderOf 2 = p - 1` делил бы `(p-1)/2 < p-1`; в поле `x^2 = 1`
влечёт `x = 1` или `x = -1`. -/
theorem two_pow_half_eq_neg_one {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (hfull : orderOf (2 : ZMod p) = p - 1) :
    (2 : ZMod p) ^ ((p - 1) / 2) = -1 := by
  have h2nz : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp
  have hsq : ((2 : ZMod p) ^ ((p - 1) / 2)) ^ 2 = 1 := by
    rw [← pow_mul, Nat.mul_comm, two_mul_half hp, ZMod.pow_card_sub_one_eq_one h2nz]
  have hne : (2 : ZMod p) ^ ((p - 1) / 2) ≠ 1 := by
    intro h1
    have hdvd : orderOf (2 : ZMod p) ∣ (p - 1) / 2 :=
      (orderOf_dvd_iff_pow_eq_one (x := (2 : ZMod p))).mpr h1
    rw [hfull] at hdvd
    have hpos : 0 < (p - 1) / 2 := by
      have hp3 : 3 ≤ p := by
        have h2le := Nat.Prime.two_le (Fact.out : Nat.Prime p)
        omega
      omega
    have hle : p - 1 ≤ (p - 1) / 2 := Nat.le_of_dvd hpos hdvd
    omega
  rcases sq_eq_one_iff.mp hsq with h | h
  · exact absurd h hne
  · exact h

/-- **§1 (P0), критерий Эйлера.** При `orderOf (2 : ZMod p) = p - 1`
двойка — квадратичный невычет: `¬ IsSquare (2 : ZMod p)`. -/
theorem two_not_isSquare {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (hfull : orderOf (2 : ZMod p) = p - 1) : ¬ IsSquare (2 : ZMod p) := by
  haveI : Fact (2 < p) := ⟨by
    have h2le := Nat.Prime.two_le (Fact.out : Nat.Prime p)
    omega⟩
  intro hisq
  have h2nz : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp
  have h1 : (2 : ZMod p) ^ (p / 2) = 1 :=
    (ZMod.euler_criterion (p := p) (a := (2 : ZMod p)) h2nz).mp hisq
  have h2 : (2 : ZMod p) ^ (p / 2) = -1 := by
    rw [div_two_eq_half hp]
    exact two_pow_half_eq_neg_one hp hfull
  rw [h2] at h1
  exact ZMod.neg_one_ne_one h1

/-- **§1 (P0), символ Лежандра.** `(2 / p) = −1`. -/
theorem legendre_two_eq_neg_one {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (hfull : orderOf (2 : ZMod p) = p - 1) : legendreSym p 2 = -1 := by
  have h : legendreSym p 2 = -1 ↔ ¬ IsSquare (2 : ZMod p) := by
    simpa using (legendreSym.eq_neg_one_iff' (p := p) (a := 2))
  exact h.mpr (two_not_isSquare hp hfull)

/-! ## §2. Следствие: p ≡ 3 или 5 (mod 8) -/

/-- Нечётный остаток по модулю 8 лежит в `{1, 3, 5, 7}`. -/
lemma mod8_odd_cases {p : ℕ} (hp2 : p % 2 = 1) :
    p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by
  have hlt : p % 8 < 8 := Nat.mod_lt p (by norm_num)
  have hmod : p % 8 % 2 = 1 := by
    rw [Nat.mod_mod_of_dvd p (by norm_num : 2 ∣ 8)]
    exact hp2
  interval_cases h : p % 8 <;> norm_num at hmod <;> simp_all

/-- **§2 (P1).** Полная характеризация невычета (второй дополнительный закон):
`2` — невычет по модулю `p` ⟺ `p ≡ 3` или `5 (mod 8)`. -/
theorem not_isSquare_two_iff_mod8 {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    ¬ IsSquare (2 : ZMod p) ↔ p % 8 = 3 ∨ p % 8 = 5 := by
  have hp2 : p % 2 = 1 := by
    obtain ⟨k, hk⟩ := Nat.Prime.odd_of_ne_two (Fact.out : Nat.Prime p) hp
    omega
  have hcases := mod8_odd_cases hp2
  rw [(ZMod.exists_sq_eq_two_iff (p := p) hp).not]
  constructor
  · intro hnot
    rcases hcases with h1 | h3 | h5 | h7
    · exact absurd (Or.inl h1) hnot
    · exact Or.inl h3
    · exact Or.inr h5
    · exact absurd (Or.inr h7) hnot
  · rintro (h3 | h5) (h1 | h7) <;> omega

/-- **§2 (P1).** Следствие для порядка: `orderOf (2 : ZMod p) = p - 1` влечёт
`p ≡ 3` или `5 (mod 8)`. -/
theorem mod8_three_or_five_of_order_full {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (hfull : orderOf (2 : ZMod p) = p - 1) : p % 8 = 3 ∨ p % 8 = 5 :=
  (not_isSquare_two_iff_mod8 hp).mp (two_not_isSquare hp hfull)

/-- **§2 (P1).** Символьная форма второго дополнительного закона:
`(2 / p) = −1 ⟺ p ≡ 3` или `5 (mod 8)`. -/
theorem legendre_two_eq_neg_one_iff_mod8 {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    legendreSym p 2 = -1 ↔ p % 8 = 3 ∨ p % 8 = 5 := by
  have h : legendreSym p 2 = -1 ↔ ¬ IsSquare (2 : ZMod p) := by
    simpa using (legendreSym.eq_neg_one_iff' (p := p) (a := 2))
  rw [h]
  exact not_isSquare_two_iff_mod8 hp

/-! ## §3. Свидетели: p = 11, 13, 19 -/

instance instFactPrime11 : Fact (Nat.Prime 11) := ⟨by norm_num⟩
instance instFactPrime13 : Fact (Nat.Prime 13) := ⟨by norm_num⟩
instance instFactPrime19 : Fact (Nat.Prime 19) := ⟨by norm_num⟩

/-- `orderOf (b : ZMod p) = N` по проверке степеней: `b^N = 1` и `b^d ≠ 1`
для всех собственных делителей `d ∣ N` (тот же приём, что в `x_alt_kn.lean`). -/
lemma orderOf_eq_of_pow {p b N : ℕ} (hN : N ≠ 0)
    (hpow : (b : ZMod p) ^ N = 1)
    (hne : ∀ d : ℕ, d ∣ N → d < N → (b : ZMod p) ^ d ≠ 1) :
    orderOf (b : ZMod p) = N := by
  have hdvd : orderOf (b : ZMod p) ∣ N :=
    (orderOf_dvd_iff_pow_eq_one (x := (b : ZMod p))).mpr hpow
  apply le_antisymm
  · exact Nat.le_of_dvd (Nat.pos_of_ne_zero hN) hdvd
  · by_contra hlt
    have hord_ne : orderOf (b : ZMod p) ≠ N := by
      intro heq
      exact hlt (le_of_eq heq.symm)
    have hlt' : orderOf (b : ZMod p) < N :=
      lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_ne_zero hN) hdvd) hord_ne
    exact (hne (orderOf (b : ZMod p)) hdvd hlt') (pow_orderOf_eq_one (x := (b : ZMod p)))

/-- `2` — первообразный корень по модулю 11: `ord₁₁(2) = 10`. -/
lemma ord_two_zmod11 : orderOf (2 : ZMod 11) = 10 := by
  refine orderOf_eq_of_pow (p := 11) (b := 2) (N := 10) (by norm_num) ?_ ?_
  · decide
  · intro d hd hlt
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd (by norm_num)
    have hcases : d = 1 ∨ d = 2 ∨ d = 5 := by
      interval_cases d <;> norm_num at hd <;> decide
    rcases hcases with rfl | rfl | rfl <;> decide

/-- `2` — первообразный корень по модулю 13: `ord₁₃(2) = 12`. -/
lemma ord_two_zmod13 : orderOf (2 : ZMod 13) = 12 := by
  refine orderOf_eq_of_pow (p := 13) (b := 2) (N := 12) (by norm_num) ?_ ?_
  · decide
  · intro d hd hlt
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd (by norm_num)
    have hcases : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 6 := by
      interval_cases d <;> norm_num at hd <;> decide
    rcases hcases with rfl | rfl | rfl | rfl | rfl <;> decide

/-- `2` — первообразный корень по модулю 19: `ord₁₉(2) = 18`. -/
lemma ord_two_zmod19 : orderOf (2 : ZMod 19) = 18 := by
  refine orderOf_eq_of_pow (p := 19) (b := 2) (N := 18) (by norm_num) ?_ ?_
  · decide
  · intro d hd hlt
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd (by norm_num)
    have hcases : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 6 ∨ d = 9 := by
      interval_cases d <;> norm_num at hd <;> decide
    rcases hcases with rfl | rfl | rfl | rfl | rfl <;> decide

/-- Свидетель `p = 11`: `2⁵ = 32 ≡ 10 = −1 (mod 11)`. -/
lemma two_pow_five_zmod11 : (2 : ZMod 11) ^ 5 = -1 := by decide

/-- Свидетель `p = 13`: `2⁶ = 64 ≡ 12 = −1 (mod 13)`. -/
lemma two_pow_six_zmod13 : (2 : ZMod 13) ^ 6 = -1 := by decide

/-- Свидетель `p = 19`: `2⁹ = 512 ≡ 18 = −1 (mod 19)`. -/
lemma two_pow_nine_zmod19 : (2 : ZMod 19) ^ 9 = -1 := by decide

/-- §1 при `p = 11`: `2^((11−1)/2) = 2⁵ = −1`. -/
theorem half_pow_two_zmod11 : (2 : ZMod 11) ^ ((11 - 1) / 2) = -1 :=
  two_pow_half_eq_neg_one (p := 11) (by norm_num) ord_two_zmod11

/-- §1 при `p = 13`: `2^((13−1)/2) = 2⁶ = −1`. -/
theorem half_pow_two_zmod13 : (2 : ZMod 13) ^ ((13 - 1) / 2) = -1 :=
  two_pow_half_eq_neg_one (p := 13) (by norm_num) ord_two_zmod13

/-- §1 при `p = 19`: `2^((19−1)/2) = 2⁹ = −1`. -/
theorem half_pow_two_zmod19 : (2 : ZMod 19) ^ ((19 - 1) / 2) = -1 :=
  two_pow_half_eq_neg_one (p := 19) (by norm_num) ord_two_zmod19

/-- §2 при `p = 11`: `11 ≡ 3 (mod 8)`. -/
theorem mod8_witness_11 : 11 % 8 = 3 ∨ 11 % 8 = 5 :=
  mod8_three_or_five_of_order_full (p := 11) (by norm_num) ord_two_zmod11

/-- §2 при `p = 13`: `13 ≡ 5 (mod 8)`. -/
theorem mod8_witness_13 : 13 % 8 = 3 ∨ 13 % 8 = 5 :=
  mod8_three_or_five_of_order_full (p := 13) (by norm_num) ord_two_zmod13

/-- §2 при `p = 19`: `19 ≡ 3 (mod 8)`. -/
theorem mod8_witness_19 : 19 % 8 = 3 ∨ 19 % 8 = 5 :=
  mod8_three_or_five_of_order_full (p := 19) (by norm_num) ord_two_zmod19

/-- Сводка свидетеля `p = 11`: порядок, степень и класс вычетов. -/
theorem witness_11 :
    orderOf (2 : ZMod 11) = 10 ∧ (2 : ZMod 11) ^ 5 = -1 ∧ 11 % 8 = 3 :=
  ⟨ord_two_zmod11, two_pow_five_zmod11, by norm_num⟩

/-- Сводка свидетеля `p = 13`: порядок, степень и класс вычетов. -/
theorem witness_13 :
    orderOf (2 : ZMod 13) = 12 ∧ (2 : ZMod 13) ^ 6 = -1 ∧ 13 % 8 = 5 :=
  ⟨ord_two_zmod13, two_pow_six_zmod13, by norm_num⟩

/-- Сводка свидетеля `p = 19`: порядок, степень и класс вычетов. -/
theorem witness_19 :
    orderOf (2 : ZMod 19) = 18 ∧ (2 : ZMod 19) ^ 9 = -1 ∧ 19 % 8 = 3 :=
  ⟨ord_two_zmod19, two_pow_nine_zmod19, by norm_num⟩

/-- **Сводная теорема (Quadratic obstruction).** Если `p` — нечётное простое
и `orderOf (2 : ZMod p) = p - 1`, то `2^((p−1)/2) = −1`, двойка — невычет
(в терминах `IsSquare` и символа Лежандра), и `p ≡ 3` или `5 (mod 8)`. -/
theorem quadratic_obstruction {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (hfull : orderOf (2 : ZMod p) = p - 1) :
    (2 : ZMod p) ^ ((p - 1) / 2) = -1 ∧ ¬ IsSquare (2 : ZMod p) ∧
      legendreSym p 2 = -1 ∧ (p % 8 = 3 ∨ p % 8 = 5) :=
  ⟨two_pow_half_eq_neg_one hp hfull, two_not_isSquare hp hfull,
   legendre_two_eq_neg_one hp hfull, mod8_three_or_five_of_order_full hp hfull⟩

end F2Mod8
