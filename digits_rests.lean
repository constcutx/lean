import Mathlib

-- ============================================================
-- digits_rests.lean — ЦИФРЫ ↔ ОСТАТКИ: базовые ℕ/ℤ-факты деления
-- для длинного деления 1/p в базе b (полный период, full reptend).
--
-- МАТЕМАТИКА (деление в столбик): остатки r₀ = 1, r_{i+1} = (b·r_i) mod p
-- (r_i ∈ [0, p)), цифры d_i = (b·r_i − r_{i+1})/p = ⌊b·r_i/p⌋, причём
-- b·r_i = d_i·p + r_{i+1}, 0 ≤ r_{i+1} < p. Период полный: b^T ≡ 1 (mod p),
-- T = p−1 (минимальный); для p ≡ 3 (mod 4) база b — примитивный корень.
--
-- РОЛЬ В ПРОЕКТЕ: фундамент фазы 3 (свёртка Эйзенштейна–Лерха,
-- conv_plan.md §1 S1–S4: X = Σ_i sgn(i)·d_i = Σ_{r∈1..p−1} (r/p)·⌊b·r/p⌋):
-- здесь собираются леммы о цифре d через деление/⌊⌋ и об остатках —
-- БЕЗ периодов и последовательностей, только ℕ/ℤ-арифметика деления.
-- Стиль: x_alt_finset.lean (ℕ-деление + касты в ℤ). rc = 0, import Mathlib.
-- ============================================================

namespace DigitsRests

-- ============================================================
-- 1. ДЕЛЕНИЕ С ОСТАТКОМ (форма длинного деления)
-- ============================================================

/-- `Nat.div_add_mod` (в ориентации mathlib): p·(b·r / p) + (b·r)%p = b·r. -/
theorem dr_div_add_mod (b r p : ℕ) : p * ((b * r) / p) + (b * r) % p = b * r := by
  exact Nat.div_add_mod (b * r) p

/-- Требуемая форма: b·r = (b·r / p)·p + (b·r)%p (частное слева от p). -/
theorem dr_div_mod (b r p : ℕ) : ((b * r) / p) * p + (b * r) % p = b * r := by
  simpa [Nat.mul_comm] using Nat.div_add_mod (b * r) p

/-- Рекурсия длинного деления: если s = r_{i+1} = (b·r_i) % p, то
(b·r / p)·p + s = b·r (разложение делимого по цифре и следующему остатку). -/
theorem dr_digit_decomp (b r s p : ℕ) (hs : s = (b * r) % p) :
    ((b * r) / p) * p + s = b * r := by
  rw [hs]
  simpa [Nat.mul_comm] using Nat.div_add_mod (b * r) p

-- ============================================================
-- 2. ОСТАТКИ ЛЕЖАТ В [0, p)
-- ============================================================

/-- Остаток (b·r) % p < p при 0 < p (`Nat.mod_lt`). -/
theorem dr_mod_lt (b r p : ℕ) (hp : 0 < p) : (b * r) % p < p := by
  exact Nat.mod_lt (b * r) hp

/-- Остаток r_i = b^i mod p < p при 0 < p. -/
theorem dr_mod_pow_lt (b i p : ℕ) (hp : 0 < p) : b ^ i % p < p := by
  exact Nat.mod_lt (b ^ i) hp

/-- Остаток x % p ≠ 0, если p не делит x (нужно для r_i ≥ 1). -/
theorem dr_mod_ne_zero_of_not_dvd {x p : ℕ} (hnd : ¬ p ∣ x) : x % p ≠ 0 := by
  intro hz
  exact hnd (Nat.dvd_of_mod_eq_zero hz)

-- ============================================================
-- 3. ЦИФРА ИЗ РАЗЛОЖЕНИЯ: b·r = d·p + s, s < p ⟹ (b·r)/p = d
-- ============================================================

/-- Если b·r = d·p + s с остатком s < p, то частное (b·r)/p = d
(в разложении длинного деления b·r_i = d_i·p + r_{i+1} частное — цифра).
`Nat.div_eq_of_lt_le` сам выводит 0 < p из s < p, поэтому hp не нужен. -/
theorem dr_div_of_mod_lt {b r d s p : ℕ} (h : b * r = d * p + s) (hs : s < p) :
    (b * r) / p = d := by
  apply Nat.div_eq_of_lt_le <;> nlinarith

-- ============================================================
-- 4. ⌊⌋ РАВЕН ЦЕЛОЧИСЛЕННОМУ ДЕЛЕНИЮ
-- ============================================================

/-- ⌊(x : ℚ)/(p : ℚ)⌋₊ (Nat.floor, «⌊⌋» в ℕ-значении) = x / p:
floor рационального частного — это целочисленное деление. -/
theorem dr_floor_eq_div (x p : ℕ) : ⌊((x : ℚ) / (p : ℚ))⌋₊ = x / p := by
  exact Rat.natFloor_natCast_div_natCast x p

/-- Мост в ℤ (нужен для свёртки): ⌊(x : ℚ)/(p : ℚ)⌋ = ((x / p : ℕ) : ℤ).
(⌊⌋ здесь — Int.floor; слева Int-деление, справа каст ℕ-деления.) -/
theorem dr_floor_eq_div_int (x p : ℕ) : ⌊((x : ℚ) / (p : ℚ))⌋ = ((x / p : ℕ) : ℤ) := by
  rw [Rat.floor_natCast_div_natCast x p]
  rw [← Int.natCast_ediv x p]

-- ============================================================
-- 5. ПЕРЕХОД К СЛЕДУЮЩЕМУ ОСТАТКУ (шаг длинного деления)
-- ============================================================

/-- s = (b·r) % p ⟹ (b·r − s)/p = (b·r)/p: цифра, посчитанная как
(b·r_i − r_{i+1})/p, совпадает с (b·r_i)/p = ⌊b·r_i/p⌋ (см. dr_succ_floor). -/
theorem dr_succ_of_mod (b r s p : ℕ) (hp : 0 < p) (hs : s = (b * r) % p) :
    (b * r - s) / p = (b * r) / p := by
  have hD : b * r = p * ((b * r) / p) + (b * r) % p := (Nat.div_add_mod (b * r) p).symm
  have hsub : b * r - s = p * ((b * r) / p) := by
    rw [hs]
    conv_lhs =>
      arg 1
      rw [hD]
    exact Nat.add_sub_cancel (p * ((b * r) / p)) ((b * r) % p)
  rw [hsub]
  exact Nat.mul_div_cancel_left ((b * r) / p) hp

/-- Итог шага: цифра d = (b·r − s)/p при s = (b·r)%p равна ⌊(b·r : ℚ)/(p : ℚ)⌋
(в ℤ-форме, готово к свёртке). -/
theorem dr_succ_floor (b r s p : ℕ) (hp : 0 < p) (hs : s = (b * r) % p) :
    (((b * r - s) / p : ℕ) : ℤ) = ⌊(((b * r : ℕ) : ℚ) / (p : ℚ))⌋ := by
  rw [dr_succ_of_mod b r s p hp hs]
  exact (dr_floor_eq_div_int (b * r) p).symm

-- ============================================================
-- 6. ТОЧНОЕ РАВЕНСТВО p·⌊b·r/p⌋ = b·r − (b·r)%p (ядро свёртки, NL1)
-- ============================================================

/-- p·((b·r)/p) = b·r − (b·r)%p (ℕ-версия: из Nat.div_add_mod). -/
theorem dr_mul_div_eq_sub_mod (b r p : ℕ) : p * ((b * r) / p) = b * r - (b * r) % p := by
  have h := Nat.div_add_mod (b * r) p
  omega

/-- ℤ-версия (свёртка, conv_plan NL1): (p : ℤ)·((b·r/p : ℕ) : ℤ)
= (b·r : ℤ) − ((b·r % p : ℕ) : ℤ). -/
theorem dr_mul_div_eq_sub_mod_int (b r p : ℕ) :
    (p : ℤ) * (((b * r) / p : ℕ) : ℤ) = (b * r : ℤ) - (((b * r) % p : ℕ) : ℤ) := by
  have h := Nat.div_add_mod (b * r) p
  have hZ : (p : ℤ) * (((b * r) / p : ℕ) : ℤ) + (((b * r) % p : ℕ) : ℤ)
      = ((b * r : ℕ) : ℤ) := by
    exact_mod_cast h
  omega

-- ============================================================
-- 7. ЗАМЕНА ⌊⌋ НА ℕ-ДЕЛЕНИЕ ВНУТРИ ℤ-ВЫРАЖЕНИЙ (мосты для сумм)
-- ============================================================

/-- Композиция: (⌊(b·r : ℚ)/(p : ℚ)⌋ : ℤ) = ((b·r)/p : ℕ) : ℤ
(частный случай dr_floor_eq_div_int для x = b·r, с явным кастом слева). -/
theorem dr_cast_int (b r p : ℕ) : (⌊(((b * r : ℕ) : ℚ) / (p : ℚ))⌋ : ℤ) = (((b * r) / p : ℕ) : ℤ) := by
  simpa using (dr_floor_eq_div_int (b * r) p)

/-- ⌊(x : ℚ)/(p : ℚ)⌋₊ (ℕ) ↔ ⌊...⌋ (ℤ): равенство значений после каста. -/
theorem dr_floor_nat_eq_int (x p : ℕ) :
    (⌊((x : ℚ) / (p : ℚ))⌋₊ : ℤ) = ⌊((x : ℚ) / (p : ℚ))⌋ := by
  have hq : 0 ≤ (x : ℚ) / (p : ℚ) := by
    exact div_nonneg (by exact_mod_cast Nat.zero_le x) (by exact_mod_cast Nat.zero_le p)
  exact Int.natCast_floor_eq_floor hq

end DigitsRests
