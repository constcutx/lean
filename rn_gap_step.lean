import rnagell_lean

/-!
# rn_gap_step.lean — RN-DEEP: новые кирпичи к гэпу k ≡ 5 (mod 8)

RN-DEEP (13.09.2026). Верифицированные шаги, дополняющие `rnagell_lean.lean`
(компилируется в lake env, 0 sorry, без новых аксиом; доказательства — термы).

## 1. Мостовые тождества s ↔ t (новые)
  (M1) `lucas_s_succ_eq_t_sub_four_t` : s_{m+1} = t_{m+1} − 4·t_m
  (M2) `lucas_s_eq_two_t_succ_sub_t`  : s_m     = 2·t_{m+1} − t_m
  (M3) `lucas_t_double`               : t_{2n}  = t_n · s_n

Тождества (M1)–(M3) — основа «спуска» гипотетического решения t_k = −1:
вместе с норм-тождеством `lucas_s_t_sq_sum` (s_k² + 7t_k² = 2^{k+2}) они дают
s_k = 4·s_{k−1} + 7 для нечётного k с t_k = −1, откуда спуск к
k = 2m+1, m ≡ 2 (mod 4) и мерсенновская факторизация
2^m − 1 = t_{m+1}·s_m (см. ath/research/rn_gap_attack.md, §4).

## 2. 2-адический сертификат (база Гензеля для корня X² − X + 2)
  `rn_gap_root_91`   : 91² − 91 + 2 = 2¹³
  `rn_gap_root_8283` : 8283² − 8283 + 2 = 4187·2¹⁴
91 — корень mod 2¹³, но не mod 2¹⁴; поднятый по Гензелю корень mod 2¹⁴ равен
8283 = 91 + 2¹³. Для 2-адического корня a (a ≡ 11 mod 16) это даёт
v₂(a − 91) = 13 — точное объяснение «застревания»
v₂(s_k² + 7) = 14 в классе k ≡ 5 (mod 8) при v₂(k−13) ≥ 12
(RN-DEEP, часть C: β_k = a^k + u = a¹³(a^{k−13} − 1) + (a − 91), u = 2a−1).
-/

noncomputable section

namespace Rnagell

-- =====================================================================
-- 1. Мостовые тождества s ↔ t
-- =====================================================================

/-- (M1) s_{m+1} = t_{m+1} − 4·t_m (двухшаговая индукция; рекуррентности s,t).
Проверка: m = 0: 1 = 1; m = 1: −3 = 1 − 4. -/
lemma lucas_s_succ_eq_t_sub_four_t (m : ℕ) :
    lucas_s (m + 1) = lucas_t (m + 1) - 4 * lucas_t m := by
  refine two_step_induction
    (P := fun n : ℕ => lucas_s (n + 1) = lucas_t (n + 1) - 4 * lucas_t n) ?_ ?_ ?_ m
  · norm_num [lucas_s, lucas_t]
  · norm_num [lucas_s, lucas_t]
  · intro n ih ih1
    have ih1' : lucas_s (n + 2) = lucas_t (n + 2) - 4 * lucas_t (n + 1) := ih1
    have hs : lucas_s (n + 2 + 1) = lucas_s (n + 2) - 2 * lucas_s (n + 1) :=
      lucas_s_add_two (n + 1)
    have ht : lucas_t (n + 2 + 1) = lucas_t (n + 2) - 2 * lucas_t (n + 1) :=
      lucas_t_add_two (n + 1)
    have ht2 : lucas_t (n + 2) = lucas_t (n + 1) - 2 * lucas_t n :=
      lucas_t_add_two n
    rw [hs, ht, ih1', ih]
    simp only [ht2]
    ring

/-- (M2) s_m = 2·t_{m+1} − t_m. Проверка: m = 0: 2 = 2; m = 1: 1 = 2 − 1. -/
lemma lucas_s_eq_two_t_succ_sub_t (m : ℕ) :
    lucas_s m = 2 * lucas_t (m + 1) - lucas_t m := by
  refine two_step_induction
    (P := fun n : ℕ => lucas_s n = 2 * lucas_t (n + 1) - lucas_t n) ?_ ?_ ?_ m
  · norm_num [lucas_s, lucas_t]
  · norm_num [lucas_s, lucas_t]
  · intro n ih ih1
    have ih1' : lucas_s (n + 1) = 2 * lucas_t (n + 2) - lucas_t (n + 1) := ih1
    have hs : lucas_s (n + 2) = lucas_s (n + 1) - 2 * lucas_s n :=
      lucas_s_add_two n
    have ht : lucas_t (n + 2 + 1) = lucas_t (n + 2) - 2 * lucas_t (n + 1) :=
      lucas_t_add_two (n + 1)
    have ht2 : lucas_t (n + 2) = lucas_t (n + 1) - 2 * lucas_t n :=
      lucas_t_add_two n
    rw [hs, ih1', ih, ht]
    simp only [ht2]
    ring

/-- 2ω−1 ≠ 0 в K7 (следует из (2ω−1)² = −7 ≠ 0) -/
lemma two_omega_sub_one_ne_zero : (2 * omega - 1 : K) ≠ 0 := by
  intro h
  have h2 := delta_sq
  rw [h] at h2
  have hneg : (-7 : K) = 0 := by simpa using h2.symm
  have h7 : (7 : K) = 0 := neg_eq_zero.mp hneg
  have h7ne : (7 : K) ≠ 0 := by
    exact_mod_cast (by norm_num : (7 : ℚ) ≠ 0)
  exact h7ne h7

/-- (M3) t_{2n} = t_n·s_n. Доказательство: умножаем на 2ω−1 (≠ 0):
t_{2n}(2ω−1) = ω^{2n} − σ^{2n} = (ω^n − σ^n)(ω^n + σ^n) = t_n(2ω−1)·s_n,
сокращаем (2ω−1). -/
lemma lucas_t_double (n : ℕ) : lucas_t (2 * n) = lucas_t n * lucas_s n := by
  apply int_cast_injective_K
  push_cast
  have hne := two_omega_sub_one_ne_zero
  have hstep : (omega ^ n - (sigma omega) ^ n) * (omega ^ n + (sigma omega) ^ n)
      = omega ^ (2 * n) - (sigma omega) ^ (2 * n) := by
    have hw : (omega ^ n) ^ 2 = omega ^ (2 * n) := by
      calc (omega ^ n) ^ 2 = omega ^ (n * 2) := by rw [pow_mul]
        _ = omega ^ (2 * n) := by rw [Nat.mul_comm]
    have hs : ((sigma omega) ^ n) ^ 2 = (sigma omega) ^ (2 * n) := by
      calc ((sigma omega) ^ n) ^ 2 = (sigma omega) ^ (n * 2) := by rw [pow_mul]
        _ = (sigma omega) ^ (2 * n) := by rw [Nat.mul_comm]
    calc (omega ^ n - (sigma omega) ^ n) * (omega ^ n + (sigma omega) ^ n)
        = (omega ^ n) ^ 2 - ((sigma omega) ^ n) ^ 2 := by ring
      _ = omega ^ (2 * n) - (sigma omega) ^ (2 * n) := by rw [hw, hs]
  have h2n := lucas_t_eq_sub (2 * n)
  have hn := lucas_t_eq_sub n
  have hsn := lucas_s_eq_trace n
  have hA : ((lucas_t (2 * n) : ℤ) : K) * (2 * omega - 1)
      = (((lucas_t n : ℤ) : K) * ((lucas_s n : ℤ) : K)) * (2 * omega - 1) := by
    rw [h2n]
    have hswap : (((lucas_t n : ℤ) : K) * ((lucas_s n : ℤ) : K)) * (2 * omega - 1)
        = (((lucas_t n : ℤ) : K) * (2 * omega - 1)) * ((lucas_s n : ℤ) : K) := by
      ring
    rw [hswap, hn, hsn]
    exact hstep.symm
  exact mul_right_cancel₀ hne hA

-- =====================================================================
-- 2. Формула сложения (нечётный сдвиг) и мерсенновская форма гэпа
-- =====================================================================

/-- Ключевая алгебраическая идентичность:
(ω^{m+1} − σ^{m+1})(ω^m + σ^m) = ω^{2m+1} − σ^{2m+1} + 2^m·(2ω−1).
Вывод: разность левой части и ω^{2m+1} − σ^{2m+1} равна
ω^m σ^m (ω − σ) = (ωσ)^m(2ω−1) = 2^m(2ω−1). -/
lemma omega_shift_identity (m : ℕ) :
    (omega ^ (m + 1) - (sigma omega) ^ (m + 1)) * (omega ^ m + (sigma omega) ^ m)
      = (omega ^ (2 * m + 1) - (sigma omega) ^ (2 * m + 1))
        + (2 : K) ^ m * (2 * omega - 1) := by
  have hbase : (omega ^ (m + 1) - (sigma omega) ^ (m + 1)) * (omega ^ m + (sigma omega) ^ m)
      - (omega ^ (2 * m + 1) - (sigma omega) ^ (2 * m + 1))
      = (omega - sigma omega) * (omega * sigma omega) ^ m := by
    have e1 : omega ^ (2 * m + 1) = (omega ^ m) * (omega ^ m) * omega := by
      rw [show 2 * m + 1 = m + (m + 1) by omega, pow_add, pow_succ]
      ring
    have e2 : (sigma omega) ^ (2 * m + 1) = ((sigma omega) ^ m) * ((sigma omega) ^ m) * (sigma omega) := by
      rw [show 2 * m + 1 = m + (m + 1) by omega, pow_add, pow_succ]
      ring
    rw [e1, e2, pow_succ, pow_succ]
    rw [← mul_pow]
    ring
  rw [sub_eq_iff_eq_add] at hbase
  have hsig : omega - sigma omega = 2 * omega - 1 := by
    rw [sigma_omega_rn]
    ring
  have hws : (omega * sigma omega) ^ m = (2 : K) ^ m := by rw [omega_mul_sigma]
  rw [hsig, hws] at hbase
  rw [mul_comm (2 * omega - 1) ((2 : K) ^ m)] at hbase
  exact hbase.trans (add_comm ((2 : K) ^ m * (2 * omega - 1))
    (omega ^ (2 * m + 1) - (sigma omega) ^ (2 * m + 1)))

/-- Формула сложения: t_{2m+1} = t_{m+1}·s_m − 2^m. -/
lemma lucas_t_odd_add (m : ℕ) :
    lucas_t (2 * m + 1) = lucas_t (m + 1) * lucas_s m - 2 ^ m := by
  apply int_cast_injective_K
  push_cast
  have hne := two_omega_sub_one_ne_zero
  have hdiff := omega_shift_identity m
  have hL := lucas_t_eq_sub (2 * m + 1)
  have hR := lucas_t_eq_sub (m + 1)
  have hS := lucas_s_eq_trace m
  have key : (((lucas_t (2 * m + 1) : ℤ) : K) + (2 : K) ^ m) * (2 * omega - 1)
      = (((lucas_t (m + 1) : ℤ) : K) * ((lucas_s m : ℤ) : K)) * (2 * omega - 1) := by
    rw [add_mul, hL]
    have hswap : (((lucas_t (m + 1) : ℤ) : K) * ((lucas_s m : ℤ) : K)) * (2 * omega - 1)
        = (((lucas_t (m + 1) : ℤ) : K) * (2 * omega - 1)) * ((lucas_s m : ℤ) : K) := by
      ring
    rw [hswap, hR, hS]
    exact hdiff.symm
  have hcancel : ((lucas_t (2 * m + 1) : ℤ) : K) + (2 : K) ^ m
      = ((lucas_t (m + 1) : ℤ) : K) * ((lucas_s m : ℤ) : K) :=
    mul_right_cancel₀ hne key
  rw [← hcancel]
  ring

/-- МЕРСЕННОВСКАЯ ФОРМА ОСТАТКА: если t_{2m+1} = −1, то
2^m − 1 = t_{m+1}·s_m — факторизация числа Мерсенна на два сомножителя
(оба ∼ 2^{m/2}). Это переформулировка гэпа k ≡ 5 (mod 8): k = 2m+1,
m = 4j+2, и утверждение «2^m − 1 ≠ t_{m+1}·s_m» эквивалентно
отсутствию решений в классе k ≡ 5 (mod 8) при k ≥ 21. -/
lemma rn_gap_mersenne (m : ℕ) (h : lucas_t (2 * m + 1) = -1) :
    lucas_t (m + 1) * lucas_s m = 2 ^ m - 1 := by
  have h0 := lucas_t_odd_add m
  rw [h] at h0
  omega

-- =====================================================================
-- 3. 2-адический сертификат (точные значения полинома X² − X + 2)
-- =====================================================================

/-- 91 — корень X² − X + 2 mod 2¹³ (точное значение многочлена равно 2¹³). -/
lemma rn_gap_root_91 : (91 : ℤ) ^ 2 - 91 + 2 = 2 ^ 13 := by norm_num

/-- 8283 = 91 + 2¹³ — поднятый по Гензелю корень mod 2¹⁴:
8283² − 8283 + 2 = 4187·2¹⁴. Вместе с `rn_gap_root_91` это даёт
v₂(a − 91) = 13 для 2-адического корня a (a ≡ 11 mod 16). -/
lemma rn_gap_root_8283 : (8283 : ℤ) ^ 2 - 8283 + 2 = 4187 * 2 ^ 14 := by norm_num

end Rnagell

end
