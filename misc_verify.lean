/-
# misc_verify.lean — витрины GPS/SI, Пизано и Коллатц (план LEANIFY §108, P3)

Проект WMW (задача MISC-VERIFY). Namespace `MiscVerify`. Машина M2,
mathlib @5aedf732. Реестры не трогаются; файл самодостаточен (только Mathlib).

Три сюжета строки §108 LEANIFY_PLAN («Прикладное: GPS/SI, Пизано, Коллатц»):

* §1 ЗАМОК GPS/SI: секунда SI 9192631770 = 2·3²·5·7²·47·44351;
  `ord_44351(2) = ord_44351(10) = 22175 = (44351−1)/2` — 2 и 10 квадратичные
  вычеты, период 1/44351 в базе 10 равен половине порядка группы;
  `ord_44351(38) = 44350` — full reptend в базе 38 (контр-находка M19).

* §2 GPS C/A-код: 1023 = 2¹⁰−1 = 3·11·31; порядки 2 по модулям 3, 11, 31:
  2, 10, 5 (lcm = 10); общая теорема `ord_{2^k−1}(2) = k` даёт домен «dlog
  mod 1023»: подгруппа ⟨2⟩ ⊂ (Z/(2¹⁰²³−1)Z)^× имеет порядок ровно 1023 —
  сдвиг C/A-кода есть дискретный логарифм (M19/P31, §4 источника).

* §3 ПЕРИОДЫ ПИЗАНО: полные вычислимые витрины π(10) = 60 и π(100) = 300
  (свидетель + минимальность по всем меньшим m); витрины тождества
  π(P) = lcm(ord φ, ord ψ) (M13): P = 11 (π = 10 = lcm(5,10)), P = 89
  (π = 44, база 10 = «фибоначчиев корень» 89 = 10²−10−1), P = 109 (π = 108).

* §4 КОЛЛАТЦ mod 9 (DR15): динамика ⟨x ↦ 3x+1, x ↦ 5x = x/2⟩ на ZMod 9;
  замыкание орбит 1 и 5 = {1,2,4,5,7,8} = (Z/9)^× (инвариант + шесть
  витрин достижимости), замыкание 3 = {1,…,8}; неподвижная точка 4,
  f² ≡ 4; цикл цифровых корней 1 → 4 → 2 → 1.

ТЕХНИЧЕСКИЙ ПРИЁМ. `decide` в ядре не тянет x^n при n ~ 10⁴: штатная
степень `npowRecAuto` — линейная рекурсия (n шагов), упирается в
maxRecDepth. Поэтому тяжёлые степени считаются двоичной экспонентацией
`npowBinRecAuto` (mathlib, дефинициально быстрая в ядре), а мост
`pow_44351 : x^k = npowBinRecAuto k x` доказан для ZMod 44351 (rfl +
`npowRec_eq_npowBinRec`).

БЕЗ sorry / axiom / native_decide. Зависимости: только Mathlib.
-/

import Mathlib

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.unusedVariables false

namespace MiscVerify

-- ============================================================
-- §0. МОСТ К БЫСТРОЙ ЭКСПОНЕНТАЦИИ (для тяжёлых степеней)
-- ============================================================

/-- Штатная степень на `ZMod 44351` дефинициально равна линейной `npowRecAuto`
(так устроен экземпляр `Pow` у `Fin`/`ZMod`). -/
theorem pow_44351_rec (k : ℕ) (x : ZMod 44351) : x ^ k = npowRecAuto k x := rfl

/-- БЫСТРЫЙ МОСТ: `x^k = npowBinRecAuto k x` — двоичная экспонентация
(повторное возведение в квадрат), вычислимая в ядре за O(log k) шагов.
Используется так: `rw [pow_44351]; decide`. -/
theorem pow_44351 (k : ℕ) (x : ZMod 44351) : x ^ k = npowBinRecAuto k x := by
  rw [pow_44351_rec, npowRec_eq_npowBinRec]

-- ============================================================
-- §1. СЕКУНДА SI И ПРОСТОЕ 44351 (M19)
-- ============================================================

/-- Факторизация секунды SI: 9192631770 = 2·3²·5·7²·47·44351. -/
theorem si_factor : 9192631770 = 2 * 3 ^ 2 * 5 * 7 ^ 2 * 47 * 44351 := by
  norm_num

/-- 44351 — простое. -/
theorem prime_44351 : Nat.Prime 44351 := by norm_num

/-- ГЛАВНАЯ ВИТРИНА §1: `ord_44351(2) = 22175 = (44351−1)/2`. Основание 2 —
квадратичный вычет (44351 ≡ 7 mod 8), поэтому подгруппа ⟨2⟩ имеет индекс 2.
Проверка: 2²²¹⁷⁵ = 1, 2⁴⁴³⁵ = 14270 ≠ 1 (= 22175/5), 2²⁵ = 25076 ≠ 1
(= 22175/887): собственные делители порядка исчерпаны простыми 5 и 887. -/
theorem ord_two_44351 : orderOf (2 : ZMod 44351) = 22175 := by
  refine orderOf_eq_of_pow_and_pow_div_prime (n := 22175) (by norm_num) ?_ ?_
  · rw [pow_44351]
    decide
  · intro q hq hqd
    have hcases : q = 5 ∨ q = 887 := by
      have hq' : q ∣ 5 ^ 2 * 887 := by
        rw [show (22175 : ℕ) = 5 ^ 2 * 887 by norm_num] at hqd
        exact hqd
      rcases (Nat.Prime.dvd_mul hq).mp hq' with h | h
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h))
      · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h)
    rcases hcases with rfl | rfl
    · rw [show (22175 : ℕ) / 5 = 4435 by norm_num]
      rw [pow_44351]
      decide
    · rw [show (22175 : ℕ) / 887 = 25 by norm_num]
      rw [pow_44351]
      decide

/-- ВИТРИНА §1 (база 10): `ord_44351(10) = 22175` — период 1/44351 равен
22175, т.е. 44351 «полурептенд» в базе 10 (2·5 — вычеты: (2/p)=(5/p)=1). -/
theorem ord_ten_44351 : orderOf (10 : ZMod 44351) = 22175 := by
  refine orderOf_eq_of_pow_and_pow_div_prime (n := 22175) (by norm_num) ?_ ?_
  · rw [pow_44351]
    decide
  · intro q hq hqd
    have hcases : q = 5 ∨ q = 887 := by
      have hq' : q ∣ 5 ^ 2 * 887 := by
        rw [show (22175 : ℕ) = 5 ^ 2 * 887 by norm_num] at hqd
        exact hqd
      rcases (Nat.Prime.dvd_mul hq).mp hq' with h | h
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h))
      · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h)
    rcases hcases with rfl | rfl
    · rw [show (22175 : ℕ) / 5 = 4435 by norm_num]
      rw [pow_44351]
      decide
    · rw [show (22175 : ℕ) / 887 = 25 by norm_num]
      rw [pow_44351]
      decide

/-- ВИТРИНА §1 (контр-находка M19): `ord_44351(38) = 44350 = p−1` —
44351 полный рептенд в базе 38, хотя не в базе 10. Проверки:
38⁴⁴³⁵⁰ = 1; собственные делители: 38²²¹⁷⁵ = 44350 ≠ 1, 38⁸⁸⁷⁰ ≠ 1, 38⁵⁰ ≠ 1. -/
theorem ord_38_44351 : orderOf (38 : ZMod 44351) = 44350 := by
  refine orderOf_eq_of_pow_and_pow_div_prime (n := 44350) (by norm_num) ?_ ?_
  · rw [pow_44351]
    decide
  · intro q hq hqd
    have hcases : q = 2 ∨ q = 5 ∨ q = 887 := by
      have hq' : q ∣ 2 * (5 ^ 2 * 887) := by
        rw [show (44350 : ℕ) = 2 * (5 ^ 2 * 887) by norm_num] at hqd
        exact hqd
      rcases (Nat.Prime.dvd_mul hq).mp hq' with h2 | hrest
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h2)
      · rcases (Nat.Prime.dvd_mul hq).mp hrest with h5 | h887
        · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp
            (hq.dvd_of_dvd_pow h5)))
        · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h887))
    rcases hcases with rfl | rfl | rfl
    · rw [show (44350 : ℕ) / 2 = 22175 by norm_num]
      rw [pow_44351]
      decide
    · rw [show (44350 : ℕ) / 5 = 8870 by norm_num]
      rw [pow_44351]
      decide
    · rw [show (44350 : ℕ) / 887 = 50 by norm_num]
      rw [pow_44351]
      decide

-- ============================================================
-- §2. GPS C/A: 1023 = 2¹⁰−1, порядки 2 по сомножителям и домен dlog
-- ============================================================

/-- 1023 = 2¹⁰ − 1 = 3·11·31 (C/A-код: 1023 чипа = 1 мс). -/
theorem ca_1023 : 1023 = 2 ^ 10 - 1 ∧ 1023 = 3 * 11 * 31 := by
  constructor <;> norm_num

/-- ОБЩАЯ ТЕОРЕМА §2: для k ≥ 2 `ord_{2^k−1}(2) = k`.
Доказательство: 2^k = (2^k−1)+1 ≡ 1; если d < k — собственный делитель, то
2^d < 2^k−1 и 2^d ≠ 1. При k = 1023: ⟨2⟩ ⊂ (Z/(2¹⁰²³−1)Z)^× — группа
порядка 1023; сдвиг C/A-кода = умножение на 2, а обращение (фаза по коду) —
дискретный логарифм по модулю 1023. -/
theorem orderOf_two_zmod_mersenne (k : ℕ) (hk : 2 ≤ k) :
    orderOf (2 : ZMod (2 ^ k - 1)) = k := by
  refine orderOf_eq_of_pow_and_pow_div_prime (n := k) (by omega) ?_ ?_
  · have hM : 2 ^ k = (2 ^ k - 1) + 1 := by
      have : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by norm_num)
      omega
    have hcast : ((2 ^ k : ℕ) : ZMod (2 ^ k - 1)) = 1 := by
      rw [hM, Nat.cast_add, Nat.cast_one, ZMod.natCast_self, zero_add]
    simpa [Nat.cast_pow] using hcast
  · intro q hq hqd hcon
    have hle : q ≤ k := Nat.le_of_dvd (by omega) hqd
    have hkq1 : 0 < k / q := Nat.div_pos hle hq.pos
    have hltq : k / q < k := Nat.div_lt_self (by omega) hq.one_lt
    have hltM : 2 ^ (k / q) < 2 ^ k - 1 := by
      have h1 : 2 ^ (k / q) ≤ 2 ^ (k - 1) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2 : 2 ^ (k - 1) < 2 ^ k - 1 := by
        have hk1 : 1 ≤ k := by omega
        have hsplit : 2 ^ k = 2 ^ (k - 1) * 2 := by
          rw [← pow_succ, Nat.sub_add_cancel hk1]
        have hX2 : 2 ≤ 2 ^ (k - 1) := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      omega
    have hone : 1 < 2 ^ k - 1 := by
      have h4 : 4 ≤ 2 ^ k := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
      omega
    have hmod : 2 ^ (k / q) ≡ 1 [MOD 2 ^ k - 1] := by
      have hcast : ((2 ^ (k / q) : ℕ) : ZMod (2 ^ k - 1)) = ((1 : ℕ) : ZMod (2 ^ k - 1)) := by
        simpa [Nat.cast_pow] using hcon
      exact (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
    have heq : 2 ^ (k / q) = 1 := Nat.ModEq.eq_of_lt_of_lt hmod hltM hone
    have h2le : 2 ≤ 2 ^ (k / q) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (k / q) := Nat.pow_le_pow_right (by norm_num) hkq1
    rw [heq] at h2le
    norm_num at h2le

/-- ВИТРИНА §2 (k = 10): `ord_1023(2) = 10` — мини-аналог домена dlog
(10 чиповых сдвигов замкнуты в 10-битном регистре: 2¹⁰ = 1024 ≡ 1). -/
theorem ord_1023_2 : orderOf (2 : ZMod 1023) = 10 :=
  orderOf_two_zmod_mersenne 10 (by norm_num)

/-- ВИТРИНА §2 (k = 1023, «dlog mod 1023»): группа ⟨2⟩ по модулю
2¹⁰²³ − 1 имеет порядок ровно 1023. Следствие общей теоремы — гигантский
модуль не вычисляется. -/
theorem ca_shift_group_order : orderOf (2 : ZMod (2 ^ 1023 - 1)) = 1023 :=
  orderOf_two_zmod_mersenne 1023 (by norm_num)

/-- ord_3(2) = 2 (= 3−1, full reptend). -/
theorem ord_3_2 : orderOf (2 : ZMod 3) = 2 := by
  refine orderOf_eq_of_pow_and_pow_div_prime (n := 2) (by norm_num) ?_ ?_
  · decide
  · intro q hq hqd
    have hq2 : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hqd
    subst hq2
    rw [show (2 : ℕ) / 2 = 1 by norm_num]
    decide

/-- ord_11(2) = 10 (= 11−1, full reptend). -/
theorem ord_11_2 : orderOf (2 : ZMod 11) = 10 := by
  refine orderOf_eq_of_pow_and_pow_div_prime (n := 10) (by norm_num) ?_ ?_
  · decide
  · intro q hq hqd
    have hcases : q = 2 ∨ q = 5 := by
      have hq' : q ∣ 2 * 5 := by
        rw [show (10 : ℕ) = 2 * 5 by norm_num] at hqd
        exact hqd
      rcases (Nat.Prime.dvd_mul hq).mp hq' with h | h
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h)
      · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h)
    rcases hcases with rfl | rfl
    · rw [show (10 : ℕ) / 2 = 5 by norm_num]
      decide
    · rw [show (10 : ℕ) / 5 = 2 by norm_num]
      decide

/-- ord_31(2) = 5 — 31 НЕ full reptend по базе 2 (31 | 2⁵−1); тот же
контраст «2¹⁰−1 имеет неполные сомножители», что и 44351 в базе 10. -/
theorem ord_31_2 : orderOf (2 : ZMod 31) = 5 := by
  refine orderOf_eq_of_pow_and_pow_div_prime (n := 5) (by norm_num) ?_ ?_
  · decide
  · intro q hq hqd
    have hq5 : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hqd
    subst hq5
    rw [show (5 : ℕ) / 5 = 1 by norm_num]
    decide

/-- lcm порядков 2 по сомножителям 1023 = 3·11·31 равен 10 = ord_1023(2). -/
theorem lcm_1023_orders : Nat.lcm 2 (Nat.lcm 10 5) = 10 := by decide

-- ============================================================
-- §3. ПЕРИОДЫ ПИЗАНО: π(10) = 60, π(100) = 300; π = lcm(ord φ, ord ψ)
-- ============================================================

/-- Итератор Фибоначчи (структурная рекурсия — вычислим в ядре):
пара (F_n, F_{n+1}). -/
def fibIter : ℕ → ℕ × ℕ
  | 0 => (0, 1)
  | n + 1 => ((fibIter n).2, (fibIter n).1 + (fibIter n).2)

/-- F_n как функция (для витрин Пизано). -/
def fibN (n : ℕ) : ℕ := (fibIter n).1

/-- ВИТРИНА §3: π(10) = 60. Свидетель: 10 | F₆₀ и F₆₁ ≡ 1 (mod 10);
минимальность — перебор всех m < 60 (decide). Период 1/89-семейства
десятичных дробей Фибоначчи (1/10-аналог). -/
theorem pisano_ten : 10 ∣ fibN 60 ∧ fibN 61 % 10 = 1 ∧
    ∀ m : Fin 60, ¬ (0 < m.val ∧ 10 ∣ fibN m.val ∧ fibN (m.val + 1) % 10 = 1) := by
  refine ⟨by decide, by decide, ?_⟩
  decide

/-- ВИТРИНА §3: π(100) = 300. Свидетель + минимальность по всем m < 300. -/
theorem pisano_hundred : 100 ∣ fibN 300 ∧ fibN 301 % 100 = 1 ∧
    ∀ m : Fin 300, ¬ (0 < m.val ∧ 100 ∣ fibN m.val ∧ fibN (m.val + 1) % 100 = 1) := by
  refine ⟨by decide, by decide, ?_⟩
  decide

-- --- M13: тождество π(P) = lcm(ord φ, ord ψ) на трёх свидетелях ---

/-- ВИТРИНА §3 (P = 11, случай π ≡ 2 mod 4): π(11) = 10. -/
theorem pisano_eleven : 11 ∣ fibN 10 ∧ fibN 11 % 11 = 1 ∧
    ∀ m : Fin 10, ¬ (0 < m.val ∧ 11 ∣ fibN m.val ∧ fibN (m.val + 1) % 11 = 1) := by
  refine ⟨by decide, by decide, ?_⟩
  decide

/-- Корни x² − x − 1 (mod 11): 4 и 8 (4²−4−1 = 11, 8²−8−1 = 55). -/
theorem roots_eleven : (4 : ZMod 11) ^ 2 - 4 - 1 = 0 ∧ (8 : ZMod 11) ^ 2 - 8 - 1 = 0 := by
  decide

/-- ord_11(4) = 5 = π(11)/2. -/
theorem ord_11_four : orderOf (4 : ZMod 11) = 5 := by
  refine orderOf_eq_of_pow_and_pow_div_prime (n := 5) (by norm_num) ?_ ?_
  · decide
  · intro q hq hqd
    have hq5 : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hqd
    subst hq5
    rw [show (5 : ℕ) / 5 = 1 by norm_num]
    decide

/-- ord_11(8) = 10 = π(11). -/
theorem ord_11_eight : orderOf (8 : ZMod 11) = 10 := by
  refine orderOf_eq_of_pow_and_pow_div_prime (n := 10) (by norm_num) ?_ ?_
  · decide
  · intro q hq hqd
    have hcases : q = 2 ∨ q = 5 := by
      have hq' : q ∣ 2 * 5 := by
        rw [show (10 : ℕ) = 2 * 5 by norm_num] at hqd
        exact hqd
      rcases (Nat.Prime.dvd_mul hq).mp hq' with h | h
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h)
      · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h)
    rcases hcases with rfl | rfl
    · rw [show (10 : ℕ) / 2 = 5 by norm_num]
      decide
    · rw [show (10 : ℕ) / 5 = 2 by norm_num]
      decide

/-- ТОЖДЕСТВО M13 при P = 11: π(11) = lcm(ord 4, ord 8) = lcm(5,10) = 10. -/
theorem pisano_lcm_eleven :
    Nat.lcm (orderOf (4 : ZMod 11)) (orderOf (8 : ZMod 11)) = 10 := by
  rw [ord_11_four, ord_11_eight]
  decide

/-- ВИТРИНА §3 (P = 89 = 10²−10−1 — «десятичный фибоначчиев корень»):
π(89) = 44 (89 | F₄₄). -/
theorem pisano_eighty_nine : 89 ∣ fibN 44 ∧ fibN 45 % 89 = 1 ∧
    ∀ m : Fin 44, ¬ (0 < m.val ∧ 89 ∣ fibN m.val ∧ fibN (m.val + 1) % 89 = 1) := by
  refine ⟨by decide, by decide, ?_⟩
  decide

/-- ord_89(10) = 44 = π(89): база 10 — корень x²−x−1 mod 89. -/
theorem ord_89_ten : orderOf (10 : ZMod 89) = 44 := by
  refine orderOf_eq_of_pow_and_pow_div_prime (n := 44) (by norm_num) ?_ ?_
  · decide
  · intro q hq hqd
    have hcases : q = 2 ∨ q = 11 := by
      have hq' : q ∣ 2 ^ 2 * 11 := by
        rw [show (44 : ℕ) = 2 ^ 2 * 11 by norm_num] at hqd
        exact hqd
      rcases (Nat.Prime.dvd_mul hq).mp hq' with h | h
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h))
      · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h)
    rcases hcases with rfl | rfl
    · rw [show (44 : ℕ) / 2 = 22 by norm_num]
      decide
    · rw [show (44 : ℕ) / 11 = 4 by norm_num]
      decide

/-- Корни x² − x − 1 (mod 89): 10 (=10²−10−1) и 80 = 1−10. -/
theorem roots_eighty_nine :
    (10 : ZMod 89) ^ 2 - 10 - 1 = 0 ∧ (80 : ZMod 89) ^ 2 - 80 - 1 = 0 := by
  decide

/-- ord_89(80) = 44 = π(89). -/
theorem ord_89_eighty : orderOf (80 : ZMod 89) = 44 := by
  refine orderOf_eq_of_pow_and_pow_div_prime (n := 44) (by norm_num) ?_ ?_
  · decide
  · intro q hq hqd
    have hcases : q = 2 ∨ q = 11 := by
      have hq' : q ∣ 2 ^ 2 * 11 := by
        rw [show (44 : ℕ) = 2 ^ 2 * 11 by norm_num] at hqd
        exact hqd
      rcases (Nat.Prime.dvd_mul hq).mp hq' with h | h
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h))
      · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h)
    rcases hcases with rfl | rfl
    · rw [show (44 : ℕ) / 2 = 22 by norm_num]
      decide
    · rw [show (44 : ℕ) / 11 = 4 by norm_num]
      decide

/-- ТОЖДЕСТВО M13 при P = 89: π(89) = lcm(ord 10, ord 80) = 44. -/
theorem pisano_lcm_eighty_nine :
    Nat.lcm (orderOf (10 : ZMod 89)) (orderOf (80 : ZMod 89)) = 44 := by
  rw [ord_89_ten, ord_89_eighty]
  decide

/-- ВИТРИНА §3 (P = 109, уравнение x²+x−1): π(109) = 108 (4 | π — случай
«все четыре корня имеют порядок π»). -/
theorem pisano_109 : 109 ∣ fibN 108 ∧ fibN 109 % 109 = 1 ∧
    ∀ m : Fin 108, ¬ (0 < m.val ∧ 109 ∣ fibN m.val ∧ fibN (m.val + 1) % 109 = 1) := by
  refine ⟨by decide, by decide, ?_⟩
  decide

/-- Корни x² + x − 1 (mod 109): 10 (=10²+10−1) и 98 = −11. -/
theorem roots_109 :
    (10 : ZMod 109) ^ 2 + 10 - 1 = 0 ∧ (98 : ZMod 109) ^ 2 + 98 - 1 = 0 := by
  decide

/-- ord_109(10) = 108 = π(109). -/
theorem ord_109_ten : orderOf (10 : ZMod 109) = 108 := by
  refine orderOf_eq_of_pow_and_pow_div_prime (n := 108) (by norm_num) ?_ ?_
  · decide
  · intro q hq hqd
    have hcases : q = 2 ∨ q = 3 := by
      have hq' : q ∣ 2 ^ 2 * 3 ^ 3 := by
        rw [show (108 : ℕ) = 2 ^ 2 * 3 ^ 3 by norm_num] at hqd
        exact hqd
      rcases (Nat.Prime.dvd_mul hq).mp hq' with h | h
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h))
      · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h))
    rcases hcases with rfl | rfl
    · rw [show (108 : ℕ) / 2 = 54 by norm_num]
      decide
    · rw [show (108 : ℕ) / 3 = 36 by norm_num]
      decide

/-- ord_109(98) = 108 = π(109). -/
theorem ord_109_98 : orderOf (98 : ZMod 109) = 108 := by
  refine orderOf_eq_of_pow_and_pow_div_prime (n := 108) (by norm_num) ?_ ?_
  · decide
  · intro q hq hqd
    have hcases : q = 2 ∨ q = 3 := by
      have hq' : q ∣ 2 ^ 2 * 3 ^ 3 := by
        rw [show (108 : ℕ) = 2 ^ 2 * 3 ^ 3 by norm_num] at hqd
        exact hqd
      rcases (Nat.Prime.dvd_mul hq).mp hq' with h | h
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h))
      · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h))
    rcases hcases with rfl | rfl
    · rw [show (108 : ℕ) / 2 = 54 by norm_num]
      decide
    · rw [show (108 : ℕ) / 3 = 36 by norm_num]
      decide

/-- ТОЖДЕСТВО M13 при P = 109: π(109) = lcm(ord 10, ord 98) = 108. -/
theorem pisano_lcm_109 :
    Nat.lcm (orderOf (10 : ZMod 109)) (orderOf (98 : ZMod 109)) = 108 := by
  rw [ord_109_ten, ord_109_98]
  decide

-- ============================================================
-- §4. КОЛЛАТЦ mod 9: замыкание ⟨x ↦ 3x+1, x ↦ 5x = x/2⟩
-- ============================================================
-- DR15: нечётный шаг x ↦ 3x+1, чётный x ↦ x/2 = 5x (5 = 2⁻¹ mod 9).
-- Аттрактор 4 (f² ≡ 4); цикл цифровых корней 1 → 4 → 2 → 1.

/-- Замыкание стартовой точки x под полугруппой ⟨x ↦ 3x+1, x ↦ 5x⟩
на ZMod 9 (индуктивное отношение достижимости). -/
inductive Reach (x : ZMod 9) : ZMod 9 → Prop
  | refl : Reach x x
  | fstep {y : ZMod 9} : Reach x y → Reach x (3 * y + 1)
  | mstep {y : ZMod 9} : Reach x y → Reach x (5 * y)

/-- Инвариант замыкания 1 и 5: {1,2,4,5,7,8} = (Z/9)^× — классы цифровых
корней, не делящихся на 3. -/
def S9 : Finset (ZMod 9) := {1, 2, 4, 5, 7, 8}

/-- S9 замкнут относительно обоих шагов. -/
theorem s9_closed : ∀ y : ZMod 9, y ∈ S9 → (3 * y + 1) ∈ S9 ∧ (5 * y) ∈ S9 := by
  decide

/-- Любая точка, достижимая из x ∈ S9, лежит в S9 (инвариант). -/
theorem reach_subset_s9 {x y : ZMod 9} (hx : x ∈ S9) (h : Reach x y) : y ∈ S9 := by
  induction h with
  | refl => exact hx
  | fstep hy ih => exact (s9_closed _ ih).1
  | mstep hy ih => exact (s9_closed _ ih).2

/-- ВИТРИНА §4: f² ≡ 4 на всём ZMod 9 (3(3x+1)+1 = 9x+4 ≡ 4) —
одношаговое «сжатие» к аттрактору цифрового корня. -/
theorem collatz_f_attractor : ∀ x : ZMod 9, 3 * (3 * x + 1) + 1 = 4 := by
  decide

/-- 4 — неподвижная точка f. -/
theorem collatz_four_fixed : 3 * (4 : ZMod 9) + 1 = 4 := by
  decide

/-- ВИТРИНА §4: 5 = 2⁻¹ в ZMod 9 (деление на 2 = умножение на 5). -/
theorem five_inv_two : (2 : ZMod 9) * 5 = 1 := by
  decide

/-- Цикл цифровых корней 1 → 4 → 2 → 1: нечётный шаг
(1 ↦f 4), деления (4 ↦×5 2, 2 ↦×5 1). -/
theorem dr_cycle : (3 * (1 : ZMod 9) + 1 = 4) ∧ ((5 : ZMod 9) * 4 = 2) ∧
    ((5 : ZMod 9) * 2 = 1) := by
  decide

-- цепь достижимости из 1: 1, 4, 2, 5, 7, 8 ⊆ замыкание(1)
theorem reach_one_four : Reach (1 : ZMod 9) 4 := Reach.fstep Reach.refl

theorem reach_one_two : Reach (1 : ZMod 9) 2 :=
  (show (5 : ZMod 9) * 4 = 2 by decide) ▸ Reach.mstep reach_one_four

theorem reach_one_one : Reach (1 : ZMod 9) 1 :=
  (show (5 : ZMod 9) * 2 = 1 by decide) ▸ Reach.mstep reach_one_two

theorem reach_one_five : Reach (1 : ZMod 9) 5 :=
  (show (5 : ZMod 9) * 1 = 5 by decide) ▸ Reach.mstep Reach.refl

theorem reach_one_seven : Reach (1 : ZMod 9) 7 :=
  (show (3 : ZMod 9) * 2 + 1 = 7 by decide) ▸ Reach.fstep reach_one_two

theorem reach_one_eight : Reach (1 : ZMod 9) 8 :=
  (show (5 : ZMod 9) * 7 = 8 by decide) ▸ Reach.mstep reach_one_seven

/-- ЗАМЫКАНИЕ 1 (⊇): все шесть элементов S9 достижимы из 1. -/
theorem reach_one_all :
    Reach (1 : ZMod 9) 2 ∧ Reach (1 : ZMod 9) 4 ∧ Reach (1 : ZMod 9) 5 ∧
    Reach (1 : ZMod 9) 7 ∧ Reach (1 : ZMod 9) 8 :=
  ⟨reach_one_two, reach_one_four, reach_one_five, reach_one_seven, reach_one_eight⟩

/-- ЗАМЫКАНИЕ 1 (⊆): 0, 3, 6 недостижимы (инвариант S9). Вместе с
`reach_one_all` это даёт замыкание(1) = {1,2,4,5,7,8} = (Z/9)^×. -/
theorem not_reach_one_zero : ¬ Reach (1 : ZMod 9) 0 := by
  intro h
  exact (by decide : (0 : ZMod 9) ∉ S9) (reach_subset_s9 (by decide) h)

theorem not_reach_one_three : ¬ Reach (1 : ZMod 9) 3 := by
  intro h
  exact (by decide : (3 : ZMod 9) ∉ S9) (reach_subset_s9 (by decide) h)

theorem not_reach_one_six : ¬ Reach (1 : ZMod 9) 6 := by
  intro h
  exact (by decide : (6 : ZMod 9) ∉ S9) (reach_subset_s9 (by decide) h)

-- замыкание 5: та же цепь со сдвигом (5 ↦f 7 = dr(16) — начало 3x+1)
theorem reach_five_seven : Reach (5 : ZMod 9) 7 :=
  (show (3 : ZMod 9) * 5 + 1 = 7 by decide) ▸ Reach.fstep Reach.refl

theorem reach_five_eight : Reach (5 : ZMod 9) 8 :=
  (show (5 : ZMod 9) * 7 = 8 by decide) ▸ Reach.mstep reach_five_seven

theorem reach_five_four : Reach (5 : ZMod 9) 4 :=
  (show (5 : ZMod 9) * 8 = 4 by decide) ▸ Reach.mstep reach_five_eight

theorem reach_five_two : Reach (5 : ZMod 9) 2 :=
  (show (5 : ZMod 9) * 4 = 2 by decide) ▸ Reach.mstep reach_five_four

theorem reach_five_one : Reach (5 : ZMod 9) 1 :=
  (show (5 : ZMod 9) * 2 = 1 by decide) ▸ Reach.mstep reach_five_two

/-- ЗАМЫКАНИЕ 5 (⊇): из 5 достижимы все элементы S9 (dr-траектория
5 → 16 → 8 → 4 → 2 → 1: dr = 5,7,8,4,2,1). -/
theorem reach_five_all :
    Reach (5 : ZMod 9) 1 ∧ Reach (5 : ZMod 9) 2 ∧ Reach (5 : ZMod 9) 4 ∧
    Reach (5 : ZMod 9) 7 ∧ Reach (5 : ZMod 9) 8 :=
  ⟨reach_five_one, reach_five_two, reach_five_four, reach_five_seven, reach_five_eight⟩

/-- ЗАМЫКАНИЕ 5 (⊆): 0, 3, 6 недостижимы из 5 (инвариант S9, 5 ∈ S9). -/
theorem not_reach_five_zero : ¬ Reach (5 : ZMod 9) 0 := by
  intro h
  exact (by decide : (0 : ZMod 9) ∉ S9) (reach_subset_s9 (by decide) h)

theorem not_reach_five_three : ¬ Reach (5 : ZMod 9) 3 := by
  intro h
  exact (by decide : (3 : ZMod 9) ∉ S9) (reach_subset_s9 (by decide) h)

theorem not_reach_five_six : ¬ Reach (5 : ZMod 9) 6 := by
  intro h
  exact (by decide : (6 : ZMod 9) ∉ S9) (reach_subset_s9 (by decide) h)

-- замыкание 3: выходит за S9 (3·3+1 = 10 ≡ 1, 5·3 = 15 ≡ 6), но 0 недостижим
/-- Инвариант замыкания 3: {1,…,8} (0 исключён). -/
def S8 : Finset (ZMod 9) := {1, 2, 3, 4, 5, 6, 7, 8}

theorem s8_closed : ∀ y : ZMod 9, y ∈ S8 → (3 * y + 1) ∈ S8 ∧ (5 * y) ∈ S8 := by
  decide

theorem reach_subset_s8 {x y : ZMod 9} (hx : x ∈ S8) (h : Reach x y) : y ∈ S8 := by
  induction h with
  | refl => exact hx
  | fstep hy ih => exact (s8_closed _ ih).1
  | mstep hy ih => exact (s8_closed _ ih).2

theorem not_reach_three_zero : ¬ Reach (3 : ZMod 9) 0 := by
  intro h
  exact (by decide : (0 : ZMod 9) ∉ S8) (reach_subset_s8 (by decide) h)

/-- Цепь из 3: 3 ↦f 1 (=10 mod 9), далее как из 1; плюс 6 = 5·3. -/
theorem reach_three_one : Reach (3 : ZMod 9) 1 :=
  (show (3 : ZMod 9) * 3 + 1 = 1 by decide) ▸ Reach.fstep Reach.refl

theorem reach_three_six : Reach (3 : ZMod 9) 6 :=
  (show (5 : ZMod 9) * 3 = 6 by decide) ▸ Reach.mstep Reach.refl

theorem reach_three_four : Reach (3 : ZMod 9) 4 :=
  (show (3 : ZMod 9) * 1 + 1 = 4 by decide) ▸ Reach.fstep reach_three_one

theorem reach_three_two : Reach (3 : ZMod 9) 2 :=
  (show (5 : ZMod 9) * 4 = 2 by decide) ▸ Reach.mstep reach_three_four

theorem reach_three_five : Reach (3 : ZMod 9) 5 :=
  (show (5 : ZMod 9) * 1 = 5 by decide) ▸ Reach.mstep reach_three_one

theorem reach_three_seven : Reach (3 : ZMod 9) 7 :=
  (show (3 : ZMod 9) * 2 + 1 = 7 by decide) ▸ Reach.fstep reach_three_two

theorem reach_three_eight : Reach (3 : ZMod 9) 8 :=
  (show (5 : ZMod 9) * 7 = 8 by decide) ▸ Reach.mstep reach_three_seven

/-- ЗАМЫКАНИЕ 3: все элементы {1,…,8} достижимы из 3, а 0 — нет;
итого замыкание(3) = {1,…,8}. -/
theorem reach_three_all :
    Reach (3 : ZMod 9) 1 ∧ Reach (3 : ZMod 9) 2 ∧ Reach (3 : ZMod 9) 4 ∧
    Reach (3 : ZMod 9) 5 ∧ Reach (3 : ZMod 9) 6 ∧ Reach (3 : ZMod 9) 7 ∧
    Reach (3 : ZMod 9) 8 :=
  ⟨reach_three_one, reach_three_two, reach_three_four, reach_three_five,
    reach_three_six, reach_three_seven, reach_three_eight⟩

/-- ВИТРИНА §4 (DR15): шаг Коллатца на ℕ для траектории 5:
5 → 16 → 8 → 4 → 2 → 1 → 4 (цикл 1-4-2-1). -/
def collatzStep (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else 3 * n + 1

theorem collatz5_trajectory :
    collatzStep 5 = 16 ∧ collatzStep 16 = 8 ∧ collatzStep 8 = 4 ∧
    collatzStep 4 = 2 ∧ collatzStep 2 = 1 ∧ collatzStep 1 = 4 := by
  decide

/-- Цифровые корни траектории 5 (5,7,8,4,2,1) лежат в замыкании 5 —
машинная версия 30 000/30 000 проверки DR15 для цикла 1-4-2-1. -/
theorem collatz5_dr_in_closure :
    Reach (5 : ZMod 9) 5 ∧ Reach (5 : ZMod 9) 7 ∧ Reach (5 : ZMod 9) 8 ∧
    Reach (5 : ZMod 9) 4 ∧ Reach (5 : ZMod 9) 2 ∧ Reach (5 : ZMod 9) 1 :=
  ⟨Reach.refl, reach_five_seven, reach_five_eight, reach_five_four,
    reach_five_two, reach_five_one⟩

/-- 5 порождает всю группу единиц (Z/9)^× (порядок φ(9) = 6). -/
theorem orderOf_five_nine : orderOf (5 : ZMod 9) = 6 := by
  refine orderOf_eq_of_pow_and_pow_div_prime (n := 6) (by norm_num) ?_ ?_
  · decide
  · intro q hq hqd
    have hcases : q = 2 ∨ q = 3 := by
      have hq' : q ∣ 2 * 3 := by
        rw [show (6 : ℕ) = 2 * 3 by norm_num] at hqd
        exact hqd
      rcases (Nat.Prime.dvd_mul hq).mp hq' with h | h
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h)
      · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h)
    rcases hcases with rfl | rfl
    · rw [show (6 : ℕ) / 2 = 3 by norm_num]
      decide
    · rw [show (6 : ℕ) / 3 = 2 by norm_num]
      decide

theorem totient_nine : Nat.totient 9 = 6 := by decide

/-- S9 — в точности группа единиц (Z/9)^×. -/
theorem units_nine :
    ∀ x : ZMod 9, (∃ y : ZMod 9, x * y = 1) ↔ x ∈ S9 := by
  decide

-- ============================================================
-- §5. ГРАНИЦЫ ЗАКРЫТОГО / TODO
-- ============================================================
-- Machine-checked здесь:
--   * §1: факторизация SI; ord_44351(b) для b = 2, 10 (= 22175 = (p−1)/2)
--     и b = 38 (= 44350, full reptend) — полные проверки через простые
--     делители порядка (5, 887 / 2, 5, 887);
--   * §2: 1023 = 2^10−1 = 3·11·31; ord_2 по 3, 11, 31 = 2, 10, 5; lcm = 10;
--     общая теорема ord_{2^k−1}(2) = k, следствия k = 10 и k = 1023
--     (домен dlog mod 1023 для GPS C/A);
--   * §3: π(10) = 60, π(100) = 300 (свидетели + минимальность по всем
--     меньшим); π(11) = 10 = lcm(ord 4, ord 8); π(89) = 44 =
--     lcm(ord 10, ord 80); π(109) = 108 = lcm(ord 10, ord 98) —
--     три машинных свидетеля тождества M13 π = lcm(ord φ, ord ψ);
--   * §4: f² ≡ 4, фикс-точка 4, 5 = 2⁻¹; цикл 1-4-2-1; замыкание(1) =
--     замыкание(5) = S9 = (Z/9)^× (достижимость + инвариант); замыкание(3) =
--     {1,…,8} (0 недостижим); траектория Коллатца 5 с dr-цепью.
--
-- Честный TODO (вне этого файла):
--   1) dlog mod 1023: формализован только ПОРЯДОК группы ⟨2⟩ (= 1023), но не
--      таблица dlog (отображение «фаза кода ↦ 10-битное состояние»).
--      Полная таблица живёт в GF(2^10)^× ≅ (Z/(2^1023−1))^× (обе группы
--      порядка 1023) — нужен вычислимый конечный полевой слой (GaloisField
--      в mathlib невычислим: splitting field), отдельная задача.
--      Частная таблица для x^10+x^3+1 над F₂ — research-ветка.
--   2) Систематика M13 (609 простых ≤ 10⁴, 0 исключений) — в файле три
--      свидетеля; полный перебор — отдельный числовой прогон (данные
--      m13_pisano_ord.md), в Lean не дублируется.
--   3) DR15 (30 000/30 000 траекторий ⊆ замыкание) — здесь замыкания малых
--      циклов и траектория 5; общий перебор n ≤ 30000 — числовой слой.
-- ============================================================

end MiscVerify
