import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases

-- ============================================================
-- half_power_neg_one.lean — ПОРЯДОК ЭЛЕМЕНТА И «ПОЛОВИННАЯ СТЕПЕНЬ» −1
-- (namespace HalfPowerNegOne; мотивация: статья «Binary cyclic numbers»).
--
-- p — нечётное простое, h = (p−1)/2, b : ZMod p. Утверждения статьи:
--   §1 (P0). orderOf b = p−1 (полный период, примитивный корень) ⟹ b^h = −1.
--   §2 (P0). b^h = −1 ↔ orderOf b = 2·gcd(orderOf b, h);
--            в частности b^h = −1 ⟹ orderOf b ∣ 2h и ¬ (orderOf b ∣ h).
--   §3 (P1). Численные свидетели:
--            p = 11, b = 2: 2^5 = −1, ord = 10 = 2·gcd(10,5);
--            p =  7, b = 2: 2^3 = 1 ≠ −1, ord = 3 (условия §2 не выполнены);
--            p = 43, b = 2: 2^21 = −1, ord = 14, 21/gcd(14,21) = 3;
--            т.е. P | 2^h+1 (43 | 2^21+1) НЕ равносильно примитивности:
--            порядок 14 < 42 = p−1 (неполный рептенд), но §2 даёт
--            orderOf = 2·gcd(14,21) = 14 — равенство выполнено.
--   §4 (P1). Следствие для b = 2: 2^h = −1 ⟹ ¬ (orderOf 2 ∣ h).
--
-- План §1: (b^h)² = b^(2h) = b^(p−1) = 1; b^h ≠ 1 (иначе p−1 | h < p−1);
-- в поле корни x² = 1 суть ±1 (mathlib `sq_eq_one_iff`) ⟹ b^h = −1.
-- План §2 (сначала общая полевая версия `pow_eq_neg_one_iff_orderOf`):
--   (→) x^h = −1: orderOf (x^h) = orderOf (−1) = 2, а `orderOf_pow'` даёт
--       orderOf (x^h) = orderOf x / gcd(orderOf x, h) ⟹ orderOf x = 2·gcd;
--   (←) orderOf x = 2·gcd ⟹ orderOf (x^h) = 2, значит (x^h)² = 1 и x^h ≠ 1,
--       снова классификация корней x² = 1.
-- Запрещено: sorry/axiom/native_decide/unsafe (не используются).
-- ============================================================

namespace HalfPowerNegOne

-- ============================================================
-- §0. ОБЩИЕ ВСПОМОГАТЕЛЬНЫЕ ЛЕММЫ (поле / моноид)
-- ============================================================

/-- В поле: если y² = 1 и y ≠ 1, то y = −1 (классификация корней x² = 1
через mathlib-лемму `sq_eq_one_iff`). -/
lemma eq_neg_one_of_sq_eq_one {F : Type*} [Field F] {y : F}
    (hy : y ^ 2 = 1) (h1 : y ≠ 1) : y = -1 := by
  rcases sq_eq_one_iff.mp hy with h | h
  · exact absurd h h1
  · exact h

/-- orderOf x = N по проверке степеней: x^N = 1 и x^d ≠ 1 для всех собственных
делителей d | N (локальная копия XAltKn.xkn_orderOf_eq_of_pow). -/
lemma orderOf_eq_of_pow {M : Type*} [Monoid M] {x : M} {N : ℕ} (hN : N ≠ 0)
    (hpow : x ^ N = 1) (hne : ∀ d : ℕ, d ∣ N → d < N → x ^ d ≠ 1) :
    orderOf x = N := by
  have hdvd : orderOf x ∣ N := orderOf_dvd_iff_pow_eq_one.mpr hpow
  apply le_antisymm
  · exact Nat.le_of_dvd (Nat.pos_of_ne_zero hN) hdvd
  · by_contra hlt
    have hord_ne : orderOf x ≠ N := fun heq => hlt (le_of_eq heq.symm)
    have hlt' : orderOf x < N :=
      lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_ne_zero hN) hdvd) hord_ne
    exact (hne (orderOf x) hdvd hlt') (pow_orderOf_eq_one x)

/-- **§2, ядро (P0).** В поле (где −1 ≠ 1), для любых x и n > 0:
x^n = −1 ↔ orderOf x = 2·gcd(orderOf x, n).
(→): orderOf (x^n) = orderOf (−1) = 2 и формула `orderOf_pow'`;
(←): orderOf (x^n) = 2, значит (x^n)² = 1 и x^n ≠ 1, классификация корней. -/
theorem pow_eq_neg_one_iff_orderOf {F : Type*} [Field F] (hneg : (-1 : F) ≠ 1)
    (x : F) {n : ℕ} (hn : 0 < n) :
    x ^ n = -1 ↔ orderOf x = 2 * Nat.gcd (orderOf x) n := by
  have hord_neg_one : orderOf (-1 : F) = 2 := by
    have hdvd : orderOf (-1 : F) ∣ 2 :=
      orderOf_dvd_iff_pow_eq_one.mpr (by rw [pow_two, neg_mul_neg, one_mul])
    have hle : orderOf (-1 : F) ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    have hpos : 0 < orderOf (-1 : F) := Nat.pos_of_dvd_of_pos hdvd (by norm_num)
    have hne1 : orderOf (-1 : F) ≠ 1 := fun h => hneg (orderOf_eq_one_iff.mp h)
    omega
  constructor
  · intro hx
    have htwo : orderOf (x ^ n) = 2 := by
      rw [hx]
      exact hord_neg_one
    have hdiv : orderOf x / Nat.gcd (orderOf x) n = 2 :=
      (orderOf_pow' (x := x) (n := n) (by omega)).symm.trans htwo
    calc orderOf x = orderOf x / Nat.gcd (orderOf x) n * Nat.gcd (orderOf x) n :=
          (Nat.div_mul_cancel (Nat.gcd_dvd_left (orderOf x) n)).symm
      _ = 2 * Nat.gcd (orderOf x) n := by rw [hdiv]
  · intro hord
    have hgpos : 0 < Nat.gcd (orderOf x) n :=
      Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_right (orderOf x) n) hn
    have htwo : orderOf (x ^ n) = 2 := by
      rw [orderOf_pow' (x := x) (n := n) (by omega)]
      exact Nat.div_eq_of_eq_mul_left hgpos hord
    have hsq : (x ^ n) ^ 2 = 1 := by
      have h := pow_orderOf_eq_one (x ^ n)
      rwa [htwo] at h
    have hne1 : x ^ n ≠ 1 := fun h1 => by
      have h1' : orderOf (x ^ n) = 1 := orderOf_eq_one_iff.mpr h1
      omega
    exact eq_neg_one_of_sq_eq_one hsq hne1

/-- **§2, следствие (P0).** В поле при −1 ≠ 1: x^n = −1 ⟹ orderOf x ∤ n
(иначе x^n = 1 ≠ −1). -/
lemma not_dvd_of_pow_eq_neg_one {F : Type*} [Field F] (hneg : (-1 : F) ≠ 1)
    {x : F} {n : ℕ} (hx : x ^ n = -1) : ¬ orderOf x ∣ n := by
  intro hdvd
  have h1 : x ^ n = 1 := orderOf_dvd_iff_pow_eq_one.mp hdvd
  rw [h1] at hx
  exact hneg hx.symm

/-- **§2, следствие (P0).** В кольце: x^n = −1 ⟹ orderOf x ∣ 2n
(так как x^(2n) = (x^n)² = (−1)² = 1). -/
lemma orderOf_dvd_two_mul_of_pow_eq_neg_one {F : Type*} [Ring F] {x : F} {n : ℕ}
    (hx : x ^ n = -1) : orderOf x ∣ 2 * n := by
  have h1 : x ^ (2 * n) = 1 := by
    rw [show 2 * n = n + n by omega, pow_add, hx, neg_mul_neg, one_mul]
  exact orderOf_dvd_iff_pow_eq_one.mpr h1

-- ============================================================
-- §1 (P0). ПОЛНЫЙ ПЕРИОД ⟹ b^h = −1
-- ============================================================

/-- **§1 (P0).** p — нечётное простое, h = (p−1)/2, b : ZMod p,
orderOf b = p − 1 (b — примитивный корень, 1/p — полный рептенд в базе b).
Тогда b^h = −1. (При p = 2 формула также верна — см. пример в конце файла.) -/
theorem orderOf_eq_prime_sub_one_pow_half (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (b : ZMod p) (hord : orderOf b = p - 1) :
    b ^ ((p - 1) / 2) = -1 := by
  have hp : p.Prime := Fact.out
  -- p нечётно: p = 2m + 1, значит p − 1 = 2m чётно и p ≥ 3.
  obtain ⟨m, hm⟩ := hp.eq_two_or_odd'.resolve_left hp2
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    omega
  have hEven : 2 ∣ p - 1 := ⟨m, by omega⟩
  have hmul : 2 * ((p - 1) / 2) = p - 1 := Nat.mul_div_cancel' hEven
  have hpos : 0 < (p - 1) / 2 := Nat.div_pos (by omega) (by norm_num)
  have hlt : (p - 1) / 2 < p - 1 := Nat.div_lt_self (by omega) (by norm_num)
  have hpow : b ^ (p - 1) = 1 := by
    rw [← hord]
    exact pow_orderOf_eq_one b
  -- b^h ≠ 1: иначе orderOf b = p−1 делил бы h < p−1.
  have hne : b ^ ((p - 1) / 2) ≠ 1 := by
    intro h1
    have hdvd : orderOf b ∣ (p - 1) / 2 := orderOf_dvd_iff_pow_eq_one.mpr h1
    rw [hord] at hdvd
    have hle : p - 1 ≤ (p - 1) / 2 := Nat.le_of_dvd hpos hdvd
    omega
  -- (b^h)² = b^(2h) = b^(p−1) = 1.
  have hsq : (b ^ ((p - 1) / 2)) ^ 2 = 1 := by
    rw [← pow_mul, Nat.mul_comm ((p - 1) / 2) 2, hmul, hpow]
  exact eq_neg_one_of_sq_eq_one hsq hne

-- ============================================================
-- §2 (P0). ЭКВИВАЛЕНТНОСТЬ b^h = −1 ↔ orderOf b = 2·gcd(orderOf b, h)
-- ============================================================

/-- **§2 (P0).** p — нечётное простое, h = (p−1)/2, b : ZMod p:
b^h = −1 ↔ orderOf b = 2·gcd(orderOf b, h).
(Специализация полевой леммы `pow_eq_neg_one_iff_orderOf`: нечётность p даёт
h > 0 и −1 ≠ 1 в ZMod p.) -/
theorem half_power_neg_one_iff_orderOf (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (b : ZMod p) :
    b ^ ((p - 1) / 2) = -1 ↔ orderOf b = 2 * Nat.gcd (orderOf b) ((p - 1) / 2) := by
  have hp : p.Prime := Fact.out
  have h2p : 2 < p := by
    have := hp.two_le
    omega
  have : Fact (2 < p) := ⟨h2p⟩
  have hpos : 0 < (p - 1) / 2 := Nat.div_pos (by omega) (by norm_num)
  exact pow_eq_neg_one_iff_orderOf ZMod.neg_one_ne_one b hpos

/-- **§2 (P0).** Прямое следствие в форме статьи: b^h = −1 ⟹ ¬ (orderOf b ∣ h). -/
theorem half_power_neg_one_not_dvd (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (b : ZMod p) (h : b ^ ((p - 1) / 2) = -1) :
    ¬ orderOf b ∣ (p - 1) / 2 := by
  have h2p : 2 < p := by
    have := (Fact.out : p.Prime).two_le
    omega
  have : Fact (2 < p) := ⟨h2p⟩
  exact not_dvd_of_pow_eq_neg_one ZMod.neg_one_ne_one h

-- ============================================================
-- §3 (P1). ЧИСЛЕННЫЕ СВИДЕТЕЛИ
-- ============================================================

instance instPrime7 : Fact (Nat.Prime 7) := ⟨by norm_num⟩
instance instPrime11 : Fact (Nat.Prime 11) := ⟨by norm_num⟩
instance instPrime43 : Fact (Nat.Prime 43) := ⟨by norm_num⟩

-- --- p = 11, b = 2: 2^5 = −1 (mod 11), ord_11(2) = 10 = 2·gcd(10,5) ---

/-- Свидетель §3: 2^5 = 32 ≡ −1 (mod 11). -/
theorem witness_11_2_pow_half : (2 : ZMod 11) ^ 5 = -1 := by decide

/-- Свидетель §3: ord_11(2) = 10 (2^10 = 1; 2^d ≠ 1 при d | 10, d < 10:
d = 1, 2, 5). -/
theorem witness_11_2_order : orderOf (2 : ZMod 11) = 10 := by
  refine orderOf_eq_of_pow (x := (2 : ZMod 11)) (N := 10) (by decide) (by decide) ?_
  intro d hd hlt
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd (by norm_num)
  have hcases : d = 1 ∨ d = 2 ∨ d = 5 := by
    interval_cases d <;> (first | (norm_num at hd; done) | decide)
  rcases hcases with rfl | rfl | rfl <;> decide

/-- Применение §2: 2^5 = −1 влечёт orderOf = 2·gcd(orderOf, 5) (и это 10). -/
theorem witness_11_2_apply :
    orderOf (2 : ZMod 11) = 2 * Nat.gcd (orderOf (2 : ZMod 11)) 5 :=
  (half_power_neg_one_iff_orderOf 11 (by norm_num) 2).mp witness_11_2_pow_half

/-- Применение §1: из ord_11(2) = 10 = p − 1 следует 2^5 = −1. -/
theorem witness_11_2_via_theorem : (2 : ZMod 11) ^ 5 = -1 :=
  orderOf_eq_prime_sub_one_pow_half 11 (by norm_num) 2 witness_11_2_order

-- --- p = 7, b = 2: 2^3 = 1 ≠ −1, ord_7(2) = 3: условия §2 не выполнены ---

/-- Свидетель §3: 2^3 = 8 ≡ 1 (mod 7), т.е. b^h ≠ −1 при h = 3. -/
theorem witness_7_2_pow_half : (2 : ZMod 7) ^ 3 = 1 := by decide

/-- Свидетель §3: ord_7(2) = 3 (2^3 = 1; 2^1, 2^2 ≠ 1). -/
theorem witness_7_2_order : orderOf (2 : ZMod 7) = 3 := by
  refine orderOf_eq_of_pow (x := (2 : ZMod 7)) (N := 3) (by decide) (by decide) ?_
  intro d hd hlt
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd (by norm_num)
  have hcases : d = 1 := by
    interval_cases d <;> (first | (norm_num at hd; done) | decide)
  rcases hcases with rfl
  decide

/-- Свидетель §3 (согласованность §2): при p = 7, b = 2, h = 3 обе части §2
ложны: 2^3 = 1 ≠ −1 и 3 ≠ 2·gcd(3,3) = 6. -/
theorem witness_7_2_consistent :
    (2 : ZMod 7) ^ 3 ≠ -1 ∧
      ¬ (orderOf (2 : ZMod 7) = 2 * Nat.gcd (orderOf (2 : ZMod 7)) 3) := by
  constructor
  · decide
  · rw [witness_7_2_order, Nat.gcd_self]
    norm_num

-- --- p = 43, b = 2: 2^21 = −1 при ord_43(2) = 14 (НЕ полный период) ---

/-- Свидетель §3: 2^21 ≡ −1 (mod 43), т.е. 43 | 2^21 + 1. -/
theorem witness_43_2_pow_half : (2 : ZMod 43) ^ 21 = -1 := by decide

/-- Свидетель §3: ord_43(2) = 14 (2^14 = 1; 2^d ≠ 1 при d | 14, d < 14:
d = 1, 2, 7). -/
theorem witness_43_2_order : orderOf (2 : ZMod 43) = 14 := by
  refine orderOf_eq_of_pow (x := (2 : ZMod 43)) (N := 14) (by decide) (by decide) ?_
  intro d hd hlt
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd (by norm_num)
  have hcases : d = 1 ∨ d = 2 ∨ d = 7 := by
    interval_cases d <;> (first | (norm_num at hd; done) | decide)
  rcases hcases with rfl | rfl | rfl <;> decide

/-- Свидетель §3: P = 43 НЕ полный рептенд в базе b = 2: ord = 14 < 42 = p − 1,
хотя 2^21 = −1. Т.е. P | 2^h + 1 не равносильно примитивности. -/
theorem witness_43_2_not_primitive : orderOf (2 : ZMod 43) ≠ 43 - 1 := by
  rw [witness_43_2_order]
  norm_num

/-- Численный маркер статьи: 21/gcd(14,21) = 21/7 = 3. -/
theorem witness_43_2_ratio : 21 / Nat.gcd 14 21 = 3 := by norm_num

/-- Применение §2 к p = 43, b = 2: 2^21 = −1 влечёт orderOf = 2·gcd(14,21) = 14. -/
theorem witness_43_2_apply :
    orderOf (2 : ZMod 43) = 2 * Nat.gcd (orderOf (2 : ZMod 43)) 21 :=
  (half_power_neg_one_iff_orderOf 43 (by norm_num) 2).mp witness_43_2_pow_half

-- ============================================================
-- §4 (P1). СЛЕДСТВИЕ ДЛЯ b = 2
-- ============================================================

/-- **§4 (P1).** Для нечётного простого p: если 2^h = −1 (h = (p−1)/2),
то порядок двойки не делит h. -/
theorem two_half_power_not_dvd (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (h : (2 : ZMod p) ^ ((p - 1) / 2) = -1) :
    ¬ orderOf (2 : ZMod p) ∣ (p - 1) / 2 :=
  half_power_neg_one_not_dvd p hp2 2 h

/-- **§4 (P1).** Уточнение: при 2^h = −1 порядок двойки равен
2·gcd(orderOf 2, h) (частный случай §2). -/
theorem two_half_power_orderOf (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (h : (2 : ZMod p) ^ ((p - 1) / 2) = -1) :
    orderOf (2 : ZMod p) = 2 * Nat.gcd (orderOf (2 : ZMod p)) ((p - 1) / 2) :=
  (half_power_neg_one_iff_orderOf p hp2 2).mp h

-- ============================================================
-- ЗАМЕЧАНИЕ: случай p = 2 (в §1/§2 исключён гипотезой p ≠ 2),
-- (p−1)/2 = 0, b^0 = 1 = −1 в ZMod 2 — формула §1 верна и здесь.
-- ============================================================

example (b : ZMod 2) : b ^ ((2 - 1) / 2) = -1 := by
  rw [show (2 - 1) / 2 = 0 by norm_num, pow_zero]
  exact (ZMod.neg_one_eq_one_iff.mpr (Or.inr rfl)).symm

end HalfPowerNegOne
