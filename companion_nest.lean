import zsigmondy_full
import Mathlib.NumberTheory.LegendreSymbol.Basic

set_option linter.style.haveILetI false

-- ============================================================
-- companion_nest.lean — ГНЁЗДА: КОМПАНЬОНЫ И КВАДРАТИЧНЫЙ СИМВОЛ (theorems.md §VI)
-- (namespace CompanionNest; Linux-машина, 08.09.2026; mathlib @5aedf732)
--
-- ФОРМУЛИРОВКА ПОЛЬЗОВАТЕЛЯ (ath/docs/theorems.md, §VI, строки 216–219):
--   «Структура компаньонов (Д + Ч). Каждый примитивный делитель Φ_T(10) имеет
--    вид Q = 1 + m·T, причём m = k_Q — номер рептенда Q ((Q−1)/T). Сам P
--    отвечает m = 1. Квадратичный символ: (10/Q) = (−1)^m (ибо
--    10^{T/2} ≡ −1 mod Q). Проверено: 16 компаньонов, 0 нарушений.»
--
-- ЧТО ДОКАЗАНО В ЭТОМ ФАЙЛЕ (0 sorry/axiom; только стандартные аксиомы
-- propext/Classical.choice/Quot.sound, как у всей mathlib):
--   §1  полушаг из полного порядка: ord_Q(b) = T = 2t (t ≥ 1) ⟹ b^t ≡ −1 (mod Q)
--       (pow_half_neg_one_of_order_eq: x := b^t: x² = b^T = 1, x ≠ 1 (иначе
--       T | t), в поле x = ±1 ⟹ x = −1; ср. ZsigLean.pow_half_eq_neg_one_of_order);
--   §2  арифметика (±1)^m (neg_one_pow_even/odd) и подъём конгруэнции в ℤ
--       (eq_neg_one_pow_of_zmod_eq: L = ±1, L ≡ (−1)^m (mod Q), Q ≠ 2 ⟹ L = (−1)^m);
--   §3  ГЛАВНАЯ ТЕОРЕМА companion_legendre: Q простое (Q ≠ 2), T = 2t, t ≥ 1,
--       ord_Q(10) = T (Q — примитивный делитель 10^T−1, «компаньон»),
--       Q − 1 = m·T (m — номер рептенда) ⟹ (10/Q) = (−1)^m.
--       Маршрут: (1) полушаг: 10^t ≡ −1 (mod Q); (2) критерий Эйлера
--       (legendreSym.eq_pow: (10/Q) ≡ 10^{Q/2} (mod Q); Q нечётно ⟹
--       Q/2 = (Q−1)/2); (3) арифметика: Q − 1 = mT = 2·m·t ⟹ Q = 2mt + 1
--       ⟹ Q/2 = mt; (4) 10^{Q/2} = 10^{m·t} = (10^t)^m = (−1)^m; подъём ±1.
--   §4  порядки-свидетели ord_Q(10) = T (orderOf_10_13/17/4093/8779/52579/
--       5882353 через ZsigFull.orderOf_eq_of_pow_check; для 7/19/23 —
--       существующие ZsigFull.hord_six/hord_eighteen/hord_twentytwo);
--   §5  численные свидетели (10/Q) = (−1)^m (все проверены python-зондом,
--       ath/research/zsigmondy_full_probe; символ Лежандра в mathlib —
--       legendreSym Q 10):
--         P=7  (T=6):   Q=7  (m=1,  −1), Q=13 (m=2,  +1);
--         P=17 (T=16):  Q=17 (m=1,  −1), Q=5882353 (m=367647, −1);
--         P=19 (T=18):  Q=19 (m=1,  −1), Q=52579 (m=2921, −1);
--         P=23 (T=22):  Q=23 (m=1,  −1), Q=4093 (m=186,  +1), Q=8779 (m=399, −1).
--       (python-факторизации Φ_T(10): T=6: 91 = 7·13; T=16:
--       100000001 = 17·5882353; T=18: 999001 = 19·52579; T=22:
--       9090909091 = 11·23·4093·8779 — 11 непримитивный (11 | 22); НЕ
--       35932447 = 4093·8779 (составное!).)
--   §6  компаньоны делят круговое значение: Q | Φ_T(10) для каждого свидетеля
--       (dvd_cyclotomic10_of_orderOf, ZsigFull §4 — «гнездо» Φ_T(10) ⊇
--       {Q = 1 + m·T}).
-- ============================================================

namespace CompanionNest

-- ============================================================
-- §0. ВСПОМОГАТЕЛЬНАЯ АРИФМЕТИКА Nat
-- ============================================================

/-- частное от деления нечётного числа на 2: (2k+1)/2 = k. -/
lemma two_mul_add_one_div_two (k : ℕ) : (2 * k + 1) / 2 = k := by
  exact Nat.div_eq_of_lt_le (by omega : k * 2 ≤ 2 * k + 1)
    (by omega : 2 * k + 1 < (k + 1) * 2)

-- ============================================================
-- §1. ПОЛУШАГ ИЗ ПОЛНОГО ПОРЯДКА: ord_Q(b) = T = 2t ⟹ b^t ≡ −1 (mod Q)
-- ============================================================

/-- (1) ГЛАВНЫЙ ФАКТ ГНЕЗДА: T = 2t, t ≥ 1, ord_Q(b) = T ⟹ b^t ≡ −1 (mod Q).
x := b^t: x² = b^{2t} = b^T = 1 (порядок; pow_orderOf_eq_one), x ≠ 1 (иначе
T | t = T/2 < T — противоречие), в поле уравнение x² = 1 имеет ровно корни
±1 (ZsigLean.eq_neg_one_of_sq_eq_one) ⟹ x = −1. Это формальное содержание
строки theorems.md §VI «ибо 10^{T/2} ≡ −1 mod Q». -/
lemma pow_half_neg_one_of_order_eq {Q b T t : ℕ} [Fact Q.Prime] (ht : 1 ≤ t)
    (hT : T = 2 * t) (hord : orderOf (b : ZMod Q) = T) :
    (b : ZMod Q) ^ t = -1 := by
  let x : ZMod Q := (b : ZMod Q) ^ t
  have hx2 : x ^ 2 = 1 := by
    dsimp [x]
    rw [← pow_mul]
    rw [Nat.mul_comm t 2]
    rw [← hT]
    rw [← hord]
    exact pow_orderOf_eq_one (b : ZMod Q)
  have hx1 : x ≠ 1 := by
    intro h1
    dsimp [x] at h1
    have hd : orderOf (b : ZMod Q) ∣ t := orderOf_dvd_of_pow_eq_one h1
    rw [hord] at hd
    have hle : T ≤ t := Nat.le_of_dvd (by omega : 0 < t) hd
    omega
  exact ZsigLean.eq_neg_one_of_sq_eq_one hx2 hx1

-- ============================================================
-- §2. ЗНАЧЕНИЯ (±1)^m И ПОДЪЁМ КОНГРУЭНЦИИ ИЗ ZMod Q В ℤ
-- ============================================================

/-- чётное m: (−1)^m = 1 (в любом кольце). -/
lemma neg_one_pow_even {R : Type*} [Ring R] {m : ℕ} (he : Even m) : (-1 : R) ^ m = 1 := by
  rcases he with ⟨k, hk⟩
  rw [hk]
  rw [show k + k = 2 * k by omega]
  rw [pow_mul]
  simp

/-- нечётное m: (−1)^m = −1 (в любом кольце). -/
lemma neg_one_pow_odd {R : Type*} [Ring R] {m : ℕ} (ho : Odd m) : (-1 : R) ^ m = -1 := by
  rcases ho with ⟨k, hk⟩
  rw [hk]
  rw [pow_add, pow_one, pow_mul]
  simp

/-- (2) подъём: L = ±1 (целое), L ≡ (−1)^m (mod Q) (т.е. касты в ZMod Q
равны), Q простое, Q ≠ 2 ⟹ L = (−1)^m как целые. Разбор по чётности m:
L = (−1)^m либо немедленно, либо L и (−1)^m = −L различаются на ±2, и Q | ±2
противоречит Q ≠ 2 (простое). -/
lemma eq_neg_one_pow_of_zmod_eq {Q m : ℕ} [Fact Q.Prime] (hQ2 : Q ≠ 2)
    {L : ℤ} (hL : L = 1 ∨ L = -1)
    (hLz : (L : ZMod Q) = ((-1 : ℤ) ^ m : ZMod Q)) : L = (-1 : ℤ) ^ m := by
  by_cases he : Even m
  · have hp : (-1 : ℤ) ^ m = 1 := neg_one_pow_even (R := ℤ) he
    rcases hL with hL1 | hLm1
    · rw [hL1, hp]
    · exfalso
      have hz : (-1 : ZMod Q) = (-1 : ZMod Q) ^ m := by simpa [hLm1] using hLz
      have hpz : (-1 : ZMod Q) ^ m = 1 := neg_one_pow_even (R := ZMod Q) he
      rw [hpz] at hz
      exact ZsigLean.neg_one_ne_one (p := Q) hQ2 hz
  · have ho : Odd m := (Nat.not_even_iff_odd).mp he
    have hp : (-1 : ℤ) ^ m = -1 := neg_one_pow_odd (R := ℤ) ho
    rcases hL with hL1 | hLm1
    · exfalso
      have hz : (1 : ZMod Q) = (-1 : ZMod Q) ^ m := by simpa [hL1] using hLz
      have hpz : (-1 : ZMod Q) ^ m = -1 := neg_one_pow_odd (R := ZMod Q) ho
      rw [hpz] at hz
      exact (ZsigLean.neg_one_ne_one (p := Q) hQ2).symm hz
    · rw [hLm1, hp]

-- ============================================================
-- §3. ГЛАВНАЯ ТЕОРЕМА: (10/Q) = (−1)^m ДЛЯ КОМПАНЬОНА Q = 1 + m·T
-- ============================================================

/-- (3) ГЛАВНАЯ ТЕОРЕМА (theorems.md §VI «Квадратичный символ (10/Q) = (−1)^m»):
Q простое, Q ≠ 2, T = 2t (t ≥ 1), ord_Q(10) = T — Q «компаньон» (примитивный
делитель 10^T − 1; по ZsigLean.companion_form такой Q имеет вид Q = 1 + m·T,
m = (Q−1)/T — «номер рептенда», см. hm) ⟹ легендр-символ legendreSym Q 10
(т.е. (10/Q)) равен (−1)^m.
Доказательство: 10^t ≡ −1 (mod Q) (§1); критерий Эйлера в форме
legendreSym.eq_pow: (10/Q) ≡ 10^{Q/2} (mod Q), а Q нечётно ⟹ Q/2 = (Q−1)/2;
из Q − 1 = mT = m·(2t): Q = 2·(m·t) + 1 ⟹ Q/2 = m·t (two_mul_add_one_div_two);
10^{Q/2} = 10^{m·t} = (10^t)^m = (−1)^m; подъём ±1 (§2). ∎ -/
theorem companion_legendre {Q T t m : ℕ} [Fact Q.Prime] (hQ2 : Q ≠ 2)
    (ht : 1 ≤ t) (hT : T = 2 * t)
    (hord : orderOf (10 : ZMod Q) = T)
    (hm : Q - 1 = m * T) :
    legendreSym Q 10 = (-1 : ℤ) ^ m := by
  -- полушаг: 10^t ≡ −1 (mod Q)
  have hneg : (10 : ZMod Q) ^ t = -1 :=
    pow_half_neg_one_of_order_eq (Q := Q) (b := 10) (T := T) (t := t) ht hT hord
  -- 10 ≠ 0 в ZMod Q (иначе 10^T = 0 ≠ 1 = 10^T; нужно для eq_one_or_neg_one)
  have h10 : (10 : ZMod Q) ≠ 0 := by
    intro hz
    have hpow0 : (10 : ZMod Q) ^ T = 0 := by
      rw [hz]
      exact zero_pow (by omega : T ≠ 0)
    have hpow1 : (10 : ZMod Q) ^ T = 1 := by
      rw [← hord]
      exact pow_orderOf_eq_one (10 : ZMod Q)
    have hz1 : ((1 : ℕ) : ZMod Q) = 0 := by simpa using (hpow1.symm.trans hpow0)
    have hd : Q ∣ 1 := (ZMod.natCast_eq_zero_iff 1 Q).mp hz1
    have hle : Q ≤ 1 := Nat.le_of_dvd (by norm_num : 0 < 1) hd
    have h2 : 2 ≤ Q := (Fact.out : Nat.Prime Q).two_le
    omega
  have hL01 : legendreSym Q 10 = 1 ∨ legendreSym Q 10 = -1 :=
    legendreSym.eq_one_or_neg_one (p := Q) (a := (10 : ℤ)) (by simpa using h10)
  -- арифметика показателей: Q − 1 = mT = 2·(m·t) ⟹ Q = 2·(m·t) + 1
  have hm' : Q - 1 = 2 * (m * t) := by
    rw [hm, hT]
    ring
  have hQeq : Q = 2 * (m * t) + 1 := by
    have hQ1 : 1 ≤ Q := (Fact.out : Nat.Prime Q).pos
    omega
  have hExp : Q / 2 = m * t := by
    rw [hQeq]
    exact two_mul_add_one_div_two (m * t)
  -- степенная цепочка в ZMod Q: 10^{Q/2} = 10^{m·t} = (10^t)^m = (−1)^m
  have hpow : (10 : ZMod Q) ^ (Q / 2) = ((-1 : ℤ) ^ m : ZMod Q) := by
    rw [hExp]
    calc
      (10 : ZMod Q) ^ (m * t) = ((10 : ZMod Q) ^ t) ^ m := by
        rw [Nat.mul_comm m t]
        rw [pow_mul]
      _ = (-1 : ZMod Q) ^ m := by rw [hneg]
      _ = ((-1 : ℤ) ^ m : ZMod Q) := by simp
  -- критерий Эйлера (legendreSym.eq_pow) + подъём в ℤ
  have hLz : (legendreSym Q 10 : ZMod Q) = ((-1 : ℤ) ^ m : ZMod Q) := by
    calc
      (legendreSym Q 10 : ZMod Q) = (10 : ZMod Q) ^ (Q / 2) := by
        simpa using (legendreSym.eq_pow (p := Q) (a := (10 : ℤ)))
      _ = ((-1 : ℤ) ^ m : ZMod Q) := hpow
  exact eq_neg_one_pow_of_zmod_eq (Q := Q) (m := m) hQ2 hL01 hLz

-- ============================================================
-- §4. ПОРЯДКИ-СВИДЕТЕЛИ: ord_Q(10) = T (проверка степеней по делителям T;
--      ZsigFull.orderOf_eq_of_pow_check, все вычисления — decide (kernel))
-- ============================================================

/-- ord_13(10) = 6 (13 — компаньон P=7, T=6; 10^3 ≡ −1 (mod 13)). -/
lemma orderOf_10_13 : orderOf (10 : ZMod 13) = 6 := by
  refine ZsigFull.orderOf_eq_of_pow_check (p := 13) (b := 10) (N := 6) (by norm_num) ?_ ?_
  · decide
  · intro d hd hlt
    have hcases : d = 1 ∨ d = 2 ∨ d = 3 := by
      interval_cases d <;> norm_num at hd <;> decide
    rcases hcases with rfl | rfl | rfl <;> decide

/-- ord_17(10) = 16 (17 — full reptend: T = 16; 10^8 ≡ −1 (mod 17)). -/
lemma orderOf_10_17 : orderOf (10 : ZMod 17) = 16 := by
  refine ZsigFull.orderOf_eq_of_pow_check (p := 17) (b := 10) (N := 16) (by norm_num) ?_ ?_
  · decide
  · intro d hd hlt
    have hcases : d = 1 ∨ d = 2 ∨ d = 4 ∨ d = 8 := by
      interval_cases d <;> norm_num at hd <;> decide
    rcases hcases with rfl | rfl | rfl | rfl <;> decide

/-- ord_4093(10) = 22 (4093 = 1 + 186·22 — компаньон P=23, T=22;
10^11 ≡ −1 (mod 4093): 4093 | 10^11 + 1 = 11^2·23·4093·8779). -/
lemma orderOf_10_4093 : orderOf (10 : ZMod 4093) = 22 := by
  refine ZsigFull.orderOf_eq_of_pow_check (p := 4093) (b := 10) (N := 22) (by norm_num) ?_ ?_
  · decide
  · intro d hd hlt
    have hcases : d = 1 ∨ d = 2 ∨ d = 11 := by
      interval_cases d <;> norm_num at hd <;> decide
    rcases hcases with rfl | rfl | rfl <;> decide

/-- ord_8779(10) = 22 (8779 = 1 + 399·22 — компаньон P=23, T=22). -/
lemma orderOf_10_8779 : orderOf (10 : ZMod 8779) = 22 := by
  refine ZsigFull.orderOf_eq_of_pow_check (p := 8779) (b := 10) (N := 22) (by norm_num) ?_ ?_
  · decide
  · intro d hd hlt
    have hcases : d = 1 ∨ d = 2 ∨ d = 11 := by
      interval_cases d <;> norm_num at hd <;> decide
    rcases hcases with rfl | rfl | rfl <;> decide

/-- ord_52579(10) = 18 (52579 = 1 + 2921·18 — компаньон P=19, T=18;
10^9 ≡ −1 (mod 52579): 52579 | 10^9 + 1 = 1001·999001/19·...). -/
lemma orderOf_10_52579 : orderOf (10 : ZMod 52579) = 18 := by
  refine ZsigFull.orderOf_eq_of_pow_check (p := 52579) (b := 10) (N := 18) (by norm_num) ?_ ?_
  · decide
  · intro d hd hlt
    have hcases : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 6 ∨ d = 9 := by
      interval_cases d <;> norm_num at hd <;> decide
    rcases hcases with rfl | rfl | rfl | rfl | rfl <;> decide

/-- ord_5882353(10) = 16 (5882353 = 1 + 367647·16 — компаньон P=17, T=16;
10^8 ≡ −1 (mod 5882353): 5882353 | 10^8 + 1 = 17·5882353). -/
lemma orderOf_10_5882353 : orderOf (10 : ZMod 5882353) = 16 := by
  refine ZsigFull.orderOf_eq_of_pow_check (p := 5882353) (b := 10) (N := 16) (by norm_num) ?_ ?_
  · decide
  · intro d hd hlt
    have hcases : d = 1 ∨ d = 2 ∨ d = 4 ∨ d = 8 := by
      interval_cases d <;> norm_num at hd <;> decide
    rcases hcases with rfl | rfl | rfl | rfl <;> decide

-- ============================================================
-- §5. СВИДЕТЕЛИ: (10/Q) = (−1)^m (companion_legendre + порядки §4)
--
-- формулировки legendreSym Q 10 требуют [Fact Q.Prime] — объявляем
-- конкретные (доказанные norm_num) instance'ы для всех используемых Q.
-- ============================================================

instance fact_prime_7 : Fact (Nat.Prime 7) := ⟨by norm_num⟩
instance fact_prime_13 : Fact (Nat.Prime 13) := ⟨by norm_num⟩
instance fact_prime_17 : Fact (Nat.Prime 17) := ⟨by norm_num⟩
instance fact_prime_19 : Fact (Nat.Prime 19) := ⟨by norm_num⟩
instance fact_prime_23 : Fact (Nat.Prime 23) := ⟨by norm_num⟩
instance fact_prime_4093 : Fact (Nat.Prime 4093) := ⟨by norm_num⟩
instance fact_prime_8779 : Fact (Nat.Prime 8779) := ⟨by norm_num⟩
instance fact_prime_52579 : Fact (Nat.Prime 52579) := ⟨by norm_num⟩
instance fact_prime_5882353 : Fact (Nat.Prime 5882353) := ⟨by norm_num⟩

/-- (P=7, T=6, m=1): сам P — «компаньон» с m = 1: (10/7) = −1. -/
theorem legendre_ten_7 : legendreSym 7 10 = -1 := by
  have hmain := companion_legendre (Q := 7) (T := 6) (t := 3) (m := 1)
    (by norm_num : 7 ≠ 2) (by norm_num : 1 ≤ 3) (by norm_num : 6 = 2 * 3)
    ZsigFull.hord_six (by norm_num : 7 - 1 = 1 * 6)
  rw [hmain]
  norm_num

/-- (P=7, T=6, m=2, чётное): компаньон 13: (10/13) = 1 = (−1)^2. -/
theorem legendre_ten_13 : legendreSym 13 10 = 1 := by
  have hmain := companion_legendre (Q := 13) (T := 6) (t := 3) (m := 2)
    (by norm_num : 13 ≠ 2) (by norm_num : 1 ≤ 3) (by norm_num : 6 = 2 * 3)
    orderOf_10_13 (by norm_num : 13 - 1 = 2 * 6)
  rw [hmain]
  norm_num

/-- (P=17, T=16, m=1): сам P: (10/17) = −1. -/
theorem legendre_ten_17 : legendreSym 17 10 = -1 := by
  have hmain := companion_legendre (Q := 17) (T := 16) (t := 8) (m := 1)
    (by norm_num : 17 ≠ 2) (by norm_num : 1 ≤ 8) (by norm_num : 16 = 2 * 8)
    orderOf_10_17 (by norm_num : 17 - 1 = 1 * 16)
  rw [hmain]
  norm_num

/-- (P=17, T=16, m=367647, нечётное): компаньон 5882353: (10/5882353) = −1. -/
theorem legendre_ten_5882353 : legendreSym 5882353 10 = -1 := by
  have hmain := companion_legendre (Q := 5882353) (T := 16) (t := 8) (m := 367647)
    (by norm_num : 5882353 ≠ 2) (by norm_num : 1 ≤ 8) (by norm_num : 16 = 2 * 8)
    orderOf_10_5882353 (by norm_num : 5882353 - 1 = 367647 * 16)
  rw [hmain]
  norm_num

/-- (P=19, T=18, m=1): сам P: (10/19) = −1. -/
theorem legendre_ten_19 : legendreSym 19 10 = -1 := by
  have hmain := companion_legendre (Q := 19) (T := 18) (t := 9) (m := 1)
    (by norm_num : 19 ≠ 2) (by norm_num : 1 ≤ 9) (by norm_num : 18 = 2 * 9)
    ZsigFull.hord_eighteen (by norm_num : 19 - 1 = 1 * 18)
  rw [hmain]
  norm_num

/-- (P=19, T=18, m=2921, нечётное): компаньон 52579: (10/52579) = −1. -/
theorem legendre_ten_52579 : legendreSym 52579 10 = -1 := by
  have hmain := companion_legendre (Q := 52579) (T := 18) (t := 9) (m := 2921)
    (by norm_num : 52579 ≠ 2) (by norm_num : 1 ≤ 9) (by norm_num : 18 = 2 * 9)
    orderOf_10_52579 (by norm_num : 52579 - 1 = 2921 * 18)
  rw [hmain]
  norm_num

/-- (P=23, T=22, m=1): сам P: (10/23) = −1. -/
theorem legendre_ten_23 : legendreSym 23 10 = -1 := by
  have hmain := companion_legendre (Q := 23) (T := 22) (t := 11) (m := 1)
    (by norm_num : 23 ≠ 2) (by norm_num : 1 ≤ 11) (by norm_num : 22 = 2 * 11)
    ZsigFull.hord_twentytwo (by norm_num : 23 - 1 = 1 * 22)
  rw [hmain]
  norm_num

/-- (P=23, T=22, m=186, чётное): компаньон 4093: (10/4093) = 1 = (−1)^186. -/
theorem legendre_ten_4093 : legendreSym 4093 10 = 1 := by
  have hmain := companion_legendre (Q := 4093) (T := 22) (t := 11) (m := 186)
    (by norm_num : 4093 ≠ 2) (by norm_num : 1 ≤ 11) (by norm_num : 22 = 2 * 11)
    orderOf_10_4093 (by norm_num : 4093 - 1 = 186 * 22)
  rw [hmain]
  norm_num

/-- (P=23, T=22, m=399, нечётное): компаньон 8779: (10/8779) = −1 = (−1)^399. -/
theorem legendre_ten_8779 : legendreSym 8779 10 = -1 := by
  have hmain := companion_legendre (Q := 8779) (T := 22) (t := 11) (m := 399)
    (by norm_num : 8779 ≠ 2) (by norm_num : 1 ≤ 11) (by norm_num : 22 = 2 * 11)
    orderOf_10_8779 (by norm_num : 8779 - 1 = 399 * 22)
  rw [hmain]
  norm_num

-- ============================================================
-- §6. КОМПАНЬОНЫ ЛЕЖАТ В «ГНЕЗДЕ»: Q | Φ_T(10) (ZsigFull §4 обратный мост
--      dvd_cyclotomic10_of_orderOf: ord_Q(10) = T ⟹ Q | Φ_T(10))
-- ============================================================

/-- 13 | Φ_6(10) = 91 = 7·13. -/
theorem dvd_cyclotomic10_13 : (13 : ℤ) ∣ ZsigFull.cyclotomic10 6 := by
  exact ZsigFull.dvd_cyclotomic10_of_orderOf (T := 6) (q := 13) (by norm_num) orderOf_10_13

/-- 4093 | Φ_22(10) (9090909091 = 11·23·4093·8779). -/
theorem dvd_cyclotomic10_4093 : (4093 : ℤ) ∣ ZsigFull.cyclotomic10 22 := by
  exact ZsigFull.dvd_cyclotomic10_of_orderOf (T := 22) (q := 4093) (by norm_num) orderOf_10_4093

/-- 8779 | Φ_22(10). -/
theorem dvd_cyclotomic10_8779 : (8779 : ℤ) ∣ ZsigFull.cyclotomic10 22 := by
  exact ZsigFull.dvd_cyclotomic10_of_orderOf (T := 22) (q := 8779) (by norm_num) orderOf_10_8779

/-- 52579 | Φ_18(10) = 999001 = 19·52579. -/
theorem dvd_cyclotomic10_52579 : (52579 : ℤ) ∣ ZsigFull.cyclotomic10 18 := by
  exact ZsigFull.dvd_cyclotomic10_of_orderOf (T := 18) (q := 52579) (by norm_num) orderOf_10_52579

/-- 5882353 | Φ_16(10) = 100000001 = 17·5882353. -/
theorem dvd_cyclotomic10_5882353 : (5882353 : ℤ) ∣ ZsigFull.cyclotomic10 16 := by
  exact ZsigFull.dvd_cyclotomic10_of_orderOf (T := 16) (q := 5882353) (by norm_num) orderOf_10_5882353

end CompanionNest
