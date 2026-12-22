/-
  pairs_quartic.lean — УНИВЕРСАЛЬНАЯ КВАРТИКА СТЫКОВОЧНЫХ ПАР (LEANIFY §83).

  ПОСТАНОВКА (ath/research/orbit_pairs_deep.md §4.3; отчёт pairs_criterion_report.md).
  Стыковочная пара базы 10: простые P, Q = 2P−1, T := P−1; ord_P(10) = T и
  ord_Q(10) = T. Тогда (Q−1)/4 = T/2 — целое число, и

      10^{(Q−1)/4} ≡ −1 (mod Q)        («универсальная квартика»)

  (данные: 18 474/18 474 пар). Следствие: 10 — квадратичный вычет, но НЕ
  биквадратичный вычет mod Q (аналог «инвертированной гипотезы Гаусса» для базы 2).

  ЧТО ДОКАЗАНО (0 sorry / 0 axiom / 0 native_decide):
  §0  Мостики: ZMod-степень = −1 через Nat-сравнение a^e % M = M−1 (norm_num);
      арифметика деления на 4;
  §1  ЕДИНСТВЕННОСТЬ ПОРЯДКА 2: в F_q (q нечётное простое) x² = 1 ∧ x ≠ 1 ⟹ x = −1,
      и orderOf x = 2 ⟺ x = −1;
  §2  ЯДРО: ord_q(b) = 2m ⟹ b^m = −1 (и порядок b^m равен ровно 2);
  §3  Арифметика пары: Q = 2P−1, P ≥ 3 ⟹ Q ≡ 1 (mod 4), 4 | Q−1,
      (Q−1)/4 = (P−1)/2, 2·((Q−1)/4) = P−1;
  §4  ГЛАВНАЯ ТЕОРЕМА: IsSGPair P Q 10 ⟹ 10^{(Q−1)/4} = −1 (mod Q);
  §5  ТОЧНАЯ ЭКВИВАЛЕНТНОСТЬ (для статьи): x^{(Q−1)/4} = −1 ⟺ x^{(Q−1)/2} = 1
      и x не биквадрат (x ≠ 0, 4 | Q−1);
  §6  СЛЕДСТВИЕ: для стыковочной пары 10^{(Q−1)/4} = −1, 10 — QR, не биквадрат,
      порядок 10^{(Q−1)/4} равен ровно 2;
  §7  ВИТРИНЫ: пары (7,13), (727,1453), (2221,4441), (2539,5077), (3019,6037),
      (3967,7933) — вывод из §4 + прямые численные проверки 10^e mod Q = Q−1.

  Переиспользование: zsigmondy_lean (ZsigLean.IsSGPair, neg_one_ne_one),
  pairs_criterion (PairsCriterion.sg_pair_*, zmod-мостик norm_num).
-/
import Mathlib.NumberTheory.Fermat
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic
import zsigmondy_lean
import pairs_criterion

set_option exponentiation.threshold 8000
set_option linter.style.haveILetI false

namespace PairsQuartic

-- ============================================================
-- §0. Мостики: ZMod-степень = −1; арифметика деления на 4
-- ============================================================

/-- a^e ≡ M−1 (mod M) в Nat ⟹ (a : ZMod M)^e = −1. -/
lemma zmod_pow_eq_neg_one_of_mod {M a e : ℕ} (hM : 0 < M)
    (h : a ^ e % M = M - 1) : (a : ZMod M) ^ e = -1 := by
  have hr : M - 1 < M := by omega
  rw [PairsCriterion.zmod_pow_eq_of_mod h hr]
  have h1 : (((M - 1 : ℕ)) : ZMod M) + 1 = 0 := by
    calc (((M - 1 : ℕ)) : ZMod M) + 1
        = (((M - 1 : ℕ)) : ZMod M) + ((1 : ℕ) : ZMod M) := by simp
      _ = (((M - 1 + 1 : ℕ)) : ZMod M) := by rw [Nat.cast_add]
      _ = ((M : ℕ) : ZMod M) := by rw [show M - 1 + 1 = M by omega]
      _ = 0 := ZMod.natCast_self M
  calc (((M - 1 : ℕ)) : ZMod M) = (((M - 1 : ℕ)) : ZMod M) + 1 - 1 := by ring
    _ = 0 - 1 := by rw [h1]
    _ = -1 := by ring

/-- Арифметика квартики: 4 | n ⟹ 2·(n/4) = n/2. -/
lemma two_mul_div_four {n : ℕ} (h4 : 4 ∣ n) : 2 * (n / 4) = n / 2 := by
  obtain ⟨j, rfl⟩ := h4
  have h1 : 4 * j / 4 = j := Nat.mul_div_cancel_left j (by norm_num : 0 < 4)
  have h2 : 4 * j / 2 = 2 * j := by
    have h := Nat.mul_div_cancel_left (2 * j) (by norm_num : 0 < 2)
    rwa [show 2 * (2 * j) = 4 * j by ring] at h
  rw [h1, h2]

/-- Арифметика квартики: 4 | n ⟹ 4·(n/4) = n. -/
lemma four_mul_div_four {n : ℕ} (h4 : 4 ∣ n) : 4 * (n / 4) = n := by
  rw [Nat.mul_comm]
  exact Nat.div_mul_cancel h4

-- ============================================================
-- §1. ЕДИНСТВЕННЫЙ ЭЛЕМЕНТ ПОРЯДКА 2 В F_q (q НЕЧЁТНОЕ) — ЭТО −1
-- ============================================================

/-- В поле F_q (q простое): x² = 1 и x ≠ 1 ⟹ x = −1.
Доказательство: x² − 1 = (x−1)(x+1) = 0, нет делителей нуля
(mathlib sq_eq_one_iff: x² = 1 ↔ x = 1 ∨ x = −1). -/
theorem eq_neg_one_of_sq_eq_one {q : ℕ} [Fact q.Prime] {x : ZMod q}
    (hx : x ^ 2 = 1) (hx1 : x ≠ 1) : x = -1 := by
  rcases sq_eq_one_iff.mp hx with h | h
  · exact absurd h hx1
  · exact h

/-- ЛЕММА §83.1 (единственность порядка 2): в F_q (q простое, q ≠ 2)
orderOf x = 2 ⟺ x = −1. Обе стороны: (⟹) x² = 1, x ≠ 1 из порядка;
(⟸) (−1)² = 1, −1 ≠ 1 (невырожденность: q ≠ 2). -/
theorem orderOf_eq_two_iff {q : ℕ} [Fact q.Prime] (hq : q ≠ 2) (x : ZMod q) :
    orderOf x = 2 ↔ x = -1 := by
  constructor
  · intro h
    have hx2 : x ^ 2 = 1 := by simpa [h] using pow_orderOf_eq_one x
    have hx1 : x ≠ 1 := by
      intro h1
      rw [h1, orderOf_one] at h
      omega
    exact eq_neg_one_of_sq_eq_one hx2 hx1
  · intro h
    rw [h]
    have hsq : (-1 : ZMod q) ^ 2 = 1 := by ring
    have hd : orderOf (-1 : ZMod q) ∣ 2 := orderOf_dvd_of_pow_eq_one hsq
    have hne : orderOf (-1 : ZMod q) ≠ 1 := by
      intro h1
      have hx : (-1 : ZMod q) = 1 := by
        have hp := pow_orderOf_eq_one (-1 : ZMod q)
        rwa [h1, pow_one] at hp
      exact ZsigLean.neg_one_ne_one (p := q) hq hx
    rcases (Nat.dvd_prime Nat.prime_two).mp hd with h1 | h2
    · exact absurd h1 hne
    · exact h2

-- ============================================================
-- §2. ЯДРО КВАРТИКИ: ord_q(b) = 2m ⟹ b^m = −1
-- ============================================================

/-- ЛЕММА §83.2: если ord_q(b) = 2m (m > 0), то (b : ZMod q)^m = −1.
Доказательство: (b^m)² = b^{2m} = 1, при этом b^m ≠ 1 (иначе ord | m ⟹ 2m ≤ m),
значит по §1 b^m = −1. -/
theorem pow_half_eq_neg_one {q b m : ℕ} [Fact q.Prime] (hm : 0 < m)
    (hord : orderOf (b : ZMod q) = 2 * m) :
    (b : ZMod q) ^ m = -1 := by
  have hx2 : ((b : ZMod q) ^ m) ^ 2 = 1 := by
    calc ((b : ZMod q) ^ m) ^ 2 = (b : ZMod q) ^ (m * 2) := (pow_mul _ _ _).symm
      _ = (b : ZMod q) ^ (2 * m) := by rw [Nat.mul_comm]
      _ = (b : ZMod q) ^ orderOf (b : ZMod q) := by rw [← hord]
      _ = 1 := pow_orderOf_eq_one _
  have hx1 : (b : ZMod q) ^ m ≠ 1 := by
    intro h1
    have hd : orderOf (b : ZMod q) ∣ m := orderOf_dvd_of_pow_eq_one h1
    rw [hord] at hd
    have hle : 2 * m ≤ m := Nat.le_of_dvd hm hd
    omega
  exact eq_neg_one_of_sq_eq_one hx2 hx1

/-- Следствие §83.2: при ord_q(b) = 2m элемент b^m имеет порядок ровно 2. -/
theorem orderOf_pow_half_eq_two {q b m : ℕ} [Fact q.Prime] (hq : q ≠ 2) (hm : 0 < m)
    (hord : orderOf (b : ZMod q) = 2 * m) :
    orderOf ((b : ZMod q) ^ m) = 2 :=
  (orderOf_eq_two_iff hq _).mpr (pow_half_eq_neg_one hm hord)

-- ============================================================
-- §3. АРИФМЕТИКА ПАРЫ: Q = 2P−1, P ≥ 3 ⟹ Q ≡ 1 (mod 4) и (Q−1)/4 = (P−1)/2
-- ============================================================

/-- УСЛОВИЯ §83 для пары: Q = 2P−1 (P простое, P ≥ 3) ⟹
Q ≡ 1 (mod 4) ∧ 4 | Q−1 ∧ (Q−1)/4 = (P−1)/2 ∧ 2·((Q−1)/4) = P−1.
(Ключ: P = 2k+1 ⟹ Q = 4k+1, поэтому квартичный показатель (Q−1)/4 = k = (P−1)/2
целый.) -/
theorem pair_quartic_conditions {P Q : ℕ} (hP : P.Prime) (hQ : Q = 2 * P - 1)
    (hPge : 3 ≤ P) :
    Q % 4 = 1 ∧ 4 ∣ Q - 1 ∧ (Q - 1) / 4 = (P - 1) / 2 ∧
      2 * ((Q - 1) / 4) = P - 1 := by
  obtain ⟨k, hk⟩ := hP.odd_of_ne_two (by omega : P ≠ 2)
  have hQ4 : Q = 4 * k + 1 := by omega
  have hmod : Q % 4 = 1 := by omega
  have hQ1 : Q - 1 = 4 * k := by omega
  have hP1 : P - 1 = 2 * k := by omega
  have hdiv4 : (Q - 1) / 4 = k := by
    rw [hQ1, Nat.mul_div_cancel_left k (by norm_num : 0 < 4)]
  have hdiv2 : (P - 1) / 2 = k := by
    rw [hP1, Nat.mul_div_cancel_left k (by norm_num : 0 < 2)]
  exact ⟨hmod, ⟨k, hQ1⟩, by rw [hdiv4, hdiv2], by rw [hdiv4, hP1]⟩

-- ============================================================
-- §4. ГЛАВНАЯ ТЕОРЕМА §83: стыковочная пара ⟹ 10^{(Q−1)/4} = −1 (mod Q)
-- ============================================================

/-- ГЛАВНАЯ ТЕОРЕМА §83 (универсальная квартика). Пусть P, Q = 2P−1 простые,
P ≥ 3, и (P, Q) — стыковочная пара базы 10 (ord_P(10) = ord_Q(10) = P−1).
Тогда 10^{(Q−1)/4} ≡ −1 (mod Q). Так как (Q−1)/4 = (P−1)/2 = T/2 и
ord_Q(10) = T = 2·(T/2), применяем §2 (порядок 10^{T/2} равен ровно 2,
а единственный такой элемент — −1). -/
theorem sg_pair_quartic {P Q : ℕ} (hP : P.Prime) (hQ : Q.Prime)
    (hQeq : Q = 2 * P - 1) (hPge : 3 ≤ P)
    (hpair : ZsigLean.IsSGPair P Q 10) :
    (10 : ZMod Q) ^ ((Q - 1) / 4) = -1 := by
  haveI : Fact Q.Prime := ⟨hQ⟩
  obtain ⟨_, _, _, h2m⟩ := pair_quartic_conditions hP hQeq hPge
  have hm : 0 < (Q - 1) / 4 := by omega
  rcases hpair with ⟨_, _, _, _, hordQ⟩
  -- rw-нюанс: порядок в IsSGPair записан как orderOf ↑10 (Nat.cast), а цель — orderOf 10.
  have h10 : (10 : ZMod Q) = ((10 : ℕ) : ZMod Q) := by simp
  have hord : orderOf (10 : ZMod Q) = 2 * ((Q - 1) / 4) := by
    rw [h10, hordQ]
    exact h2m.symm
  exact pow_half_eq_neg_one hm hord

-- ============================================================
-- §5. ТОЧНАЯ ЭКВИВАЛЕНТНОСТЬ (формулировка для статьи):
--     x^{(Q−1)/4} = −1 ⟺ x^{(Q−1)/2} = 1 (x — QR) ∧ x не биквадрат
-- ============================================================

/-- Прямое следствие: если x^{(q−1)/4} = −1 (q простое, q ≠ 2, 4 | q−1), то x
НЕ является биквадратичным вычетом: иначе y⁴ = x ⟹ y^{q−1} = (y⁴)^{(q−1)/4} =
x^{(q−1)/4} = −1, но y^{q−1} = 1 ≠ −1. -/
theorem not_fourth_power_of_pow_quartic_neg_one {q : ℕ} [Fact q.Prime] (hq : q ≠ 2)
    (h4 : 4 ∣ q - 1) {x : ZMod q} (hx : x ^ ((q - 1) / 4) = -1) :
    ¬ ∃ y : ZMod q, y ^ 4 = x := by
  rintro ⟨y, hy⟩
  have h4m : 4 * ((q - 1) / 4) = q - 1 := four_mul_div_four h4
  have hm0 : (q - 1) / 4 ≠ 0 := by
    have h2 : 2 ≤ q := (Fact.out : q.Prime).two_le
    have h1 : 4 ≤ q - 1 := Nat.le_of_dvd (by omega) h4
    exact ne_of_gt (Nat.div_pos h1 (by norm_num))
  have hmain : (y ^ 4) ^ ((q - 1) / 4) = -1 := by
    rw [hy, hx]
  by_cases hy0 : y = 0
  · rw [hy0, zero_pow (by norm_num : (4 : ℕ) ≠ 0), zero_pow hm0] at hmain
    exact (neg_ne_zero.mpr one_ne_zero) hmain.symm
  · have hfermat : (y ^ 4) ^ ((q - 1) / 4) = 1 := by
      rw [← pow_mul, h4m]
      exact ZMod.pow_card_sub_one_eq_one (p := q) hy0
    rw [hfermat] at hmain
    exact ZsigLean.neg_one_ne_one (p := q) hq hmain.symm

/-- Обратное: если x^{(q−1)/4} = 1 (q простое, q ≠ 2, 4 | q−1, x ≠ 0),
то x — биквадрат. Доказательство: x^{(q−1)/2} = (x^{(q−1)/4})² = 1, по критерию
Эйлера x = z²; тогда z^{(q−1)/2} = (z²)^{(q−1)/4} = x^{(q−1)/4} = 1, снова
критерий Эйлера: z = w²; значит x = z² = w⁴. -/
theorem exists_fourth_power_of_pow_quartic_eq_one {q : ℕ} [Fact q.Prime] (hq : q ≠ 2)
    (h4 : 4 ∣ q - 1) {x : ZMod q} (hx : x ≠ 0)
    (h1 : x ^ ((q - 1) / 4) = 1) : ∃ y : ZMod q, y ^ 4 = x := by
  have hq2 : q / 2 = (q - 1) / 2 := by
    have hodd : q % 2 = 1 := by
      obtain ⟨k, hk⟩ := (Fact.out : q.Prime).odd_of_ne_two hq
      omega
    omega
  have h2m : 2 * ((q - 1) / 4) = (q - 1) / 2 := two_mul_div_four h4
  have hxqr : IsSquare x := by
    rw [ZMod.euler_criterion (p := q) hx, hq2]
    calc x ^ ((q - 1) / 2) = (x ^ ((q - 1) / 4)) ^ 2 := by
          rw [← h2m, ← pow_mul, Nat.mul_comm]
      _ = 1 := by rw [h1]; norm_num
  obtain ⟨z, hz⟩ := hxqr
  have hz2 : z ^ 2 = x := by rw [pow_two]; exact hz.symm
  have hz0 : z ≠ 0 := by
    intro h0
    rw [h0] at hz2
    rw [zero_pow (by norm_num : (2 : ℕ) ≠ 0)] at hz2
    exact hx hz2.symm
  have hzqr : z ^ ((q - 1) / 2) = 1 := by
    calc z ^ ((q - 1) / 2) = (z ^ 2) ^ ((q - 1) / 4) := by
          rw [← h2m, ← pow_mul]
      _ = x ^ ((q - 1) / 4) := by rw [hz2]
      _ = 1 := h1
  obtain ⟨w, hw⟩ := (ZMod.euler_criterion (p := q) hz0).mpr (by rw [hq2]; exact hzqr)
  have hw2 : w ^ 2 = z := by rw [pow_two]; exact hw.symm
  exact ⟨w, by rw [show w ^ 4 = (w ^ 2) ^ 2 by ring, hw2, hz2]⟩

/-- ТОЧНАЯ ЭКВИВАЛЕНТНОСТЬ §83 (формулировка для статьи): для простого q ≠ 2,
4 | q−1 и x ≠ 0:
    x^{(q−1)/4} = −1  ⟺  x^{(q−1)/2} = 1  ∧  x не является биквадратом.
(⟹) — not_fourth_power_of_pow_quartic_neg_one + возведение в квадрат;
(⟸) — (x^{(q−1)/4})² = x^{(q−1)/2} = 1, поэтому x^{(q−1)/4} = ±1; случай +1
даёт биквадрат по exists_fourth_power_of_pow_quartic_eq_one. -/
theorem quartic_eq_neg_one_iff {q : ℕ} [Fact q.Prime] (hq : q ≠ 2) (h4 : 4 ∣ q - 1)
    {x : ZMod q} (hx : x ≠ 0) :
    x ^ ((q - 1) / 4) = -1 ↔
      x ^ ((q - 1) / 2) = 1 ∧ ¬ ∃ y : ZMod q, y ^ 4 = x := by
  have h2m : 2 * ((q - 1) / 4) = (q - 1) / 2 := two_mul_div_four h4
  constructor
  · intro hneg
    refine ⟨?_, not_fourth_power_of_pow_quartic_neg_one hq h4 hneg⟩
    calc x ^ ((q - 1) / 2) = (x ^ ((q - 1) / 4)) ^ 2 := by
          rw [← h2m, ← pow_mul, Nat.mul_comm]
      _ = 1 := by rw [hneg]; norm_num
  · rintro ⟨hqr, hnot⟩
    have hsq : (x ^ ((q - 1) / 4)) ^ 2 = 1 := by
      calc (x ^ ((q - 1) / 4)) ^ 2 = x ^ ((q - 1) / 2) := by
            rw [← pow_mul, ← h2m, Nat.mul_comm]
        _ = 1 := hqr
    rcases sq_eq_one_iff.mp hsq with h1 | hneg
    · exact absurd (exists_fourth_power_of_pow_quartic_eq_one hq h4 hx h1) hnot
    · exact hneg

-- ============================================================
-- §6. СЛЕДСТВИЕ ДЛЯ СТАТЬИ: для стыковочной пары
-- ============================================================

/-- СЛЕДСТВИЕ §83 (итог для статьи). Для стыковочной пары (P, Q = 2P−1) базы 10:
(1) 10^{(Q−1)/4} = −1 (universal quartic);
(2) 10^{(Q−1)/2} = 1 — 10 квадратичный вычет mod Q;
(3) 10 — НЕ биквадратичный вычет mod Q;
(4) порядок элемента 10^{(Q−1)/4} равен ровно 2 (единственный такой — −1).
Пункты (2)–(3) — через точную эквивалентность §5, (4) — через §1. -/
theorem sg_pair_quartic_corollary {P Q : ℕ} (hP : P.Prime) (hQ : Q.Prime)
    (hQeq : Q = 2 * P - 1) (hPge : 3 ≤ P) (hpair : ZsigLean.IsSGPair P Q 10) :
    (10 : ZMod Q) ^ ((Q - 1) / 4) = -1 ∧
      (10 : ZMod Q) ^ ((Q - 1) / 2) = 1 ∧
      (¬ ∃ y : ZMod Q, y ^ 4 = 10) ∧
      orderOf ((10 : ZMod Q) ^ ((Q - 1) / 4)) = 2 := by
  haveI : Fact Q.Prime := ⟨hQ⟩
  have hQne : Q ≠ 2 := by omega
  have hneg : (10 : ZMod Q) ^ ((Q - 1) / 4) = -1 :=
    sg_pair_quartic hP hQ hQeq hPge hpair
  obtain ⟨_, h4, _, h2m⟩ := pair_quartic_conditions hP hQeq hPge
  have hm0 : (Q - 1) / 4 ≠ 0 := by omega
  have hx0 : (10 : ZMod Q) ≠ 0 := by
    intro h0
    rw [h0, zero_pow hm0] at hneg
    exact (neg_ne_zero.mpr one_ne_zero) hneg.symm
  obtain ⟨hqr, hnot4⟩ := (quartic_eq_neg_one_iff hQne h4 hx0).mp hneg
  exact ⟨hneg, hqr, hnot4, (orderOf_eq_two_iff hQne _).mpr hneg⟩

-- ============================================================
-- §7. ВИТРИНЫ: пары отчёта orbit_pairs_deep.md §3.2
--     (значения — sympy, сверены питоном: 10^{(Q−1)/4} mod Q = Q−1)
-- ============================================================

-- (7, 13): (Q−1)/4 = 3, 10^3 = 1000 ≡ 12 = −1 (mod 13)
theorem quartic_7_13 : (10 : ZMod 13) ^ ((13 - 1) / 4) = -1 :=
  sg_pair_quartic (P := 7) (Q := 13) PairsCriterion.prime_7 PairsCriterion.prime_13
    (by norm_num) (by norm_num) PairsCriterion.sg_pair_7_13_base10

theorem quartic_7_13_value : (10 : ZMod 13) ^ ((13 - 1) / 4) = -1 :=
  zmod_pow_eq_neg_one_of_mod (M := 13) (a := 10) (e := (13 - 1) / 4)
    (by norm_num) (by norm_num)

/-- Витрина статьи для первой пары в численной форме: 10³ = −1, 10⁶ = 1,
10 не биквадрат mod 13, порядок 10³ равен 2. -/
theorem corollary_7_13 :
    (10 : ZMod 13) ^ 3 = -1 ∧ (10 : ZMod 13) ^ 6 = 1 ∧
      (¬ ∃ y : ZMod 13, y ^ 4 = 10) ∧ orderOf ((10 : ZMod 13) ^ 3) = 2 := by
  have h := sg_pair_quartic_corollary (P := 7) (Q := 13) PairsCriterion.prime_7
    PairsCriterion.prime_13 (by norm_num) (by norm_num) PairsCriterion.sg_pair_7_13_base10
  have h3 : (13 - 1) / 4 = 3 := by norm_num
  have h6 : (13 - 1) / 2 = 6 := by norm_num
  refine ⟨?_, ?_, h.2.2.1, ?_⟩
  · rw [← h3]; exact h.1
  · rw [← h6]; exact h.2.1
  · rw [← h3]; exact h.2.2.2

-- (727, 1453): (Q−1)/4 = 363, 10^363 ≡ 1452 = −1 (mod 1453)
theorem quartic_727_1453 : (10 : ZMod 1453) ^ ((1453 - 1) / 4) = -1 :=
  sg_pair_quartic (P := 727) (Q := 1453) PairsCriterion.prime_727 PairsCriterion.prime_1453
    (by norm_num) (by norm_num) PairsCriterion.sg_pair_727_1453_base10

theorem quartic_727_1453_value : (10 : ZMod 1453) ^ ((1453 - 1) / 4) = -1 :=
  zmod_pow_eq_neg_one_of_mod (M := 1453) (a := 10) (e := (1453 - 1) / 4)
    (by norm_num) (by norm_num)

-- (2221, 4441): (Q−1)/4 = 1110, 10^1110 ≡ 4440 = −1 (mod 4441)
theorem quartic_2221_4441 : (10 : ZMod 4441) ^ ((4441 - 1) / 4) = -1 :=
  sg_pair_quartic (P := 2221) (Q := 4441) PairsCriterion.prime_2221 PairsCriterion.prime_4441
    (by norm_num) (by norm_num) PairsCriterion.sg_pair_2221_4441_base10

theorem quartic_2221_4441_value : (10 : ZMod 4441) ^ ((4441 - 1) / 4) = -1 :=
  zmod_pow_eq_neg_one_of_mod (M := 4441) (a := 10) (e := (4441 - 1) / 4)
    (by norm_num) (by norm_num)

-- (2539, 5077): (Q−1)/4 = 1269, 10^1269 ≡ 5076 = −1 (mod 5077)
theorem quartic_2539_5077 : (10 : ZMod 5077) ^ ((5077 - 1) / 4) = -1 :=
  sg_pair_quartic (P := 2539) (Q := 5077) PairsCriterion.prime_2539 PairsCriterion.prime_5077
    (by norm_num) (by norm_num) PairsCriterion.sg_pair_2539_5077_base10

theorem quartic_2539_5077_value : (10 : ZMod 5077) ^ ((5077 - 1) / 4) = -1 :=
  zmod_pow_eq_neg_one_of_mod (M := 5077) (a := 10) (e := (5077 - 1) / 4)
    (by norm_num) (by norm_num)

-- (3019, 6037): (Q−1)/4 = 1509, 10^1509 ≡ 6036 = −1 (mod 6037)
theorem quartic_3019_6037 : (10 : ZMod 6037) ^ ((6037 - 1) / 4) = -1 :=
  sg_pair_quartic (P := 3019) (Q := 6037) PairsCriterion.prime_3019 PairsCriterion.prime_6037
    (by norm_num) (by norm_num) PairsCriterion.sg_pair_3019_6037_base10

theorem quartic_3019_6037_value : (10 : ZMod 6037) ^ ((6037 - 1) / 4) = -1 :=
  zmod_pow_eq_neg_one_of_mod (M := 6037) (a := 10) (e := (6037 - 1) / 4)
    (by norm_num) (by norm_num)

-- (3967, 7933): (Q−1)/4 = 1983, 10^1983 ≡ 7932 = −1 (mod 7933)
theorem quartic_3967_7933 : (10 : ZMod 7933) ^ ((7933 - 1) / 4) = -1 :=
  sg_pair_quartic (P := 3967) (Q := 7933) PairsCriterion.prime_3967 PairsCriterion.prime_7933
    (by norm_num) (by norm_num) PairsCriterion.sg_pair_3967_7933_base10

theorem quartic_3967_7933_value : (10 : ZMod 7933) ^ ((7933 - 1) / 4) = -1 :=
  zmod_pow_eq_neg_one_of_mod (M := 7933) (a := 10) (e := (7933 - 1) / 4)
    (by norm_num) (by norm_num)

end PairsQuartic
