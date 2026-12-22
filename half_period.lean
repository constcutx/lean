import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.Prime

set_option linter.style.haveILetI false

-- ============================================================
-- half_period.lean — ПОЛУПЕРИОДНЫЙ КРИТЕРИЙ (Эйлер/Лежандр), SAFE PRIMES,
-- КОНТРПРИМЕР «(b/p) = 1 ⇏ k = 2» (плановые пункты 75–77, агент A6)
-- (namespace HalfPeriod; самодостаточный файл; реестры не трогаются)
--
-- СЮЖЕТ. p — нечётное простое, b — основание системы счисления,
-- ⟨b⟩ ⊆ (Z/p)* — подгруппа, порождённая b; индекс k = (p−1)/ord_p(b)
-- («reptend index»). В проекте k = 2 («2nd reptend / half-period»,
-- OEIS A097443 в базе 10) означает ord_p(b) = (p−1)/2 — период 1/p
-- имеет половинную длину.
--
-- §1 (пункт 76). КРИТЕРИЙ ЭЙЛЕРА в форме, нужной проекту:
--     b^{(p−1)/2} ≡ 1 (mod p)  ⟺  (b/p) = 1,
--   т.е. b^{(p−1)/2} = 1 ⟺ b — квадратичный вычет (mathlib:
--   ZMod.euler_criterion, legendreSym.eq_one_iff). Следствия:
--     * ord_p(b) ∣ (p−1)/2 ⟺ (b/p) = 1     [orderOf_dvd_half_iff_quadratic];
--     * b ∈ QR ⟺ ord_p(b) ∣ (p−1)/2         [isSquare_iff_orderOf_dvd_half];
--     * «half-period ⟺ ⟨b⟩ = QR»: ord_p(b) = (p−1)/2 ⟺ b ∈ QR и
--       (p−1)/2 ∣ ord_p(b) [orderOf_eq_half_iff_generates_qr]
--       (⟨b⟩ ⊆ QR и |⟨b⟩| ≥ |QR|; в циклической группе (Z/p)* подгруппа
--       порядка (p−1)/2 единственна — это квадраты);
--     * дополнение для невычетов: b^{(p−1)/2} = −1 ⟺ (b/p) = −1
--       [pow_half_eq_neg_one_iff_quadratic].
--
-- §2 (пункт 77). SAFE PRIMES p = 2q+1 (q простое): по Лагранжу
--   ord_p(b) ∣ p−1 = 2q, значит ord_p(b) ∈ {1, 2, q, 2q}
--   [orderOf_mem_of_safe_prime]; полная характеризация:
--     * b ∈ QR, b ≠ 1 ⟹ ord = q (k = 2, half)   [orderOf_eq_q_iff_of_safe_prime];
--     * b ∉ QR, b ≠ −1 ⟹ ord = 2q (k = 1, full)
--       [orderOf_eq_two_mul_iff_of_safe_prime]
--       (b ∉ QR ⟹ ord ∤ q; остаются 2 и 2q, а ord = 2 — это ровно b = −1).
--   Т.е. на safe primes выбор между «half (k = 2)» и «full (k = 1)» решает
--   ровно символ Лежандра (b/p) = ±1.
--
-- §3 (пункт 75). КОНТРПРИМЕР / УРОК. Знак (b/p) НЕ равнозначен «k = 2»:
--     * p = 37, b = 10: (10/37) = +1 (10 = 11² mod 37), но ord_37(10) = 3,
--       k = 36/3 = 12 ≠ 2. (Честный пересчёт ТЗ: предполагалось (10/37) = −1;
--       на деле +1 — тем сильнее урок: даже (b/p) = 1 не даёт k = 2;
--       нужно ровно ord = (p−1)/2, т.е. ⟨b⟩ = QR, а не только b ∈ QR.)
--     * p = 7, b = 10: (10/7) = −1, но ord_7(10) = 6 = p−1 (full, k = 1 ≠ 2):
--       при (b/p) = −1 полупериод невозможен и подавно (b^((p−1)/2) = −1 ≠ 1).
--   Итог: k = 2 ⟺ (b/p) = 1 И b порождает QR; знак (b/p) = ±1 говорит лишь
--   о принадлежности подгруппе, но не о её размере.
--
-- §4. ВИТРИНЫ ордеров base 10 на safe primes (сверено Python-ом):
--   p = 7   (q = 3):   ord = 6   = 2q (full, k = 1), (10/7)   = −1
--   p = 23  (q = 11):  ord = 22  = 2q (full, k = 1), (10/23)  = −1
--   p = 47  (q = 23):  ord = 46  = 2q (full, k = 1), (10/47)  = −1
--   p = 59  (q = 29):  ord = 58  = 2q (full, k = 1), (10/59)  = −1
--   p = 83  (q = 41):  ord = 41  = q  (half, k = 2), (10/83)  = +1
--   p = 107 (q = 53):  ord = 53  = q  (half, k = 2), (10/107) = +1
--   p = 227 (q = 113): ord = 113 = q  (half, k = 2), (10/227) = +1
-- (набор отвечает данным плана: 7, 23, 47, 59 — full; 83, 107, 227 — k = 2).
--
-- Запрещено: sorry/axiom/native_decide/unsafe (не используются).
-- ============================================================

namespace HalfPeriod

-- ============================================================
-- §0. ВСПОМОГАТЕЛЬНЫЕ ЛЕММЫ
-- ============================================================

/-- Для нечётного простого p: (p−1)/2 = p/2. -/
lemma half_eq_div_two (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) : (p - 1) / 2 = p / 2 := by
  have hpodd : p % 2 = 1 :=
    (Nat.Prime.mod_two_eq_one_iff_ne_two (Fact.out : p.Prime)).mpr hp2
  omega

/-- В ZMod p (p ≠ 2): −1 ≠ 1. -/
lemma neg_one_ne_one_zmod (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) : (-1 : ZMod p) ≠ 1 := by
  haveI : Fact (2 < p) := ⟨by
    have h := (Fact.out : p.Prime).two_le
    omega⟩
  exact ZMod.neg_one_ne_one

/-- orderOf (−1 : ZMod p) = 2 для нечётного простого p. -/
lemma orderOf_neg_one_eq_two (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    orderOf (-1 : ZMod p) = 2 := by
  have hneg : (-1 : ZMod p) ≠ 1 := neg_one_ne_one_zmod p hp2
  have hdvd : orderOf (-1 : ZMod p) ∣ 2 :=
    orderOf_dvd_iff_pow_eq_one.mpr (by ring)
  have hle : orderOf (-1 : ZMod p) ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
  have hpos : 0 < orderOf (-1 : ZMod p) := Nat.pos_of_dvd_of_pos hdvd (by norm_num)
  have hne1 : orderOf (-1 : ZMod p) ≠ 1 := fun h => hneg (orderOf_eq_one_iff.mp h)
  omega

/-- Для простого N: orderOf (b : ZMod p) = N, если b^N = 1 и b ≠ 1
(собственных делителей у простого нет). -/
lemma orderOf_eq_prime_of_pow (p b N : ℕ) (hN : N.Prime)
    (hpow : (b : ZMod p) ^ N = 1) (hne : (b : ZMod p) ≠ 1) :
    orderOf (b : ZMod p) = N := by
  have hdvd : orderOf (b : ZMod p) ∣ N := orderOf_dvd_iff_pow_eq_one.mpr hpow
  rcases hN.eq_one_or_self_of_dvd (orderOf (b : ZMod p)) hdvd with h | h
  · exact absurd (orderOf_eq_one_iff.mp h) hne
  · exact h

/-- Классификация делителей 2q для простого q: d ∈ {1, 2, q, 2q}. -/
lemma eq_one_or_eq_two_or_eq_prime_or_eq_two_mul_prime {q d : ℕ} (hq : q.Prime)
    (hd : d ∣ 2 * q) : d = 1 ∨ d = 2 ∨ d = q ∨ d = 2 * q := by
  rcases hd with ⟨m, hm⟩
  have hqdvd : q ∣ d * m := by
    rw [← hm]
    exact ⟨2, by ring⟩
  rcases hq.dvd_mul.mp hqdvd with hqd | hqm
  · -- q ∣ d: d = q·k и q·k | 2q ⟹ k | 2, значит d ∈ {q, 2q}
    obtain ⟨k, hk⟩ := hqd
    rw [hk] at hm ⊢
    have hk2 : k ∣ 2 := by
      refine ⟨m, ?_⟩
      have hq2 : q * 2 = q * (k * m) := by
        calc q * 2 = 2 * q := by ring
          _ = q * k * m := hm
          _ = q * (k * m) := by ring
      exact Nat.mul_left_cancel hq.pos hq2
    rcases (show Nat.Prime 2 by norm_num).eq_one_or_self_of_dvd k hk2 with hk1 | hk1
    · rw [hk1]
      right; right; left; ring
    · rw [hk1]
      right; right; right; ring
  · -- q ∣ m: m = q·k и 2q = d·(q·k) ⟹ d | 2, значит d ∈ {1, 2}
    obtain ⟨k, hk⟩ := hqm
    rw [hk] at hm
    have h2 : 2 = d * k := by
      have hm3 : q * 2 = q * (d * k) := by
        calc q * 2 = 2 * q := by ring
          _ = d * (q * k) := hm
          _ = d * k * q := by ring
          _ = q * (d * k) := by ring
      exact Nat.mul_left_cancel hq.pos hm3
    have hd2 : d ∣ 2 := ⟨k, h2⟩
    rcases (show Nat.Prime 2 by norm_num).eq_one_or_self_of_dvd d hd2 with h1 | h1
    · rw [h1]
      left; rfl
    · rw [h1]
      right; left; rfl

-- ============================================================
-- §1 (пункт 76). КРИТЕРИЙ ЭЙЛЕРА И «HALF-PERIOD ⟺ ⟨b⟩ = QR»
-- ============================================================

/-- **Критерий Эйлера (главная лемма, пункт 76).** Для нечётного простого p и
b ≢ 0 (mod p): b^{(p−1)/2} = 1 ⟺ (b/p) = 1.
Цепочка: b^{(p−1)/2} = 1 ⟺ b^{p/2} = 1 [half_eq_div_two]
⟺ IsSquare b [ZMod.euler_criterion] ⟺ (b/p) = 1 [legendreSym.eq_one_iff]. -/
theorem half_period_iff_quadratic (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) {b : ℤ}
    (hb : (b : ZMod p) ≠ 0) :
    (b : ZMod p) ^ ((p - 1) / 2) = 1 ↔ legendreSym p b = 1 := by
  rw [half_eq_div_two p hp2]
  exact (ZMod.euler_criterion (p := p) hb).symm.trans
    (legendreSym.eq_one_iff (p := p) hb).symm

/-- Натуральная версия главной леммы (база b : ℕ, как в проекте). -/
theorem half_period_iff_quadratic_nat (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) {b : ℕ}
    (hb : (b : ZMod p) ≠ 0) :
    (b : ZMod p) ^ ((p - 1) / 2) = 1 ↔ legendreSym p (b : ℤ) = 1 := by
  have hb' : ((b : ℤ) : ZMod p) ≠ 0 := by simpa using hb
  have h := half_period_iff_quadratic p hp2 (b := (b : ℤ)) hb'
  simpa using h

/-- Дополнение (невычеты): b^{(p−1)/2} = −1 ⟺ (b/p) = −1. -/
theorem pow_half_eq_neg_one_iff_quadratic (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) {b : ℤ}
    (hb : (b : ZMod p) ≠ 0) :
    (b : ZMod p) ^ ((p - 1) / 2) = -1 ↔ legendreSym p b = -1 := by
  have hneg1 : (-1 : ZMod p) ≠ 1 := neg_one_ne_one_zmod p hp2
  have hhalf := half_eq_div_two p hp2
  have hdich : (b : ZMod p) ^ (p / 2) = 1 ∨ (b : ZMod p) ^ (p / 2) = -1 :=
    ZMod.pow_div_two_eq_neg_one_or_one (p := p) hb
  constructor
  · intro h
    rcases legendreSym.eq_one_or_neg_one (p := p) (a := b) hb with h1 | hm1
    · have h0 : (b : ZMod p) ^ ((p - 1) / 2) = 1 :=
        (half_period_iff_quadratic p hp2 hb).mpr h1
      rw [h] at h0
      exact absurd h0 hneg1
    · exact hm1
  · intro hm1
    rcases hdich with h1 | hm
    · have h0 : legendreSym p b = 1 :=
        (half_period_iff_quadratic p hp2 hb).mp (by rwa [hhalf])
      rw [h0] at hm1
      norm_num at hm1
    · rwa [hhalf]

/-- **Следствие (пункт 76).** ord_p(b) ∣ (p−1)/2 ⟺ (b/p) = 1:
порядок делит полупериод ровно для квадратичных вычетов. -/
theorem orderOf_dvd_half_iff_quadratic (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) {b : ℤ}
    (hb : (b : ZMod p) ≠ 0) :
    orderOf (b : ZMod p) ∣ (p - 1) / 2 ↔ legendreSym p b = 1 := by
  rw [orderOf_dvd_iff_pow_eq_one]
  exact half_period_iff_quadratic p hp2 hb

/-- **Следствие (пункт 76).** b ∈ QR ⟺ ord_p(b) ∣ (p−1)/2. -/
theorem isSquare_iff_orderOf_dvd_half (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) {b : ℤ}
    (hb : (b : ZMod p) ≠ 0) :
    IsSquare (b : ZMod p) ↔ orderOf (b : ZMod p) ∣ (p - 1) / 2 := by
  rw [orderOf_dvd_iff_pow_eq_one, half_eq_div_two p hp2]
  exact ZMod.euler_criterion (p := p) hb

/-- **«Half-period ⟺ ⟨b⟩ = QR» (пункт 76).** ord_p(b) = (p−1)/2 (период 1/p
имеет половинную длину, k = 2) ⟺ b — квадратичный вычет И (p−1)/2 ∣ ord_p(b).
Первое условие: ⟨b⟩ ⊆ QR (степени квадрата — квадраты); второе:
|⟨b⟩| ≥ (p−1)/2 = |QR|; вместе — равенство подгрупп ⟨b⟩ = QR. -/
theorem orderOf_eq_half_iff_generates_qr (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) {b : ℤ}
    (hb : (b : ZMod p) ≠ 0) :
    orderOf (b : ZMod p) = (p - 1) / 2 ↔
      IsSquare (b : ZMod p) ∧ (p - 1) / 2 ∣ orderOf (b : ZMod p) := by
  constructor
  · intro hord
    refine ⟨?_, ?_⟩
    · exact (isSquare_iff_orderOf_dvd_half p hp2 hb).mpr (by rw [hord])
    · rw [hord]
  · rintro ⟨hsq, hdiv⟩
    have hdvd : orderOf (b : ZMod p) ∣ (p - 1) / 2 :=
      (isSquare_iff_orderOf_dvd_half p hp2 hb).mp hsq
    have hpos : 0 < (p - 1) / 2 := by
      have h2 := (Fact.out : p.Prime).two_le
      omega
    have hordpos : 0 < orderOf (b : ZMod p) := Nat.pos_of_dvd_of_pos hdvd hpos
    exact le_antisymm (Nat.le_of_dvd hpos hdvd) (Nat.le_of_dvd hordpos hdiv)

-- ============================================================
-- §2 (пункт 77). SAFE PRIMES p = 2q+1: ord_p(b) ∈ {1, 2, q, 2q}
-- ============================================================

/-- **Лемма о возможных порядках (пункт 77).** p = 2q+1 (q простое), b ≠ 0:
ord_p(b) ∣ p−1 = 2q (Лагранж/Ферма: ZMod.orderOf_dvd_card_sub_one), а
делители 2q суть 1, 2, q, 2q (eq_one_or_eq_two_or_eq_prime_or_eq_two_mul_prime). -/
theorem orderOf_mem_of_safe_prime {p q : ℕ} [Fact p.Prime] (hq : q.Prime)
    (hpq : p = 2 * q + 1) (b : ZMod p) (hb : b ≠ 0) :
    orderOf b = 1 ∨ orderOf b = 2 ∨ orderOf b = q ∨ orderOf b = 2 * q := by
  have hpq1 : p - 1 = 2 * q := by omega
  have hdvd : orderOf b ∣ 2 * q := by
    have h := ZMod.orderOf_dvd_card_sub_one (p := p) hb
    rwa [hpq1] at h
  exact eq_one_or_eq_two_or_eq_prime_or_eq_two_mul_prime hq hdvd

/-- **Пункт 77 (half-ветка).** Safe prime p = 2q+1, b ∈ QR (b ≠ 0), b ≠ 1:
ord_p(b) = q, т.е. k = 2 (полупериод). -/
theorem orderOf_eq_q_of_safe_prime_of_legendreSym_one {p q : ℕ} [Fact p.Prime]
    (hq : q.Prime) (hpq : p = 2 * q + 1) {b : ℕ} (hb : (b : ZMod p) ≠ 0)
    (hb1 : (b : ZMod p) ≠ 1) (hχ : legendreSym p (b : ℤ) = 1) :
    orderOf (b : ZMod p) = q := by
  have hq2 : 2 ≤ q := hq.two_le
  have hp2 : p ≠ 2 := by omega
  have hhalf : (p - 1) / 2 = q := by omega
  have hb' : ((b : ℤ) : ZMod p) ≠ 0 := by simpa using hb
  have hdvd : orderOf (b : ZMod p) ∣ q := by
    have h := (orderOf_dvd_half_iff_quadratic p hp2 hb').mpr hχ
    rw [hhalf] at h
    simpa using h
  rcases hq.eq_one_or_self_of_dvd (orderOf (b : ZMod p)) hdvd with h | h
  · exact absurd (orderOf_eq_one_iff.mp h) hb1
  · exact h

/-- **Пункт 77 (full-ветка).** Safe prime p = 2q+1, b ∉ QR, b ≠ −1:
ord_p(b) = 2q, т.е. k = 1 (полный период). -/
theorem orderOf_eq_two_mul_of_safe_prime_of_legendreSym_neg_one {p q : ℕ} [Fact p.Prime]
    (hq : q.Prime) (hpq : p = 2 * q + 1) {b : ℕ} (hb : (b : ZMod p) ≠ 0)
    (hb1 : (b : ZMod p) ≠ -1) (hχ : legendreSym p (b : ℤ) = -1) :
    orderOf (b : ZMod p) = 2 * q := by
  have hq2 : 2 ≤ q := hq.two_le
  have hp2 : p ≠ 2 := by omega
  have hhalf : (p - 1) / 2 = q := by omega
  have hnotdvd : ¬ orderOf (b : ZMod p) ∣ q := by
    intro hd
    have hbq : (b : ZMod p) ^ q = 1 := orderOf_dvd_iff_pow_eq_one.mp hd
    have hχ1 : legendreSym p (b : ℤ) = 1 := by
      rw [← half_period_iff_quadratic_nat p hp2 hb, hhalf]
      exact hbq
    rw [hχ] at hχ1
    norm_num at hχ1
  rcases orderOf_mem_of_safe_prime (p := p) (q := q) hq hpq (b := (b : ZMod p)) hb with
    h | h | h | h
  · rw [h] at hnotdvd
    exact absurd (one_dvd q) hnotdvd
  · -- ord = 2: b² = 1 ⟹ b = 1 (тогда ord = 1) или b = −1 (исключено гипотезой)
    have hb2 : (b : ZMod p) ^ 2 = 1 := by
      rw [← h]
      exact pow_orderOf_eq_one (x := (b : ZMod p))
    rcases sq_eq_one_iff.mp hb2 with hb_one | hb_neg
    · rw [hb_one, orderOf_one] at h
      norm_num at h
    · exact absurd hb_neg hb1
  · rw [h] at hnotdvd
    exact absurd (dvd_refl q) hnotdvd
  · exact h

/-- **Пункт 77, полная характеризация (q-ветка).** ord_p(b) = q ⟺
(b/p) = 1 и b ≠ 1. -/
theorem orderOf_eq_q_iff_of_safe_prime {p q : ℕ} [Fact p.Prime] (hq : q.Prime)
    (hpq : p = 2 * q + 1) {b : ℕ} (hb : (b : ZMod p) ≠ 0) :
    orderOf (b : ZMod p) = q ↔ legendreSym p (b : ℤ) = 1 ∧ (b : ZMod p) ≠ 1 := by
  have hq2 : 2 ≤ q := hq.two_le
  have hp2 : p ≠ 2 := by omega
  have hhalf : (p - 1) / 2 = q := by omega
  have hb' : ((b : ℤ) : ZMod p) ≠ 0 := by simpa using hb
  constructor
  · intro hord
    have hbq : (b : ZMod p) ^ q = 1 := by
      rw [← hord]
      exact pow_orderOf_eq_one (x := (b : ZMod p))
    refine ⟨?_, ?_⟩
    · rw [← half_period_iff_quadratic_nat p hp2 hb, hhalf]
      exact hbq
    · intro hb1
      rw [hb1, orderOf_one] at hord
      exact hq.ne_one hord.symm
  · rintro ⟨hχ, hb1⟩
    exact orderOf_eq_q_of_safe_prime_of_legendreSym_one hq hpq hb hb1 hχ

/-- **Пункт 77, полная характеризация (2q-ветка).** ord_p(b) = 2q ⟺
(b/p) = −1 и b ≠ −1. -/
theorem orderOf_eq_two_mul_iff_of_safe_prime {p q : ℕ} [Fact p.Prime] (hq : q.Prime)
    (hpq : p = 2 * q + 1) {b : ℕ} (hb : (b : ZMod p) ≠ 0) :
    orderOf (b : ZMod p) = 2 * q ↔ legendreSym p (b : ℤ) = -1 ∧ (b : ZMod p) ≠ -1 := by
  have hq2 : 2 ≤ q := hq.two_le
  have hp2 : p ≠ 2 := by omega
  have hhalf : (p - 1) / 2 = q := by omega
  have hb' : ((b : ℤ) : ZMod p) ≠ 0 := by simpa using hb
  constructor
  · intro hord
    have hnotdvd : ¬ orderOf (b : ZMod p) ∣ q := by
      intro hd
      have hle : orderOf (b : ZMod p) ≤ q := Nat.le_of_dvd hq.pos hd
      omega
    refine ⟨?_, ?_⟩
    · rcases legendreSym.eq_one_or_neg_one (p := p) (a := (b : ℤ)) hb' with h1 | hm1
      · have hdvd : orderOf (b : ZMod p) ∣ q := by
          have h := (orderOf_dvd_half_iff_quadratic p hp2 hb').mpr h1
          rw [hhalf] at h
          simpa using h
        exact absurd hdvd hnotdvd
      · exact hm1
    · intro hbm1
      have h2 : orderOf (b : ZMod p) = orderOf (-1 : ZMod p) := by
        rw [hbm1]
      rw [orderOf_neg_one_eq_two p hp2] at h2
      omega
  · rintro ⟨hχ, hbm1⟩
    exact orderOf_eq_two_mul_of_safe_prime_of_legendreSym_neg_one hq hpq hb hbm1 hχ

-- ============================================================
-- §3 (пункт 75). КОНТРПРИМЕР: (b/p) = ±1 НЕ равнозначно «k = 2»
-- ============================================================

/-- Reptend index: k = (p−1)/ord_p(b) — число орбит ⟨b⟩ в (Z/p)*;
k = 1 ⟺ полный период (b первообразный), k = 2 ⟺ полупериод (2nd reptend). -/
noncomputable def reptendIndex (p : ℕ) (b : ZMod p) : ℕ := (p - 1) / orderOf b

instance instPrime37 : Fact (Nat.Prime 37) := ⟨by norm_num⟩

/-- (10/37) = 1: 10 — квадрат mod 37 (10 = 11² mod 37, 121 = 3·37 + 10).
Честный пересчёт ТЗ: ожидалось (10/37) = −1, фактически +1. -/
theorem counterexample_37_legendre : legendreSym 37 (10 : ℤ) = 1 := by
  have hsq : IsSquare (10 : ZMod 37) :=
    (isSquare_iff_exists_sq (10 : ZMod 37)).mpr ⟨11, by decide⟩
  have hsq' : IsSquare (((10 : ℤ) : ZMod 37)) := by simpa using hsq
  exact (legendreSym.eq_one_iff (p := 37) (a := 10) (by decide)).mpr hsq'

/-- Критерий Эйлера на p = 37: 10^18 = 1 (10 — QR; h = 36/2 = 18). -/
theorem counterexample_37_pow_half : (10 : ZMod 37) ^ 18 = 1 :=
  (half_period_iff_quadratic_nat 37 (by norm_num) (b := 10) (by decide)).mpr
    counterexample_37_legendre

/-- ord_37(10) = 3: 10³ = 1000 = 27·37 + 1 ≡ 1, а 10 ≠ 1 (3 простое). -/
theorem counterexample_37_order : orderOf (10 : ZMod 37) = 3 :=
  orderOf_eq_prime_of_pow 37 10 3 (by norm_num) (by decide) (by decide)

/-- k = (37−1)/3 = 12: 10 НЕ порождает QR (⟨10⟩ порядка 3), хотя 10 ∈ QR. -/
theorem counterexample_37_index : reptendIndex 37 (10 : ZMod 37) = 12 := by
  unfold reptendIndex
  rw [counterexample_37_order]

/-- ord_37(10) ≠ (37−1)/2: p = 37 НЕ полупериодное для базы 10. -/
theorem counterexample_37_not_half : orderOf (10 : ZMod 37) ≠ (37 - 1) / 2 := by
  rw [counterexample_37_order]
  norm_num

/-- **Урок §75.** (10/37) = 1 (10 — квадратичный вычет), но k = 12 ≠ 2:
знак (b/p) говорит лишь о принадлежности QR, а не о размере подгруппы ⟨b⟩;
для k = 2 нужно ровно ord_p(b) = (p−1)/2 (⟨b⟩ = QR). -/
theorem counterexample_qr_not_half :
    legendreSym 37 (10 : ℤ) = 1 ∧ reptendIndex 37 (10 : ZMod 37) ≠ 2 :=
  ⟨counterexample_37_legendre, by rw [counterexample_37_index]; norm_num⟩

-- ============================================================
-- §4. ВИТРИНЫ SAFE PRIMES (base 10): ордера и индексы k
-- ============================================================

instance instPrime7 : Fact (Nat.Prime 7) := ⟨by norm_num⟩
instance instPrime23 : Fact (Nat.Prime 23) := ⟨by norm_num⟩
instance instPrime47 : Fact (Nat.Prime 47) := ⟨by norm_num⟩
instance instPrime59 : Fact (Nat.Prime 59) := ⟨by norm_num⟩
instance instPrime83 : Fact (Nat.Prime 83) := ⟨by norm_num⟩
instance instPrime107 : Fact (Nat.Prime 107) := ⟨by norm_num⟩
instance instPrime227 : Fact (Nat.Prime 227) := ⟨by norm_num⟩

-- --- p = 7 (q = 3): full, ord = 6 = 2q, k = 1, (10/7) = −1 ---

/-- Витрина p = 7: (10/7) = −1 (10 ≡ 3 — невычет mod 7). -/
theorem witness_7_legendre : legendreSym 7 (10 : ℤ) = -1 := by norm_num

/-- Витрина p = 7: ord_7(10) = 6 = 2q — полный период (k = 1 = full).
Применение §2: (10/7) = −1 и 10 ≢ −1 (mod 7). -/
theorem witness_7_order : orderOf (10 : ZMod 7) = 6 :=
  orderOf_eq_two_mul_of_safe_prime_of_legendreSym_neg_one (p := 7) (q := 3)
    (by norm_num) (by norm_num) (b := 10) (by decide) (by decide) witness_7_legendre

/-- Витрина p = 7: k = (7−1)/6 = 1. -/
theorem witness_7_index : reptendIndex 7 (10 : ZMod 7) = 1 := by
  unfold reptendIndex
  rw [witness_7_order]

/-- Витрина p = 7: полный период ⟹ b^((p−1)/2) = −1
(10³ = 1000 = 142·7 + 6 ≡ −1 mod 7). -/
theorem witness_7_pow_half : (10 : ZMod 7) ^ 3 = -1 := by decide

/-- Витрина §75-a: (10/7) = −1, но k = 1 ≠ 2 — «(b/p) = −1» не даёт 2nd
(полупериод при невычете невозможен: b^((p−1)/2) = −1 ≠ 1). -/
theorem witness_7_neg_not_half :
    legendreSym 7 (10 : ℤ) = -1 ∧ reptendIndex 7 (10 : ZMod 7) ≠ 2 :=
  ⟨witness_7_legendre, by rw [witness_7_index]; norm_num⟩

-- --- p = 23 (q = 11): full, ord = 22 = 2q, k = 1, (10/23) = −1 ---

/-- Витрина p = 23: (10/23) = −1 (10 — невычет: критерий Эйлера 10¹¹ = −1). -/
theorem witness_23_legendre : legendreSym 23 (10 : ℤ) = -1 := by norm_num

/-- Витрина p = 23: ord_23(10) = 22 = 2q — full (k = 1). -/
theorem witness_23_order : orderOf (10 : ZMod 23) = 22 :=
  orderOf_eq_two_mul_of_safe_prime_of_legendreSym_neg_one (p := 23) (q := 11)
    (by norm_num) (by norm_num) (b := 10) (by decide) (by decide) witness_23_legendre

/-- Витрина p = 23: k = (23−1)/22 = 1. -/
theorem witness_23_index : reptendIndex 23 (10 : ZMod 23) = 1 := by
  unfold reptendIndex
  rw [witness_23_order]

-- --- p = 47 (q = 23): full, ord = 46 = 2q, k = 1 ---

/-- Витрина p = 47: (10/47) = −1. -/
theorem witness_47_legendre : legendreSym 47 (10 : ℤ) = -1 := by norm_num

/-- Витрина p = 47: ord_47(10) = 46 = 2q — full (k = 1). -/
theorem witness_47_order : orderOf (10 : ZMod 47) = 46 :=
  orderOf_eq_two_mul_of_safe_prime_of_legendreSym_neg_one (p := 47) (q := 23)
    (by norm_num) (by norm_num) (b := 10) (by decide) (by decide) witness_47_legendre

/-- Витрина p = 47: k = (47−1)/46 = 1. -/
theorem witness_47_index : reptendIndex 47 (10 : ZMod 47) = 1 := by
  unfold reptendIndex
  rw [witness_47_order]

-- --- p = 59 (q = 29): full, ord = 58 = 2q, k = 1 ---

/-- Витрина p = 59: (10/59) = −1. -/
theorem witness_59_legendre : legendreSym 59 (10 : ℤ) = -1 := by norm_num

/-- Витрина p = 59: ord_59(10) = 58 = 2q — full (k = 1). -/
theorem witness_59_order : orderOf (10 : ZMod 59) = 58 :=
  orderOf_eq_two_mul_of_safe_prime_of_legendreSym_neg_one (p := 59) (q := 29)
    (by norm_num) (by norm_num) (b := 10) (by decide) (by decide) witness_59_legendre

/-- Витрина p = 59: k = (59−1)/58 = 1. -/
theorem witness_59_index : reptendIndex 59 (10 : ZMod 59) = 1 := by
  unfold reptendIndex
  rw [witness_59_order]

-- --- p = 83 (q = 41): half (k = 2), ord = 41 = q, (10/83) = +1 ---

/-- Витрина p = 83: (10/83) = 1 (10 = 33² mod 83: 1089 = 13·83 + 10). -/
theorem witness_83_legendre : legendreSym 83 (10 : ℤ) = 1 := by norm_num

/-- Витрина p = 83: ord_83(10) = 41 = q — полупериод (k = 2). -/
theorem witness_83_order : orderOf (10 : ZMod 83) = 41 :=
  orderOf_eq_q_of_safe_prime_of_legendreSym_one (p := 83) (q := 41)
    (by norm_num) (by norm_num) (b := 10) (by decide) (by decide) witness_83_legendre

/-- Витрина p = 83: k = (83−1)/41 = 2. -/
theorem witness_83_index : reptendIndex 83 (10 : ZMod 83) = 2 := by
  unfold reptendIndex
  rw [witness_83_order]

/-- Витрина p = 83: 10^41 = 1 (half-ветка критерия Эйлера). -/
theorem witness_83_pow_half : (10 : ZMod 83) ^ 41 = 1 := by
  rw [← witness_83_order]
  exact pow_orderOf_eq_one (x := (10 : ZMod 83))

-- --- p = 107 (q = 53): half (k = 2), ord = 53 = q, (10/107) = +1 ---

/-- Витрина p = 107: (10/107) = 1 (10 = 44² mod 107: 1936 = 18·107 + 10). -/
theorem witness_107_legendre : legendreSym 107 (10 : ℤ) = 1 := by norm_num

/-- Витрина p = 107: ord_107(10) = 53 = q — полупериод (k = 2). -/
theorem witness_107_order : orderOf (10 : ZMod 107) = 53 :=
  orderOf_eq_q_of_safe_prime_of_legendreSym_one (p := 107) (q := 53)
    (by norm_num) (by norm_num) (b := 10) (by decide) (by decide) witness_107_legendre

/-- Витрина p = 107: k = (107−1)/53 = 2. -/
theorem witness_107_index : reptendIndex 107 (10 : ZMod 107) = 2 := by
  unfold reptendIndex
  rw [witness_107_order]

/-- Витрина p = 107: 10^53 = 1. -/
theorem witness_107_pow_half : (10 : ZMod 107) ^ 53 = 1 := by
  rw [← witness_107_order]
  exact pow_orderOf_eq_one (x := (10 : ZMod 107))

-- --- p = 227 (q = 113): half (k = 2), ord = 113 = q, (10/227) = +1 ---

/-- Витрина p = 227: (10/227) = 1 (10 = 64² mod 227: 4096 = 18·227 + 10). -/
theorem witness_227_legendre : legendreSym 227 (10 : ℤ) = 1 := by norm_num

/-- Витрина p = 227: ord_227(10) = 113 = q — полупериод (k = 2). -/
theorem witness_227_order : orderOf (10 : ZMod 227) = 113 :=
  orderOf_eq_q_of_safe_prime_of_legendreSym_one (p := 227) (q := 113)
    (by norm_num) (by norm_num) (b := 10) (by decide) (by decide) witness_227_legendre

/-- Витрина p = 227: k = (227−1)/113 = 2. -/
theorem witness_227_index : reptendIndex 227 (10 : ZMod 227) = 2 := by
  unfold reptendIndex
  rw [witness_227_order]

/-- Витрина p = 227: 10^113 = 1. -/
theorem witness_227_pow_half : (10 : ZMod 227) ^ 113 = 1 := by
  rw [← witness_227_order]
  exact pow_orderOf_eq_one (x := (10 : ZMod 227))

-- ============================================================
-- §5. СВОДКА-ВИТРИНА: safe primes 7..227, база 10 — согласованность
-- ордера, индекса k и символа Лежандра (данные плана подтверждены).
-- ============================================================

/-- Витрина-сводка: ord_7(10) = 6 ∧ (10/7) = −1 ∧ k = 1. -/
theorem summary_7 : orderOf (10 : ZMod 7) = 6 ∧ legendreSym 7 (10 : ℤ) = -1 ∧
    reptendIndex 7 (10 : ZMod 7) = 1 :=
  ⟨witness_7_order, witness_7_legendre, witness_7_index⟩

/-- Витрина-сводка: ord_83(10) = 41 ∧ (10/83) = 1 ∧ k = 2. -/
theorem summary_83 : orderOf (10 : ZMod 83) = 41 ∧ legendreSym 83 (10 : ℤ) = 1 ∧
    reptendIndex 83 (10 : ZMod 83) = 2 :=
  ⟨witness_83_order, witness_83_legendre, witness_83_index⟩

/-- Витрина-сводка: ord_227(10) = 113 ∧ (10/227) = 1 ∧ k = 2. -/
theorem summary_227 : orderOf (10 : ZMod 227) = 113 ∧ legendreSym 227 (10 : ℤ) = 1 ∧
    reptendIndex 227 (10 : ZMod 227) = 2 :=
  ⟨witness_227_order, witness_227_legendre, witness_227_index⟩

/-- Сводка-применение §2 на p = 83, b = 10: по лемме о порядках
ord_83(10) ∈ {1, 2, 41, 82} (полный перебор вариантов Лагранжа). -/
theorem summary_83_mem :
    orderOf (10 : ZMod 83) = 1 ∨ orderOf (10 : ZMod 83) = 2 ∨
      orderOf (10 : ZMod 83) = 41 ∨ orderOf (10 : ZMod 83) = 82 :=
  orderOf_mem_of_safe_prime (p := 83) (q := 41) (by norm_num) (by norm_num)
    (10 : ZMod 83) (by decide)

end HalfPeriod
