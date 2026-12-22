/-
  pairs_criterion.lean — КРИТЕРИЙ СТЫКОВОЧНЫХ ПАР (LEANIFY план §82, агент A8).

  ПОСТАНОВКА (theorems.md §VII; отчёт ath/research/orbit_pairs_deep.md).
  Стыковочная пара для базы b: простые P и Q = 2P−1, причём P — full reptend
  (ord_P(b) = P−1) и Q — 2-й рептенд с тем же периодом (ord_Q(b) = P−1).
  Критерий (Ч):  P·Q ∣ b^((P−1)/2) + 1.

  ЧТО СДЕЛАНО ЗДЕСЬ:
  §1  ZMod ↔ Nat мостик для КОНКРЕТНЫХ вычислений (norm_num): степень в ZMod M
      сводится к Nat-сравнению  a^e % M = r % M  (ZMod.natCast_eq_natCast_iff');
  §2  УСИЛЕНИЕ обратного направления критерия: бесконечное условие
      «нет −1 на полпути»  ∀ t < m: b^t ≠ −1  (из zsigmondy_lean §8) сведено
      к КОНЕЧНОМУ набору тестов по простым делителям m:
      ∀ q простое, q ∣ m: b^(m/q) ≠ −1.  Это точная характеристика:
      (нет полушагов) ⟺ (нет полушагов в точках m/q).
  §3  Полная эквивалентность для пары (P, Q = 2P−1) в минимальной форме:
      IsSGPair P Q b  ⟺  P·Q ∣ b^((P−1)/2)+1  ∧  тесты по простым q | (P−1)/2
      по обоим модулям P и Q.
  §4  Показано, что НАИВНАЯ форма эквивалентности (без «нет полушагов»)
      ЛОЖНА: контрпример (7, 13), b = 12 (91 | 12^3+1, но ord_13(12) = 2).

  Все доказательства — 0 sorry / axiom / native_decide; опция
  `exponentiation.threshold` поднята, чтобы norm_num считал a^e mod M при e ~ 10^3.

  СОПУТСТВУЮЩИЕ витрины — §5–§8 (пары (7,13), (727,1453) и первые пары отчёта).
-/
import Mathlib.NumberTheory.Fermat
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic
import zsigmondy_lean

set_option exponentiation.threshold 8000
set_option linter.style.haveILetI false

namespace PairsCriterion

-- ============================================================
-- §1. ZMod ↔ Nat: конкретные вычисления степеней и равенств
-- ============================================================

/-- a^e ≡ r (mod M) в Nat ⟹ равенство в ZMod M (r < M). -/
lemma zmod_pow_eq_of_mod {M a e r : ℕ} (h : a ^ e % M = r) (hr : r < M) :
    (a : ZMod M) ^ e = (r : ZMod M) := by
  rw [← Nat.cast_pow, ZMod.natCast_eq_natCast_iff', h, Nat.mod_eq_of_lt hr]

/-- a^e ≡ r (mod M), r ≠ 1 ⟹ a^e ≠ 1 в ZMod M (1 < M). -/
lemma zmod_pow_ne_one_of_mod {M a e r : ℕ} (hM : 1 < M) (hr : r ≠ 1)
    (h : a ^ e % M = r) : (a : ZMod M) ^ e ≠ (1 : ZMod M) := by
  intro h1
  rw [show (1 : ZMod M) = ((1 : ℕ) : ZMod M) by norm_num, ← Nat.cast_pow,
    ZMod.natCast_eq_natCast_iff'] at h1
  rw [h, Nat.mod_eq_of_lt hM] at h1
  exact hr h1

/-- (r : ZMod M) ≠ 1 при r ≠ 1, r < M, 1 < M. -/
lemma zmod_natCast_ne_one {M r : ℕ} (hM : 1 < M) (hr : r ≠ 1) (hrM : r < M) :
    (r : ZMod M) ≠ (1 : ZMod M) := by
  intro h
  rw [show (1 : ZMod M) = ((1 : ℕ) : ZMod M) by norm_num, ZMod.natCast_eq_natCast_iff',
    Nat.mod_eq_of_lt hrM, Nat.mod_eq_of_lt hM] at h
  exact hr h

-- ============================================================
-- §2. УСИЛЕНИЕ: «нет −1 на полпути» ⟺ тесты в точках m/q (q | m простое).
--
-- Пусть p простое, p ≠ 2, b^m ≡ −1 (mod p). Тогда:
--   (∀ t < m: b^t ≠ −1)  ⟺  (∀ q простое, q | m: b^(m/q) ≠ −1).
-- (⟹) тривиально: m/q < m. (⟸) — контрпозиция через форму порядка
-- pow_neg_one_order_form (zsigmondy_lean §8): ord = 2m/k, k нечётно, k | m;
-- если тест b^(m/q) нарушен при простом q | k, то b^(m/q) = (b^(d/2))^(k/q) = −1;
-- если k = 1, то ord = 2m и меньшего t < m с b^t = −1 нет.
-- ============================================================

theorem no_half_iff_prime_tests {p b m : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (hbm : (b : ZMod p) ^ m = -1) :
    (∀ t : ℕ, t < m → (b : ZMod p) ^ t ≠ -1) ↔
      (∀ q : ℕ, q.Prime → q ∣ m → (b : ZMod p) ^ (m / q) ≠ -1) := by
  have hne : (-1 : ZMod p) ≠ 1 := ZsigLean.neg_one_ne_one (p := p) hp
  have hm : 0 < m := by
    by_contra h
    have hmz : m = 0 := by omega
    have h1 : (b : ZMod p) ^ m = 1 := by rw [hmz]; simp
    exact hne (hbm.symm.trans h1)
  constructor
  · intro hA q hq hqm
    exact hA (m / q) (Nat.div_lt_self hm hq.one_lt)
  · intro hB
    by_contra hA
    push Not at hA
    obtain ⟨t, ht, hbt⟩ := hA
    obtain ⟨k, hkm, hkodd, hdk⟩ :=
      ZsigLean.pow_neg_one_order_form (p := p) (b := b) (m := m) hp hbm
    by_cases hk1 : k = 1
    · have hd : orderOf (b : ZMod p) = 2 * m := by
        rw [hk1, mul_one] at hdk
        exact hdk
      exact (ZsigLean.pow_neg_one_full_order_iff_generic (p := p) (b := b) (m := m)
        hp hbm).mp hd t ht hbt
    · have hk2 : 1 < k := by
        rcases hkm with ⟨c, hc⟩
        have hk0 : k ≠ 0 := by
          rintro rfl
          simp at hc
          omega
        omega
      obtain ⟨q, hq, hqk⟩ := Nat.exists_prime_and_dvd (show k ≠ 1 from by omega)
      obtain ⟨s, hs⟩ := hqk
      have hnot2k : ¬ 2 ∣ k := by
        intro h2k
        rcases h2k with ⟨j, hj⟩
        rcases hkodd with ⟨c, hc⟩
        omega
      have hsnot2 : ¬ 2 ∣ s := by
        intro h2s
        rcases h2s with ⟨i, hi⟩
        exact hnot2k ⟨q * i, by rw [hs, hi]; ring⟩
      have hsodd : Odd s := ZsigLean.odd_of_not_two_dvd hsnot2
      have h2d : 2 ∣ orderOf (b : ZMod p) := by
        have h2dk : 2 ∣ orderOf (b : ZMod p) * k := by
          rw [hdk]
          exact dvd_mul_right 2 m
        rcases (Nat.Prime.dvd_mul Nat.prime_two).mp h2dk with h | h
        · exact h
        · exact absurd h hnot2k
      rcases h2d with ⟨u, hu⟩
      have huk : u * k = m := by
        have hh : 2 * (u * k) = 2 * m := by
          calc
            2 * (u * k) = (2 * u) * k := by ring
            _ = orderOf (b : ZMod p) * k := by rw [← hu]
            _ = 2 * m := hdk
        exact Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 2) hh
      have hbu : (b : ZMod p) ^ u = -1 := by
        refine ZsigLean.eq_neg_one_of_sq_eq_one ?_ ?_
        · calc
            ((b : ZMod p) ^ u) ^ 2 = (b : ZMod p) ^ (2 * u) := by
              rw [← pow_mul, Nat.mul_comm]
            _ = (b : ZMod p) ^ orderOf (b : ZMod p) := by rw [hu]
            _ = 1 := pow_orderOf_eq_one _
        · intro hbu1
          have hdu : orderOf (b : ZMod p) ∣ u := orderOf_dvd_of_pow_eq_one hbu1
          have hu0 : u ≠ 0 := by
            rintro rfl
            rw [hu] at hdk
            omega
          rcases hdu with ⟨j, hj⟩
          rw [hu] at hj
          have hh : u * 1 = u * (2 * j) := by
            calc
              u * 1 = u := by simp
              _ = (2 * u) * j := hj
              _ = u * (2 * j) := by ring
          have h1 : 1 = 2 * j := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hu0) hh
          omega
      have hqm : q ∣ m := dvd_trans ⟨s, hs⟩ hkm
      have hmq : m / q = u * s := by
        have hm_eq : m = q * (u * s) := by
          calc
            m = u * k := huk.symm
            _ = u * (q * s) := by rw [hs]
            _ = q * (u * s) := by ring
        rw [hm_eq, Nat.mul_div_cancel_left (u * s) hq.pos]
      have hpow : (b : ZMod p) ^ (m / q) = -1 := by
        rw [hmq, pow_mul, hbu]
        exact Odd.neg_one_pow hsodd
      exact (hB q hq hqm) hpow

-- ============================================================
-- §3. Критерий пары: полная эквивалентность в минимальной форме
-- ============================================================

/-- (P-форма) ord_P(b) = P−1 ⟺ b^((P−1)/2) = −1 и НЕТ −1 в точках
((P−1)/2)/q для простых q | (P−1)/2 (конечный набор тестов вместо ∀ t < m). -/
theorem full_order_iff_half_neg_one_prime_tests {P b : ℕ} [Fact P.Prime] (hP : P ≠ 2) :
    orderOf (b : ZMod P) = P - 1 ↔
      (b : ZMod P) ^ ((P - 1) / 2) = -1 ∧
        (∀ q : ℕ, q.Prime → q ∣ (P - 1) / 2 →
          (b : ZMod P) ^ ((P - 1) / 2 / q) ≠ -1) := by
  rw [ZsigLean.full_order_iff_half_neg_one_no_smaller (P := P) (b := b) hP]
  constructor
  · rintro ⟨hb, hno⟩
    exact ⟨hb, (no_half_iff_prime_tests (p := P) (b := b) (m := (P - 1) / 2) hP hb).mp hno⟩
  · rintro ⟨hb, hq⟩
    exact ⟨hb, (no_half_iff_prime_tests (p := P) (b := b) (m := (P - 1) / 2) hP hb).mpr hq⟩

/-- §82: КРИТЕРИЙ ПАРЫ (ПОЛНАЯ ЭКВИВАЛЕНТНОСТЬ, усиление sophie_pair_criterion).
P, Q = 2P−1 простые, 3 ≤ P, T := P−1, m := (P−1)/2. Тогда
    IsSGPair P Q b  ⟺  P·Q ∣ b^m + 1
      ∧ (∀ q простое, q | m: b^(m/q) ≢ −1 (mod P))
      ∧ (∀ q простое, q | m: b^(m/q) ≢ −1 (mod Q)).
Направление ⟹ — sophie_pair_criterion (zsigmondy_lean §5); обратное требует
«нет полушагов» — здесь оно сведено к конечному набору тестов (§2). -/
theorem sg_pair_iff_criterion_prime_tests {P Q b : ℕ} (hP : P.Prime) (hQ : Q.Prime)
    (hQeq : Q = 2 * P - 1) (hPge : 3 ≤ P) :
    ZsigLean.IsSGPair P Q b ↔
      P * Q ∣ b ^ ((P - 1) / 2) + 1 ∧
        (∀ q : ℕ, q.Prime → q ∣ (P - 1) / 2 →
          (b : ZMod P) ^ ((P - 1) / 2 / q) ≠ -1) ∧
        (∀ q : ℕ, q.Prime → q ∣ (P - 1) / 2 →
          (b : ZMod Q) ^ ((P - 1) / 2 / q) ≠ -1) := by
  haveI : Fact P.Prime := ⟨hP⟩
  haveI : Fact Q.Prime := ⟨hQ⟩
  rw [ZsigLean.sophie_pair_iff_criterion_no_half hP hQ hQeq hPge]
  constructor
  · rintro ⟨hdvd, hnoP, hnoQ⟩
    have hnegP : (b : ZMod P) ^ ((P - 1) / 2) = -1 :=
      ZsigLean.zmod_neg_one_of_dvd_add (dvd_trans (dvd_mul_right P Q) hdvd)
    have hnegQ : (b : ZMod Q) ^ ((P - 1) / 2) = -1 :=
      ZsigLean.zmod_neg_one_of_dvd_add (dvd_trans (dvd_mul_left Q P) hdvd)
    exact ⟨hdvd,
      (no_half_iff_prime_tests (m := (P - 1) / 2) (by omega : P ≠ 2) hnegP).mp hnoP,
      (no_half_iff_prime_tests (m := (P - 1) / 2) (by omega : Q ≠ 2) hnegQ).mp hnoQ⟩
  · rintro ⟨hdvd, hqP, hqQ⟩
    have hnegP : (b : ZMod P) ^ ((P - 1) / 2) = -1 :=
      ZsigLean.zmod_neg_one_of_dvd_add (dvd_trans (dvd_mul_right P Q) hdvd)
    have hnegQ : (b : ZMod Q) ^ ((P - 1) / 2) = -1 :=
      ZsigLean.zmod_neg_one_of_dvd_add (dvd_trans (dvd_mul_left Q P) hdvd)
    exact ⟨hdvd,
      (no_half_iff_prime_tests (m := (P - 1) / 2) (by omega : P ≠ 2) hnegP).mpr hqP,
      (no_half_iff_prime_tests (m := (P - 1) / 2) (by omega : Q ≠ 2) hnegQ).mpr hqQ⟩

-- ============================================================
-- §4. Наивная форма эквивалентности (без «нет полушагов») ЛОЖНА
-- ============================================================

/-- Контрпример (7,13), b = 12: 91 | 12^3 + 1 (12^3 + 1 = 1729 = 7·13·19),
ord_7(12) = 6 (P-часть полна), НО ord_13(12) = 2 ≠ 6: IsSGPair ложен,
хотя критерий P·Q | b^((P−1)/2)+1 выполнен. (k_13 = (P−1)/ord = 3 — нечётный
делитель m = 3 в pow_neg_one_order_form: ровно «полушаг» b^1 = 12 = −1 mod 13.) -/
theorem counterexample_naive_converse_base12 :
    7 * 13 ∣ 12 ^ ((7 - 1) / 2) + 1 ∧ orderOf (12 : ZMod 7) = 6 ∧
      orderOf (12 : ZMod 13) = 2 ∧ ¬ ZsigLean.IsSGPair 7 13 12 := by
  have horder7 : orderOf ((12 : ℕ) : ZMod 7) = 6 := by
    apply orderOf_eq_of_pow_and_pow_div_prime (by norm_num : 0 < 6)
    · exact zmod_pow_eq_of_mod (M := 7) (a := 12) (e := 6) (r := 1) (by norm_num) (by norm_num)
    · intro q hq hqd
      have hqle : q ≤ 6 := Nat.le_of_dvd (by norm_num) hqd
      have hq2 : 2 ≤ q := hq.two_le
      have hne4 : q ≠ 4 := by rintro rfl; norm_num at hqd
      have hne5 : q ≠ 5 := by rintro rfl; norm_num at hqd
      have hne6 : q ≠ 6 := by rintro rfl; norm_num at hq
      have hcases : q = 2 ∨ q = 3 := by omega
      rcases hcases with rfl | rfl
      · exact zmod_pow_ne_one_of_mod (M := 7) (a := 12) (e := 6 / 2) (r := 6)
          (by norm_num) (by norm_num) (by norm_num)
      · exact zmod_pow_ne_one_of_mod (M := 7) (a := 12) (e := 6 / 3) (r := 4)
          (by norm_num) (by norm_num) (by norm_num)
  have horder13 : orderOf ((12 : ℕ) : ZMod 13) = 2 := by
    apply orderOf_eq_of_pow_and_pow_div_prime (by norm_num : 0 < 2)
    · exact zmod_pow_eq_of_mod (M := 13) (a := 12) (e := 2) (r := 1) (by norm_num) (by norm_num)
    · intro q hq hqd
      have hqle : q ≤ 2 := Nat.le_of_dvd (by norm_num) hqd
      have hq2 : 2 ≤ q := hq.two_le
      have hqeq : q = 2 := by omega
      rw [hqeq]
      exact zmod_pow_ne_one_of_mod (M := 13) (a := 12) (e := 2 / 2) (r := 12)
        (by norm_num) (by norm_num) (by norm_num)
  have hcrit : 7 * 13 ∣ 12 ^ ((7 - 1) / 2) + 1 := by norm_num
  have hnot : ¬ ZsigLean.IsSGPair 7 13 12 := by
    rintro ⟨_, _, _, _, hordQ⟩
    rw [horder13] at hordQ
    norm_num at hordQ
  exact ⟨hcrit, horder7, horder13, hnot⟩

/-- Наивная «полная эквивалентность» (PQ | b^m+1 ⟺ IsSGPair) ложна. -/
theorem naive_converse_false :
    ¬ (∀ P Q b : ℕ, P.Prime → Q.Prime → Q = 2 * P - 1 → 3 ≤ P →
        P * Q ∣ b ^ ((P - 1) / 2) + 1 → ZsigLean.IsSGPair P Q b) := by
  intro h
  have hcrit : 7 * 13 ∣ 12 ^ ((7 - 1) / 2) + 1 := by norm_num
  have hsg : ZsigLean.IsSGPair 7 13 12 :=
    h 7 13 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hcrit
  have h2 : ((12 : ℕ) : ZMod 13) ^ 2 = ((1 : ℕ) : ZMod 13) :=
    zmod_pow_eq_of_mod (M := 13) (a := 12) (e := 2) (r := 1) (by norm_num) (by norm_num)
  have hd : orderOf ((12 : ℕ) : ZMod 13) ∣ 2 := orderOf_dvd_of_pow_eq_one h2
  rcases hsg with ⟨_, _, _, _, hordQ⟩
  rw [hordQ] at hd
  norm_num at hd

-- ============================================================
-- §5. ВИТРИНА (7, 13), БАЗА 10: полная проверка (первая пара отчёта)
-- ============================================================

theorem prime_7 : Nat.Prime 7 := by norm_num

theorem prime_13 : Nat.Prime 13 := by norm_num

/-- ord_7(10) = 6: 10^6 ≡ 1, 10^3 ≡ 6 = −1, 10^2 ≡ 2 (mod 7). -/
theorem order_7_10 : orderOf (10 : ZMod 7) = 6 := by
  apply orderOf_eq_of_pow_and_pow_div_prime (by norm_num : 0 < 6)
  · exact zmod_pow_eq_of_mod (M := 7) (a := 10) (e := 6) (r := 1) (by norm_num) (by norm_num)
  · intro q hq hqd
    have hqle : q ≤ 6 := Nat.le_of_dvd (by norm_num) hqd
    have hq2 : 2 ≤ q := hq.two_le
    have hne4 : q ≠ 4 := by rintro rfl; norm_num at hqd
    have hne5 : q ≠ 5 := by rintro rfl; norm_num at hqd
    have hne6 : q ≠ 6 := by rintro rfl; norm_num at hq
    have hcases : q = 2 ∨ q = 3 := by omega
    rcases hcases with rfl | rfl
    · exact zmod_pow_ne_one_of_mod (M := 7) (a := 10) (e := 6 / 2) (r := 6)
        (by norm_num) (by norm_num) (by norm_num)
    · exact zmod_pow_ne_one_of_mod (M := 7) (a := 10) (e := 6 / 3) (r := 2)
        (by norm_num) (by norm_num) (by norm_num)

/-- ord_13(10) = 6: 10^6 ≡ 1, 10^3 ≡ 12 = −1, 10^2 ≡ 9 (mod 13). -/
theorem order_13_10 : orderOf (10 : ZMod 13) = 6 := by
  apply orderOf_eq_of_pow_and_pow_div_prime (by norm_num : 0 < 6)
  · exact zmod_pow_eq_of_mod (M := 13) (a := 10) (e := 6) (r := 1) (by norm_num) (by norm_num)
  · intro q hq hqd
    have hqle : q ≤ 6 := Nat.le_of_dvd (by norm_num) hqd
    have hq2 : 2 ≤ q := hq.two_le
    have hne4 : q ≠ 4 := by rintro rfl; norm_num at hqd
    have hne5 : q ≠ 5 := by rintro rfl; norm_num at hqd
    have hne6 : q ≠ 6 := by rintro rfl; norm_num at hq
    have hcases : q = 2 ∨ q = 3 := by omega
    rcases hcases with rfl | rfl
    · exact zmod_pow_ne_one_of_mod (M := 13) (a := 10) (e := 6 / 2) (r := 12)
        (by norm_num) (by norm_num) (by norm_num)
    · exact zmod_pow_ne_one_of_mod (M := 13) (a := 10) (e := 6 / 3) (r := 9)
        (by norm_num) (by norm_num) (by norm_num)

/-- (7, 13) — стыковочная пара базы 10: ord_7(10) = ord_13(10) = 6 = P−1. -/
theorem sg_pair_7_13_base10 : ZsigLean.IsSGPair 7 13 10 :=
  ⟨prime_7, prime_13, by norm_num, order_7_10, order_13_10⟩

/-- Критерий (Ч) для (7, 13): 7·13 = 91 ∣ 10^3 + 1 = 1001. -/
theorem criterion_7_13_base10 : 7 * 13 ∣ 10 ^ ((7 - 1) / 2) + 1 :=
  ((sg_pair_iff_criterion_prime_tests prime_7 prime_13 (by norm_num) (by norm_num)).mp
    sg_pair_7_13_base10).1

-- ============================================================
-- §6. (7, 13): СОВПАДЕНИЕ СДВИГОВ — shifts_13^{base10} = shifts_7^{base5}
--     (отчёт §5.1: [0,4,5,2,1,3], 5 = 10⁻¹ mod 7)
-- ============================================================

/-- Элементы орбиты 10 mod 13 по возрастанию: {1,3,4,9,10,12} (6 = ord_13(10)). -/
def orbit13 : Fin 6 → ℕ := ![1, 3, 4, 9, 10, 12]

/-- Элементы орбиты 5 mod 7 по возрастанию: {1,2,3,4,5,6} (6 = ord_7(5)). -/
def orbit7 : Fin 6 → ℕ := ![1, 2, 3, 4, 5, 6]

/-- Таблица сдвигов: позиция r-го по величине элемента орбиты, [0,4,5,2,1,3]. -/
def shiftsTable : Fin 6 → Fin 6 := ![0, 4, 5, 2, 1, 3]

/-- СОВПАДЕНИЕ СДВИГОВ: один и тот же массив сдвигов [0,4,5,2,1,3] описывает
орбиту 10 mod 13 (база 10) и орбиту 5 mod 7 (база 5 = 10⁻¹ mod 7):
r-й по величине элемент достигается на шаге shiftsTable r в обоих случаях. -/
theorem shifts_13_base10_eq_shifts_7_base5 :
    (∀ r : Fin 6, (10 : ZMod 13) ^ (shiftsTable r).val = (orbit13 r : ZMod 13)) ∧
      (∀ r : Fin 6, (5 : ZMod 7) ^ (shiftsTable r).val = (orbit7 r : ZMod 7)) := by
  constructor <;> decide

/-- 5 ≡ 10⁻¹ (mod 7): 10·5 = 50 ≡ 1. -/
theorem inv10_mod7 : (10 : ZMod 7) * 5 = 1 := by decide

/-- 5 — первообразный корень mod 7: ord_7(5) = 6 (сдвиги P-стороны). -/
theorem order_7_5 : orderOf (5 : ZMod 7) = 6 := by
  apply orderOf_eq_of_pow_and_pow_div_prime (by norm_num : 0 < 6)
  · exact zmod_pow_eq_of_mod (M := 7) (a := 5) (e := 6) (r := 1) (by norm_num) (by norm_num)
  · intro q hq hqd
    have hqle : q ≤ 6 := Nat.le_of_dvd (by norm_num) hqd
    have hq2 : 2 ≤ q := hq.two_le
    have hne4 : q ≠ 4 := by rintro rfl; norm_num at hqd
    have hne5 : q ≠ 5 := by rintro rfl; norm_num at hqd
    have hne6 : q ≠ 6 := by rintro rfl; norm_num at hq
    have hcases : q = 2 ∨ q = 3 := by omega
    rcases hcases with rfl | rfl
    · exact zmod_pow_ne_one_of_mod (M := 7) (a := 5) (e := 6 / 2) (r := 6)
        (by norm_num) (by norm_num) (by norm_num)
    · exact zmod_pow_ne_one_of_mod (M := 7) (a := 5) (e := 6 / 3) (r := 4)
        (by norm_num) (by norm_num) (by norm_num)

/-- База 5: ord_13(5) = 4 ≠ 6 — 5 НЕ является стыковочной базой пары (7,13)
(совпадают только СДВИГИ, не порядки). -/
theorem order_13_5 : orderOf (5 : ZMod 13) = 4 := by
  apply orderOf_eq_of_pow_and_pow_div_prime (by norm_num : 0 < 4)
  · exact zmod_pow_eq_of_mod (M := 13) (a := 5) (e := 4) (r := 1) (by norm_num) (by norm_num)
  · intro q hq hqd
    have hqle : q ≤ 4 := Nat.le_of_dvd (by norm_num) hqd
    have hq2 : 2 ≤ q := hq.two_le
    have hne3 : q ≠ 3 := by rintro rfl; norm_num at hqd
    have hne4 : q ≠ 4 := by rintro rfl; norm_num at hq
    have hqeq : q = 2 := by omega
    rw [hqeq]
    exact zmod_pow_ne_one_of_mod (M := 13) (a := 5) (e := 4 / 2) (r := 12)
      (by norm_num) (by norm_num) (by norm_num)

/-- База 5 не проходит критерий для (7,13): 91 ∤ 5^3 + 1 = 126. -/
theorem not_sg_7_13_base5 : ¬ ZsigLean.IsSGPair 7 13 5 := by
  intro h
  have hdvd : 7 * 13 ∣ 5 ^ ((7 - 1) / 2) + 1 :=
    ((sg_pair_iff_criterion_prime_tests prime_7 prime_13 (by norm_num) (by norm_num)).mp h).1
  norm_num at hdvd

-- ============================================================
-- §7. ВИТРИНА (727, 1453), БАЗА 10 (вторая пара отчёта)
-- ============================================================

theorem prime_727 : Nat.Prime 727 := by norm_num

theorem prime_1453 : Nat.Prime 1453 := by norm_num

/-- q простое и q | a·n, a простое ⟹ q = a или q | n. -/
lemma eq_of_prime_dvd_mul_prime {q a n : ℕ} (hq : q.Prime) (ha : a.Prime) (h : q ∣ a * n) :
    q = a ∨ q ∣ n := by
  rcases hq.dvd_mul.mp h with h | h
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq ha).mp h)
  · exact Or.inr h

/-- q, a, b простые и q | a·b ⟹ q = a или q = b. -/
lemma eq_of_prime_dvd_mul {q a b : ℕ} (hq : q.Prime) (ha : a.Prime) (hb : b.Prime)
    (h : q ∣ a * b) : q = a ∨ q = b := by
  rcases hq.dvd_mul.mp h with h | h
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq ha).mp h)
  · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hq hb).mp h)

/-- Простые делители 726 = 2·3·11². -/
lemma prime_dvd_726 {q : ℕ} (hq : q.Prime) (h : q ∣ 726) : q = 2 ∨ q = 3 ∨ q = 11 := by
  have h' : q ∣ 2 * (3 * (11 * 11)) := by
    rwa [show 2 * (3 * (11 * 11)) = 726 by norm_num]
  rcases eq_of_prime_dvd_mul_prime hq (by norm_num : Nat.Prime 2) h' with h2 | h'
  · exact Or.inl h2
  rcases eq_of_prime_dvd_mul_prime hq (by norm_num : Nat.Prime 3) h' with h3 | h'
  · exact Or.inr (Or.inl h3)
  rcases eq_of_prime_dvd_mul hq (by norm_num : Nat.Prime 11) (by norm_num : Nat.Prime 11) h'
    with h11 | h11
  · exact Or.inr (Or.inr h11)
  · exact Or.inr (Or.inr h11)

/-- ord_727(10) = 726: 10^726 ≡ 1; тесты 10^363 = 726 = −1, 10^242 = 445, 10^66 = 181. -/
theorem order_727_10 : orderOf (10 : ZMod 727) = 726 := by
  apply orderOf_eq_of_pow_and_pow_div_prime (by norm_num : 0 < 726)
  · exact zmod_pow_eq_of_mod (M := 727) (a := 10) (e := 726) (r := 1) (by norm_num) (by norm_num)
  · intro q hq hqd
    rcases prime_dvd_726 hq hqd with rfl | rfl | rfl
    · exact zmod_pow_ne_one_of_mod (M := 727) (a := 10) (e := 726 / 2) (r := 726)
        (by norm_num) (by norm_num) (by norm_num)
    · exact zmod_pow_ne_one_of_mod (M := 727) (a := 10) (e := 726 / 3) (r := 445)
        (by norm_num) (by norm_num) (by norm_num)
    · exact zmod_pow_ne_one_of_mod (M := 727) (a := 10) (e := 726 / 11) (r := 181)
        (by norm_num) (by norm_num) (by norm_num)

/-- ord_1453(10) = 726: 10^726 ≡ 1; тесты 10^363 = 1452 = −1, 10^242 = 759, 10^66 = 1367. -/
theorem order_1453_10 : orderOf (10 : ZMod 1453) = 726 := by
  apply orderOf_eq_of_pow_and_pow_div_prime (by norm_num : 0 < 726)
  · exact zmod_pow_eq_of_mod (M := 1453) (a := 10) (e := 726) (r := 1) (by norm_num) (by norm_num)
  · intro q hq hqd
    rcases prime_dvd_726 hq hqd with rfl | rfl | rfl
    · exact zmod_pow_ne_one_of_mod (M := 1453) (a := 10) (e := 726 / 2) (r := 1452)
        (by norm_num) (by norm_num) (by norm_num)
    · exact zmod_pow_ne_one_of_mod (M := 1453) (a := 10) (e := 726 / 3) (r := 759)
        (by norm_num) (by norm_num) (by norm_num)
    · exact zmod_pow_ne_one_of_mod (M := 1453) (a := 10) (e := 726 / 11) (r := 1367)
        (by norm_num) (by norm_num) (by norm_num)

/-- (727, 1453) — стыковочная пара базы 10: ord_727(10) = ord_1453(10) = 726. -/
theorem sg_pair_727_1453_base10 : ZsigLean.IsSGPair 727 1453 10 :=
  ⟨prime_727, prime_1453, by norm_num, order_727_10, order_1453_10⟩

/-- Критерий (Ч) для (727, 1453): 727·1453 ∣ 10^363 + 1. -/
theorem criterion_727_1453_base10 : 727 * 1453 ∣ 10 ^ ((727 - 1) / 2) + 1 :=
  ((sg_pair_iff_criterion_prime_tests prime_727 prime_1453 (by norm_num) (by norm_num)).mp
    sg_pair_727_1453_base10).1

-- ============================================================
-- §8. ВИТРИНЫ СЛЕДУЮЩИХ ПАР (отчёт orbit_pairs_deep.md, первые 6 пар):
--     (2221,4441), (2539,5077), (3019,6037), (3967,7933)
-- ============================================================

lemma prime_dvd_2220 {q : ℕ} (hq : q.Prime) (h : q ∣ 2220) :
    q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 37 := by
  have h' : q ∣ 2 * (2 * (3 * (5 * 37))) := by
    rwa [show 2 * (2 * (3 * (5 * 37))) = 2220 by norm_num]
  rcases eq_of_prime_dvd_mul_prime hq (by norm_num : Nat.Prime 2) h' with h2 | h'
  · exact Or.inl h2
  rcases eq_of_prime_dvd_mul_prime hq (by norm_num : Nat.Prime 2) h' with h2 | h'
  · exact Or.inl h2
  rcases eq_of_prime_dvd_mul_prime hq (by norm_num : Nat.Prime 3) h' with h3 | h'
  · exact Or.inr (Or.inl h3)
  rcases eq_of_prime_dvd_mul_prime hq (by norm_num : Nat.Prime 5) h' with h5 | h'
  · exact Or.inr (Or.inr (Or.inl h5))
  exact Or.inr (Or.inr (Or.inr
    ((Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 37)).mp h')))

lemma prime_dvd_2538 {q : ℕ} (hq : q.Prime) (h : q ∣ 2538) : q = 2 ∨ q = 3 ∨ q = 47 := by
  have h' : q ∣ 2 * (3 * (3 * (3 * 47))) := by
    rwa [show 2 * (3 * (3 * (3 * 47))) = 2538 by norm_num]
  rcases eq_of_prime_dvd_mul_prime hq (by norm_num : Nat.Prime 2) h' with h2 | h'
  · exact Or.inl h2
  rcases eq_of_prime_dvd_mul_prime hq (by norm_num : Nat.Prime 3) h' with h3 | h'
  · exact Or.inr (Or.inl h3)
  rcases eq_of_prime_dvd_mul_prime hq (by norm_num : Nat.Prime 3) h' with h3 | h'
  · exact Or.inr (Or.inl h3)
  rcases eq_of_prime_dvd_mul_prime hq (by norm_num : Nat.Prime 3) h' with h3 | h'
  · exact Or.inr (Or.inl h3)
  exact Or.inr (Or.inr
    ((Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 47)).mp h'))

lemma prime_dvd_3018 {q : ℕ} (hq : q.Prime) (h : q ∣ 3018) : q = 2 ∨ q = 3 ∨ q = 503 := by
  have h' : q ∣ 2 * (3 * 503) := by
    rwa [show 2 * (3 * 503) = 3018 by norm_num]
  rcases eq_of_prime_dvd_mul_prime hq (by norm_num : Nat.Prime 2) h' with h2 | h'
  · exact Or.inl h2
  rcases eq_of_prime_dvd_mul_prime hq (by norm_num : Nat.Prime 3) h' with h3 | h'
  · exact Or.inr (Or.inl h3)
  exact Or.inr (Or.inr
    ((Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 503)).mp h'))

lemma prime_dvd_3966 {q : ℕ} (hq : q.Prime) (h : q ∣ 3966) : q = 2 ∨ q = 3 ∨ q = 661 := by
  have h' : q ∣ 2 * (3 * 661) := by
    rwa [show 2 * (3 * 661) = 3966 by norm_num]
  rcases eq_of_prime_dvd_mul_prime hq (by norm_num : Nat.Prime 2) h' with h2 | h'
  · exact Or.inl h2
  rcases eq_of_prime_dvd_mul_prime hq (by norm_num : Nat.Prime 3) h' with h3 | h'
  · exact Or.inr (Or.inl h3)
  exact Or.inr (Or.inr
    ((Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 661)).mp h'))

theorem prime_2221 : Nat.Prime 2221 := by norm_num

theorem prime_4441 : Nat.Prime 4441 := by norm_num

/-- ord_2221(10) = 2220: тесты 10^1110 = 2220, 10^740 = 543, 10^444 = 71, 10^60 = 484. -/
theorem order_2221_10 : orderOf (10 : ZMod 2221) = 2220 := by
  apply orderOf_eq_of_pow_and_pow_div_prime (by norm_num : 0 < 2220)
  · exact zmod_pow_eq_of_mod (M := 2221) (a := 10) (e := 2220) (r := 1) (by norm_num) (by norm_num)
  · intro q hq hqd
    rcases prime_dvd_2220 hq hqd with rfl | rfl | rfl | rfl
    · exact zmod_pow_ne_one_of_mod (M := 2221) (a := 10) (e := 2220 / 2) (r := 2220)
        (by norm_num) (by norm_num) (by norm_num)
    · exact zmod_pow_ne_one_of_mod (M := 2221) (a := 10) (e := 2220 / 3) (r := 543)
        (by norm_num) (by norm_num) (by norm_num)
    · exact zmod_pow_ne_one_of_mod (M := 2221) (a := 10) (e := 2220 / 5) (r := 71)
        (by norm_num) (by norm_num) (by norm_num)
    · exact zmod_pow_ne_one_of_mod (M := 2221) (a := 10) (e := 2220 / 37) (r := 484)
        (by norm_num) (by norm_num) (by norm_num)

/-- ord_4441(10) = 2220: тесты 10^1110 = 4440, 10^740 = 3539, 10^444 = 3947, 10^60 = 2264. -/
theorem order_4441_10 : orderOf (10 : ZMod 4441) = 2220 := by
  apply orderOf_eq_of_pow_and_pow_div_prime (by norm_num : 0 < 2220)
  · exact zmod_pow_eq_of_mod (M := 4441) (a := 10) (e := 2220) (r := 1) (by norm_num) (by norm_num)
  · intro q hq hqd
    rcases prime_dvd_2220 hq hqd with rfl | rfl | rfl | rfl
    · exact zmod_pow_ne_one_of_mod (M := 4441) (a := 10) (e := 2220 / 2) (r := 4440)
        (by norm_num) (by norm_num) (by norm_num)
    · exact zmod_pow_ne_one_of_mod (M := 4441) (a := 10) (e := 2220 / 3) (r := 3539)
        (by norm_num) (by norm_num) (by norm_num)
    · exact zmod_pow_ne_one_of_mod (M := 4441) (a := 10) (e := 2220 / 5) (r := 3947)
        (by norm_num) (by norm_num) (by norm_num)
    · exact zmod_pow_ne_one_of_mod (M := 4441) (a := 10) (e := 2220 / 37) (r := 2264)
        (by norm_num) (by norm_num) (by norm_num)

theorem sg_pair_2221_4441_base10 : ZsigLean.IsSGPair 2221 4441 10 :=
  ⟨prime_2221, prime_4441, by norm_num, order_2221_10, order_4441_10⟩

theorem criterion_2221_4441_base10 : 2221 * 4441 ∣ 10 ^ ((2221 - 1) / 2) + 1 :=
  ((sg_pair_iff_criterion_prime_tests prime_2221 prime_4441 (by norm_num) (by norm_num)).mp
    sg_pair_2221_4441_base10).1

theorem prime_2539 : Nat.Prime 2539 := by norm_num

theorem prime_5077 : Nat.Prime 5077 := by norm_num

/-- ord_2539(10) = 2538: тесты 10^1269 = 2538, 10^846 = 2232, 10^54 = 1759. -/
theorem order_2539_10 : orderOf (10 : ZMod 2539) = 2538 := by
  apply orderOf_eq_of_pow_and_pow_div_prime (by norm_num : 0 < 2538)
  · exact zmod_pow_eq_of_mod (M := 2539) (a := 10) (e := 2538) (r := 1) (by norm_num) (by norm_num)
  · intro q hq hqd
    rcases prime_dvd_2538 hq hqd with rfl | rfl | rfl
    · exact zmod_pow_ne_one_of_mod (M := 2539) (a := 10) (e := 2538 / 2) (r := 2538)
        (by norm_num) (by norm_num) (by norm_num)
    · exact zmod_pow_ne_one_of_mod (M := 2539) (a := 10) (e := 2538 / 3) (r := 2232)
        (by norm_num) (by norm_num) (by norm_num)
    · exact zmod_pow_ne_one_of_mod (M := 2539) (a := 10) (e := 2538 / 47) (r := 1759)
        (by norm_num) (by norm_num) (by norm_num)

/-- ord_5077(10) = 2538: тесты 10^1269 = 5076, 10^846 = 1629, 10^54 = 4048. -/
theorem order_5077_10 : orderOf (10 : ZMod 5077) = 2538 := by
  apply orderOf_eq_of_pow_and_pow_div_prime (by norm_num : 0 < 2538)
  · exact zmod_pow_eq_of_mod (M := 5077) (a := 10) (e := 2538) (r := 1) (by norm_num) (by norm_num)
  · intro q hq hqd
    rcases prime_dvd_2538 hq hqd with rfl | rfl | rfl
    · exact zmod_pow_ne_one_of_mod (M := 5077) (a := 10) (e := 2538 / 2) (r := 5076)
        (by norm_num) (by norm_num) (by norm_num)
    · exact zmod_pow_ne_one_of_mod (M := 5077) (a := 10) (e := 2538 / 3) (r := 1629)
        (by norm_num) (by norm_num) (by norm_num)
    · exact zmod_pow_ne_one_of_mod (M := 5077) (a := 10) (e := 2538 / 47) (r := 4048)
        (by norm_num) (by norm_num) (by norm_num)

theorem sg_pair_2539_5077_base10 : ZsigLean.IsSGPair 2539 5077 10 :=
  ⟨prime_2539, prime_5077, by norm_num, order_2539_10, order_5077_10⟩

theorem criterion_2539_5077_base10 : 2539 * 5077 ∣ 10 ^ ((2539 - 1) / 2) + 1 :=
  ((sg_pair_iff_criterion_prime_tests prime_2539 prime_5077 (by norm_num) (by norm_num)).mp
    sg_pair_2539_5077_base10).1

theorem prime_3019 : Nat.Prime 3019 := by norm_num

theorem prime_6037 : Nat.Prime 6037 := by norm_num

/-- ord_3019(10) = 3018: тесты 10^1509 = 3018, 10^1006 = 2779, 10^6 = 711. -/
theorem order_3019_10 : orderOf (10 : ZMod 3019) = 3018 := by
  apply orderOf_eq_of_pow_and_pow_div_prime (by norm_num : 0 < 3018)
  · exact zmod_pow_eq_of_mod (M := 3019) (a := 10) (e := 3018) (r := 1) (by norm_num) (by norm_num)
  · intro q hq hqd
    rcases prime_dvd_3018 hq hqd with rfl | rfl | rfl
    · exact zmod_pow_ne_one_of_mod (M := 3019) (a := 10) (e := 3018 / 2) (r := 3018)
        (by norm_num) (by norm_num) (by norm_num)
    · exact zmod_pow_ne_one_of_mod (M := 3019) (a := 10) (e := 3018 / 3) (r := 2779)
        (by norm_num) (by norm_num) (by norm_num)
    · exact zmod_pow_ne_one_of_mod (M := 3019) (a := 10) (e := 3018 / 503) (r := 711)
        (by norm_num) (by norm_num) (by norm_num)

/-- ord_6037(10) = 3018: тесты 10^1509 = 6036, 10^1006 = 509, 10^6 = 3895. -/
theorem order_6037_10 : orderOf (10 : ZMod 6037) = 3018 := by
  apply orderOf_eq_of_pow_and_pow_div_prime (by norm_num : 0 < 3018)
  · exact zmod_pow_eq_of_mod (M := 6037) (a := 10) (e := 3018) (r := 1) (by norm_num) (by norm_num)
  · intro q hq hqd
    rcases prime_dvd_3018 hq hqd with rfl | rfl | rfl
    · exact zmod_pow_ne_one_of_mod (M := 6037) (a := 10) (e := 3018 / 2) (r := 6036)
        (by norm_num) (by norm_num) (by norm_num)
    · exact zmod_pow_ne_one_of_mod (M := 6037) (a := 10) (e := 3018 / 3) (r := 509)
        (by norm_num) (by norm_num) (by norm_num)
    · exact zmod_pow_ne_one_of_mod (M := 6037) (a := 10) (e := 3018 / 503) (r := 3895)
        (by norm_num) (by norm_num) (by norm_num)

theorem sg_pair_3019_6037_base10 : ZsigLean.IsSGPair 3019 6037 10 :=
  ⟨prime_3019, prime_6037, by norm_num, order_3019_10, order_6037_10⟩

theorem criterion_3019_6037_base10 : 3019 * 6037 ∣ 10 ^ ((3019 - 1) / 2) + 1 :=
  ((sg_pair_iff_criterion_prime_tests prime_3019 prime_6037 (by norm_num) (by norm_num)).mp
    sg_pair_3019_6037_base10).1

theorem prime_3967 : Nat.Prime 3967 := by norm_num

theorem prime_7933 : Nat.Prime 7933 := by norm_num

/-- ord_3967(10) = 3966: тесты 10^1983 = 3966, 10^1322 = 888, 10^6 = 316. -/
theorem order_3967_10 : orderOf (10 : ZMod 3967) = 3966 := by
  apply orderOf_eq_of_pow_and_pow_div_prime (by norm_num : 0 < 3966)
  · exact zmod_pow_eq_of_mod (M := 3967) (a := 10) (e := 3966) (r := 1) (by norm_num) (by norm_num)
  · intro q hq hqd
    rcases prime_dvd_3966 hq hqd with rfl | rfl | rfl
    · exact zmod_pow_ne_one_of_mod (M := 3967) (a := 10) (e := 3966 / 2) (r := 3966)
        (by norm_num) (by norm_num) (by norm_num)
    · exact zmod_pow_ne_one_of_mod (M := 3967) (a := 10) (e := 3966 / 3) (r := 888)
        (by norm_num) (by norm_num) (by norm_num)
    · exact zmod_pow_ne_one_of_mod (M := 3967) (a := 10) (e := 3966 / 661) (r := 316)
        (by norm_num) (by norm_num) (by norm_num)

/-- ord_7933(10) = 3966: тесты 10^1983 = 7932, 10^1322 = 2005, 10^6 = 442. -/
theorem order_7933_10 : orderOf (10 : ZMod 7933) = 3966 := by
  apply orderOf_eq_of_pow_and_pow_div_prime (by norm_num : 0 < 3966)
  · exact zmod_pow_eq_of_mod (M := 7933) (a := 10) (e := 3966) (r := 1) (by norm_num) (by norm_num)
  · intro q hq hqd
    rcases prime_dvd_3966 hq hqd with rfl | rfl | rfl
    · exact zmod_pow_ne_one_of_mod (M := 7933) (a := 10) (e := 3966 / 2) (r := 7932)
        (by norm_num) (by norm_num) (by norm_num)
    · exact zmod_pow_ne_one_of_mod (M := 7933) (a := 10) (e := 3966 / 3) (r := 2005)
        (by norm_num) (by norm_num) (by norm_num)
    · exact zmod_pow_ne_one_of_mod (M := 7933) (a := 10) (e := 3966 / 661) (r := 442)
        (by norm_num) (by norm_num) (by norm_num)

theorem sg_pair_3967_7933_base10 : ZsigLean.IsSGPair 3967 7933 10 :=
  ⟨prime_3967, prime_7933, by norm_num, order_3967_10, order_7933_10⟩

theorem criterion_3967_7933_base10 : 3967 * 7933 ∣ 10 ^ ((3967 - 1) / 2) + 1 :=
  ((sg_pair_iff_criterion_prime_tests prime_3967 prime_7933 (by norm_num) (by norm_num)).mp
    sg_pair_3967_7933_base10).1

-- ============================================================
-- §9. КЛАССЫ P mod 40 ∈ {7, 19, 21} (отчёт §3.3: 0 нарушителей до 10⁸;
--     Q mod 40 ∈ {1, 13, 37} — сдвиг на 2P−1)
-- ============================================================

/-- «Разрешённые» классы P mod 40 для стыковочных пар базы 10. -/
def Class40Good (P : ℕ) : Prop := P % 40 = 7 ∨ P % 40 = 19 ∨ P % 40 = 21

/-- Соответствующие классы Q mod 40 (Q = 2P−1). -/
def Class40Q (Q : ℕ) : Prop := Q % 40 = 1 ∨ Q % 40 = 13 ∨ Q % 40 = 37

/-- Общий сдвиг классов: P mod 40 = 7 ↦ Q mod 40 = 13; 19 ↦ 37; 21 ↦ 1. -/
theorem class40_map {P Q : ℕ} (hQ : Q = 2 * P - 1) (hP : 3 ≤ P) :
    Class40Good P → Class40Q Q := by
  intro h
  rcases h with h | h | h
  · exact Or.inr (Or.inl (by omega))
  · exact Or.inr (Or.inr (by omega))
  · exact Or.inl (by omega)

theorem class40_7 : Class40Good 7 := Or.inl (by norm_num)

theorem class40_727 : Class40Good 727 := Or.inl (by norm_num)

theorem class40_2221 : Class40Good 2221 := Or.inr (Or.inr (by norm_num))

theorem class40_2539 : Class40Good 2539 := Or.inr (Or.inl (by norm_num))

theorem class40_3019 : Class40Good 3019 := Or.inr (Or.inl (by norm_num))

theorem class40_3967 : Class40Good 3967 := Or.inl (by norm_num)

theorem class40Q_13 : Class40Q 13 := Or.inr (Or.inl (by norm_num))

theorem class40Q_1453 : Class40Q 1453 := Or.inr (Or.inl (by norm_num))

theorem class40Q_4441 : Class40Q 4441 := Or.inl (by norm_num)

theorem class40Q_5077 : Class40Q 5077 := Or.inr (Or.inr (by norm_num))

theorem class40Q_6037 : Class40Q 6037 := Or.inr (Or.inr (by norm_num))

theorem class40Q_7933 : Class40Q 7933 := Or.inr (Or.inl (by norm_num))

/-- Витрины пар: принадлежность классам mod 40 (P и Q) для первых 6 пар. -/
theorem class40_pair_7_13 : Class40Good 7 ∧ Class40Q 13 :=
  ⟨class40_7, class40_map (P := 7) (Q := 13) (by norm_num) (by norm_num) class40_7⟩

theorem class40_pair_727_1453 : Class40Good 727 ∧ Class40Q 1453 :=
  ⟨class40_727, class40_map (P := 727) (Q := 1453) (by norm_num) (by norm_num) class40_727⟩

theorem class40_pair_2221_4441 : Class40Good 2221 ∧ Class40Q 4441 :=
  ⟨class40_2221, class40_map (P := 2221) (Q := 4441) (by norm_num) (by norm_num) class40_2221⟩

theorem class40_pair_2539_5077 : Class40Good 2539 ∧ Class40Q 5077 :=
  ⟨class40_2539, class40_map (P := 2539) (Q := 5077) (by norm_num) (by norm_num) class40_2539⟩

theorem class40_pair_3019_6037 : Class40Good 3019 ∧ Class40Q 6037 :=
  ⟨class40_3019, class40_map (P := 3019) (Q := 6037) (by norm_num) (by norm_num) class40_3019⟩

theorem class40_pair_3967_7933 : Class40Good 3967 ∧ Class40Q 7933 :=
  ⟨class40_3967, class40_map (P := 3967) (Q := 7933) (by norm_num) (by norm_num) class40_3967⟩

end PairsCriterion
