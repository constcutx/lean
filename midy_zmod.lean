import Mathlib
import midy_general
import x_alt_finset

-- ============================================================
-- midy_zmod.lean — ОБЩИЙ КОМПЛЕМЕНТ МИДИ из orderOf (08.09, пул C5, M2-1/M1).
-- Снимает ad hoc гипотезы mg_main/mg_complement (midy_general.lean): вместо
-- посылок «r_{m+i} = p − r_i» (hres) и «0 < r_i» (hpos) — чистое
-- число-теоретическое условие orderOf (b : ZMod p) = 2m (период 2m):
--
--   orderOf (b : ZMod p) = 2m  (0 < m, p простое)
--     ⟹ (b : ZMod p)^m = −1            [mz_b_pow_m_eq_neg_one: y = b^m имеет
--         y² = b^{2m} = 1 (pow_orderOf_eq_one), y ≠ 1 (иначе orderOf ∣ m,
--         2m ∣ m при 0 < m — противоречие); в поле единственный элемент
--         второго порядка — −1: mz_neg_one_unique]
--     ⟹ b^m % p = p − 1                [mz_pow_neg_one_mod: равенство в ZMod p
--         переносится на канонические представители val]
--     ⟹ r_{m+i} = p − r_i              [mz_r_shift_comp: MidyGeneral.mg_rest_half]
--     ⟹ d_{m+i} = (b−1) − d_i          [mz_digit_comp (по одному индексу)]
--     ⟹ A + B = b^m − 1                [mz_main — mg_main БЕЗ hres/hpos:
--         hres из orderOf (mz_r_shift_comp), hpos из 0 < n < p и p ∤ b
--         (mz_rest_pos: r_i = (n·b^i) % p > 0)]
--     ⟹ X = Σ_{i<2m} d_i·(−1)^i = Σ_{i<m} (−1)^i·(2·d_i − (b−1))
--                                       [mz_X_reduce, m = 2k+1 НЕЧЁТНОЕ:
--         midy_reduce_k1 (x_alt_finset) + полученный комплемент цифр]
--
-- Вспомогательная техника: mz_rest_pos (положительность остатков длинного
-- деления), mz_b_ne_zero_of_pow_neg_one (p ∤ b из b^m = −1), mz_n_cast_ne_zero
-- ((n : ZMod p) ≠ 0 из 0 < n < p), mz_nat_mod_cast/mz_nat_pow_cast/mz_neg_one_cast
-- (мосты ℕ-представители ↔ ZMod p).
--
-- namespace MidyZmod, префикс mz_. БЕЗ sorry.
-- ============================================================

set_option linter.style.haveILetI false

namespace MidyZmod

open scoped BigOperators

-- ============================================================
-- 1. Единственный элемент второго порядка в поле ZMod p — это −1
-- ============================================================

/-- (x : ZMod p), p простое: x² = 1 и x ≠ 1 ⟹ x = −1.
Доказательство: (x−1)(x+1) = x²−1 = 0 (поле ⟹ нет делителей нуля);
x ≠ 1 ⟹ x−1 ≠ 0 ⟹ x+1 = 0 ⟹ x = −1. -/
theorem mz_neg_one_unique (p : ℕ) [Fact p.Prime] {x : ZMod p}
    (hx2 : x ^ 2 = 1) (hxne : x ≠ 1) : x = -1 := by
  have hfac : (x - 1) * (x + 1) = 0 := by
    calc
      (x - 1) * (x + 1) = x ^ 2 - 1 := by ring
      _ = 0 := by rw [hx2]; norm_num
  rcases mul_eq_zero.mp hfac with h1 | h2
  · exact (hxne (sub_eq_zero.mp h1)).elim
  · simpa using (eq_neg_of_add_eq_zero_left h2)

/-- b^m = −1 (в ZMod p) при orderOf (b : ZMod p) = 2m и 0 < m (p простое).
y = b^m: y² = b^{2m} = 1 (pow_orderOf_eq_one); y ≠ 1: иначе orderOf b ∣ m,
т.е. 2m ∣ m — невозможно при 0 < m; остаётся y = −1 (mz_neg_one_unique). -/
theorem mz_b_pow_m_eq_neg_one (p b m : ℕ) [Fact p.Prime]
    (hT : orderOf (b : ZMod p) = 2 * m) (hm : 0 < m) :
    (b : ZMod p) ^ m = -1 := by
  have hpow1 : (b : ZMod p) ^ (2 * m) = 1 := by
    simpa [hT] using (pow_orderOf_eq_one (x := (b : ZMod p)))
  have hy2 : ((b : ZMod p) ^ m) ^ 2 = 1 := by
    calc
      ((b : ZMod p) ^ m) ^ 2 = (b : ZMod p) ^ (m * 2) := (pow_mul (b : ZMod p) m 2).symm
      _ = (b : ZMod p) ^ (2 * m) := by rw [mul_comm]
      _ = 1 := hpow1
  have hyne1 : (b : ZMod p) ^ m ≠ 1 := by
    intro h1
    have hd : 2 * m ∣ m := by
      simpa [hT] using ((orderOf_dvd_iff_pow_eq_one (x := (b : ZMod p))).mpr h1)
    have hle : 2 * m ≤ m := Nat.le_of_dvd hm hd
    omega
  exact mz_neg_one_unique p hy2 hyne1

-- ============================================================
-- 2. Мосты: ℕ-представители (mod p) ↔ элементы ZMod p
-- ============================================================

/-- ((a % p : ℕ) : ZMod p) = (a : ZMod p) — нат-представитель класса. -/
lemma mz_nat_mod_cast (p a : ℕ) : (((a % p : ℕ) : ZMod p)) = (a : ZMod p) := by
  rw [ZMod.natCast_eq_natCast_iff]
  exact (Nat.mod_mod a p)

/-- (−1 : ZMod p) = ((p−1) : ZMod p) при 0 < p. -/
lemma mz_neg_one_cast (p : ℕ) (hp : 0 < p) : (-1 : ZMod p) = ((p - 1 : ℕ) : ZMod p) := by
  have hsub : (p - 1 : ℕ) + 1 = p := by omega
  have hc := congrArg (fun k : ℕ => (k : ZMod p)) hsub
  rw [Nat.cast_add, Nat.cast_one] at hc
  have h2 : (((p - 1 : ℕ) : ZMod p) + 1) = 0 := by
    rw [hc]
    exact ZMod.natCast_self p
  exact (eq_neg_of_add_eq_zero_left h2).symm

/-- Степень переезжает через каст: ((b^m : ℕ) : ZMod p) = (b : ZMod p)^m. -/
lemma mz_nat_pow_cast (p b m : ℕ) : ((b ^ m : ℕ) : ZMod p) = (b : ZMod p) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
      calc
        ((b ^ Nat.succ m : ℕ) : ZMod p) = ((b ^ m * b : ℕ) : ZMod p) := by rw [pow_succ]
        _ = ((b ^ m : ℕ) : ZMod p) * (b : ZMod p) := by rw [Nat.cast_mul]
        _ = (b : ZMod p) ^ m * (b : ZMod p) := by rw [ih]
        _ = (b : ZMod p) ^ Nat.succ m := by
          exact (pow_succ (a := (b : ZMod p)) (n := m)).symm

/-- (b : ZMod p)^m = −1 ⟹ b^m % p = p − 1 (равенство классов ⟹ равенство
канонических представителей). -/
lemma mz_pow_neg_one_mod (p b m : ℕ) [Fact p.Prime]
    (hbm : (b : ZMod p) ^ m = -1) : b ^ m % p = p - 1 := by
  have hp : 0 < p := Nat.Prime.pos (Fact.out : p.Prime)
  have hz1 : (((b ^ m % p : ℕ) : ZMod p) = (b : ZMod p) ^ m) :=
    (mz_nat_mod_cast p (b ^ m)).trans (mz_nat_pow_cast p b m)
  have hz2 : (((b ^ m % p : ℕ) : ZMod p) = ((p - 1 : ℕ) : ZMod p)) := by
    calc
      (((b ^ m % p : ℕ) : ZMod p)) = (b : ZMod p) ^ m := hz1
      _ = -1 := hbm
      _ = ((p - 1 : ℕ) : ZMod p) := mz_neg_one_cast p hp
  -- равенство классов ⟹ сравнение по модулю p ⟹ равенство представителей < p
  have hcong : (b ^ m % p) % p = (p - 1) % p := by
    simpa [Nat.ModEq] using
      ((ZMod.natCast_eq_natCast_iff (a := b ^ m % p) (b := p - 1) (c := p)).mp hz2)
  have hmod1 : (b ^ m % p) % p = b ^ m % p := Nat.mod_mod (b ^ m) p
  rw [hmod1] at hcong
  have hmod2 : (p - 1) % p = p - 1 := Nat.mod_eq_of_lt (by omega)
  rwa [hmod2] at hcong

/-- 0 < n < p ⟹ (n : ZMod p) ≠ 0. -/
lemma mz_n_cast_ne_zero (p n : ℕ) (_hp : 0 < p) (hn0 : 0 < n) (hnp : n < p) :
    (n : ZMod p) ≠ 0 := by
  intro hz
  have hv := congrArg (ZMod.val (n := p)) hz
  have hval : ((n : ZMod p).val) = n := by
    rw [ZMod.val_natCast]
    exact Nat.mod_eq_of_lt hnp
  rw [hval] at hv
  simp at hv
  omega

-- ============================================================
-- 3. Остатки и цифры длинного деления (mg_r/mg_d из midy_general)
-- ============================================================

/-- b^m = −1 (0 < m) в поле ⟹ b ≠ 0 (иначе 0 = b^m = −1, а −1 ≠ 0). -/
theorem mz_b_ne_zero_of_pow_neg_one (p : ℕ) [Fact p.Prime] {b : ZMod p} (m : ℕ)
    (hm : 0 < m) (hbm : b ^ m = -1) : b ≠ 0 := by
  intro hb0
  have hz : (-1 : ZMod p) = 0 := by
    calc
      (-1 : ZMod p) = b ^ m := hbm.symm
      _ = 0 := by
        rw [hb0]
        exact zero_pow (ne_of_gt hm)
  haveI : Fact (1 < p) := ⟨Nat.Prime.one_lt (Fact.out : p.Prime)⟩
  exact (neg_ne_zero.mpr one_ne_zero) hz

/-- Положительность остатка r_i = (n·b^i) % p: 0 < r_i при (n : ZMod p) ≠ 0
и (b : ZMod p) ≠ 0 (p простое; p ∤ n·b^i). -/
theorem mz_rest_pos (p b n i : ℕ) [Fact p.Prime]
    (hnz : (n : ZMod p) ≠ 0) (hbz : (b : ZMod p) ≠ 0) :
    0 < MidyGeneral.mg_r p b n i := by
  unfold MidyGeneral.mg_r
  by_contra h
  have hz0 : (n * b ^ i) % p = 0 := Nat.eq_zero_of_not_pos h
  have hrepr : (((n * b ^ i) % p : ℕ) : ZMod p) = ((n * b ^ i : ℕ) : ZMod p) :=
    mz_nat_mod_cast p (n * b ^ i)
  have hgoal0 : ((n * b ^ i : ℕ) : ZMod p) = 0 := by
    rw [← hrepr, hz0]
    simp
  have hfac : (n : ZMod p) * (b : ZMod p) ^ i = 0 := by
    have h1 : ((n * b ^ i : ℕ) : ZMod p) = (n : ZMod p) * ((b ^ i : ℕ) : ZMod p) := by
      rw [Nat.cast_mul]
    calc
      (n : ZMod p) * (b : ZMod p) ^ i = (n : ZMod p) * ((b ^ i : ℕ) : ZMod p) := by
        rw [← mz_nat_pow_cast p b i]
      _ = ((n * b ^ i : ℕ) : ZMod p) := h1.symm
      _ = 0 := hgoal0
  exact (mul_ne_zero hnz (pow_ne_zero i hbz)) hfac

/-- Комплемент ОСТАТКОВ: из b^m = −1 (в ZMod p): r_{m+i} = p − r_i
(0 < r_i < p). Переносит (b^m ≡ −1 mod p) в mg_rest_half (midy_general). -/
theorem mz_r_shift_comp (p b n m i : ℕ) [Fact p.Prime]
    (hbm : (b : ZMod p) ^ m = -1)
    (hr0 : 0 < MidyGeneral.mg_r p b n i) :
    MidyGeneral.mg_r p b n (m + i) = p - MidyGeneral.mg_r p b n i := by
  have hp : 0 < p := Nat.Prime.pos (Fact.out : p.Prime)
  exact MidyGeneral.mg_rest_half p b n m i hp (mz_pow_neg_one_mod p b m hbm) hr0
    (MidyGeneral.mg_rest_mod_lt p b n i hp)

/-- Комплемент ЦИФР (один индекс): из b^m = −1: d_{m+i} = (b−1) − d_i
для i < m (нужны 0 < r_i, 0 < r_{i+1} — следуют из (n : ZMod p) ≠ 0). -/
theorem mz_digit_comp (p b n m i : ℕ) [Fact p.Prime]
    (hb : 0 < b) (hbm : (b : ZMod p) ^ m = -1) (hm : 0 < m)
    (hnz : (n : ZMod p) ≠ 0) (hmi : i < m) :
    MidyGeneral.mg_d p b n (m + i) = b - 1 - MidyGeneral.mg_d p b n i := by
  have hp : 0 < p := Nat.Prime.pos (Fact.out : p.Prime)
  have hbz : (b : ZMod p) ≠ 0 := mz_b_ne_zero_of_pow_neg_one p m hm hbm
  exact MidyGeneral.mg_digit_complement p b n m i hmi hb hp
    (mz_r_shift_comp p b n m i hbm (mz_rest_pos p b n i hnz hbz))
    (mz_rest_pos p b n i hnz hbz)
    (mz_rest_pos p b n (i + 1) hnz hbz)

-- ============================================================
-- 4. ГЛАВНОЕ: mg_main БЕЗ ad hoc гипотез (hres/hpos выведены из orderOf)
-- ============================================================

/-- ОБОБЩЁННЫЙ МИДИ (число-версия, A + B = b^m − 1) БЕЗ hres/hpos:
p простое, 0 < b, 0 < n < p (цифры периода n/p), порядок базы
orderOf (b : ZMod p) = 2m — период в точности 2m. Тогда b^m ≡ −1 (mod p)
(mz_b_pow_m_eq_neg_one) ⟹ комплемент остатков и цифр ⟹ mg_main. -/
theorem mz_main (p b n m : ℕ) [Fact p.Prime] (hb : 0 < b) (hm : 0 < m)
    (hT : orderOf (b : ZMod p) = 2 * m) (hn0 : 0 < n) (hnp : n < p) :
    (∑ i ∈ Finset.range m, (MidyGeneral.mg_d p b n (m + i) : ℤ) * (b : ℤ) ^ (m - 1 - i))
      + (∑ i ∈ Finset.range m, (MidyGeneral.mg_d p b n i : ℤ) * (b : ℤ) ^ (m - 1 - i))
      = (b : ℤ) ^ m - 1 := by
  have hp : 0 < p := Nat.Prime.pos (Fact.out : p.Prime)
  have hbm : (b : ZMod p) ^ m = -1 := mz_b_pow_m_eq_neg_one p b m hT hm
  have hbz : (b : ZMod p) ≠ 0 := mz_b_ne_zero_of_pow_neg_one p m hm hbm
  have hnz : (n : ZMod p) ≠ 0 := mz_n_cast_ne_zero p n hp hn0 hnp
  refine MidyGeneral.mg_main p b n m hb hp ?hres ?hpos
  · intro i hi
    exact mz_r_shift_comp p b n m i hbm (mz_rest_pos p b n i hnz hbz)
  · intro i hi
    exact mz_rest_pos p b n i hnz hbz

-- ============================================================
-- 5. Знакопеременная редукция X = Σ_{i<2m} d_i·(−1)^i (m = 2k+1 НЕЧЁТНО)
-- ============================================================

/-- Знакопеременная редукция для НЕЧЁТНОЙ половины периода m = 2k+1
(p ≡ 3 (mod 4) в full-reptend случае): если orderOf (b : ZMod p) = 2·(2k+1),
0 < n < p, то X = Σ_{i<2·(2k+1)} d_i·(−1)^i (sgn i из x_alt_finset) сводится к
сумме по половине: X = Σ_{i<2k+1} (−1)^i·(2·d_i − (b−1)).
Доказательство: комплемент цифр (mz_digit_comp, из b^m = −1) + сдвиг знака
на нечётное число (midy_reduce_k1 из x_alt_finset: (−1)^{m+i} = −(−1)^i). -/
theorem mz_X_reduce (p b n k : ℕ) [Fact p.Prime] (hb : 0 < b)
    (hT : orderOf (b : ZMod p) = 2 * (2 * k + 1))
    (hn0 : 0 < n) (hnp : n < p) :
    (∑ i ∈ Finset.range (2 * (2 * k + 1)), (MidyGeneral.mg_d p b n i : ℤ) * sgn i)
      = ∑ i ∈ Finset.range (2 * k + 1),
          (((2 : ℤ) * (MidyGeneral.mg_d p b n i : ℤ)) - ((b - 1 : ℕ) : ℤ)) * sgn i := by
  have hp : 0 < p := Nat.Prime.pos (Fact.out : p.Prime)
  have hbm : (b : ZMod p) ^ (2 * k + 1) = -1 :=
    mz_b_pow_m_eq_neg_one p b (2 * k + 1) hT (by omega)
  have hnz : (n : ZMod p) ≠ 0 := mz_n_cast_ne_zero p n hp hn0 hnp
  have hd : ∀ i, MidyGeneral.mg_d p b n i ≤ b - 1 := fun i =>
    MidyGeneral.mg_digit_le p b n i hb hp
  have hcomp : ∀ i, i < 2 * k + 1 →
      MidyGeneral.mg_d p b n (2 * k + 1 + i) = b - 1 - MidyGeneral.mg_d p b n i := by
    intro i hi
    exact mz_digit_comp p b n (2 * k + 1) i hb hbm (by omega) hnz hi
  exact midy_reduce_k1 b k (MidyGeneral.mg_d p b n) hd hcomp

end MidyZmod
