import Mathlib.NumberTheory.MulChar.Basic
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Basic.Complex.Basic
import conv_s3_real
import x_alt_half

/-!
# x_alt_kn.lean — ОБЩАЯ ЦЕЛОЧИСЛЕННАЯ СВЁРТКА DFT-3 ДЛЯ k-РЕПТЕНДА:
#   (p:ℤ)·X_k = ((b+1):ℤ)·S_H  (namespace XAltKn, задача M3)

k-й рептенд: простое p, ord_p(b) = T := (p−1)/k (k ≥ 1, k | p−1), T чётно,
период 1/p в базе b имеет длину T: r_i = b^i mod p (i = 0..T−1),
d_i = ⌊b·r_i/p⌋ (цифры «деления в столбик», ConvS3Real.r3_r/r3_d);
X_k := Σ_{i<T} (−1)^i·d_i,  S_H := Σ_{i<T} (−1)^i·r_i.

ДОКАЗЫВАЕМ (обобщение xah_convolve_int, x_alt_half.lean (B2, k=2) и
x4_convolve_int, x_alt_k4.lean (B4, k=4) на ПРОИЗВОЛЬНЫЙ k ≥ 1):
    (p:ℤ)·X_k = ((b+1):ℤ)·S_H
при гипотезах: p простое, 1 ≤ k, k | p−1 (⟹ 0 < T), T = (p−1)/k чётно
(нужно только для знаковой обёртки: (−1)^T = 1), ord_p(b) = T.

Ключ — то же рассуждение, что для k = 2/4 (порт 1-в-1, только параметр T
вместо (p−1)/2 или (p−1)/4):
  p·X = Σ_i sgn(i)·(b·r_i − r_{i+1})          [цифра-идентичность p·d_i = b·r_i − r_{i+1},
                                                i < T ≤ p−1: r3_longdiv]
      = b·S_H − Σ_i sgn(i)·r_{i+1}
      = b·S_H + S_H                            [Σ_i sgn(i)·r_{i+1} = −S_H:
                                                обёртка r_{i+1} = r_{(i+1) mod T} (r_T = r_0 = 1),
                                                sgn((i+1) mod T) = sgn(i+1) (T чётно),
                                                циклический сдвиг i ↦ (i+1) mod T —
                                                XAltHalf.xah_shift_sum]
      = (b+1)·S_H.

k = 1 (full reptend, T = p−1 чётно: p ≡ 3 (mod 4)) — тоже покрывается
(цифра-идентичность держится на i < T = p−1, T ≤ p−1 автоматически).
Численные свидетели (native_decide) и применения теоремы для k = 1, 2, 3, 4.

0 sorry/axiom/admit. Только полные имена.
-/

noncomputable section

open scoped BigOperators

namespace XAltKn

set_option linter.style.haveILetI false

-- ============================================================
-- 1. ОПРЕДЕЛЕНИЯ (k-й рептенд: T := (p−1)/k)
-- ============================================================

/-- T := (p−1)/k — длина периода k-го рептенда 1/p (ord_p(b) = T, T чётно). -/
def xkn_T (p k : ℕ) : ℕ := (p - 1) / k

/-- X_k := Σ_{i<T} (−1)^i·d_i — знакопеременная сумма цифр k-го рептенда 1/p
(d_i = r3_d p b i = ⌊b·r_i/p⌋ — цифры «деления в столбик», ConvS3Real).
k = 2 ↔ xah_X (x_alt_half), k = 4 ↔ x4_X (x_alt_k4). -/
def xkn_X (k p b : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (xkn_T p k), ConvS3Real.s3_sgn i * ((ConvS3Real.r3_d p b i : ℕ) : ℤ)

/-- S_H := Σ_{i<T} (−1)^i·r_i — знакопеременная сумма остатков подгруппы ⟨b⟩
(T = (p−1)/k). -/
def xkn_SH (k p b : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (xkn_T p k), ConvS3Real.s3_sgn i * ((ConvS3Real.r3_r p b i : ℕ) : ℤ)

-- ============================================================
-- 2. АРИФМЕТИКА ОБЩЕГО T: T ≤ p−1 (всегда), 0 < T (из 1 ≤ k, k | p−1),
--    знак: sgn(2q) = 1, sgn T = 1 при чётном T, sgn(i+1) = −sgn i
-- ============================================================

/-- T ≤ p−1: xkn_T = (p−1)/k — частное не превосходит делимого (div_le_self). -/
lemma xkn_T_le_pred (p k : ℕ) : xkn_T p k ≤ p - 1 := by
  unfold xkn_T
  exact Nat.div_le_self (p - 1) k

/-- 0 < T при 1 ≤ k и k | p−1 (p простое ⟹ 1 ≤ p−1, k ≤ p−1). -/
lemma xkn_T_pos (p k : ℕ) [Fact p.Prime] (hk : 1 ≤ k) (hkp : k ∣ p - 1) :
    0 < xkn_T p k := by
  have hppos : 0 < p - 1 := by
    have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    omega
  have hkle : k ≤ p - 1 := Nat.le_of_dvd hppos hkp
  have hkpos : 0 < k := by omega
  have hq : 1 ≤ (p - 1) / k := by
    rw [Nat.le_div_iff_mul_le hkpos]
    omega
  exact lt_of_lt_of_le (by norm_num : (0 : ℕ) < 1) hq

/-- sgn(2q) = 1: (−1)^{2q} = 1. -/
lemma xkn_sgn_two_mul (q : ℕ) : ConvS3Real.s3_sgn (2 * q) = 1 := by
  unfold ConvS3Real.s3_sgn
  rw [pow_mul]
  norm_num

/-- sgn(q + q) = 1 — форма «чётности» из Even T (T = q + q). -/
lemma xkn_sgn_add_self (q : ℕ) : ConvS3Real.s3_sgn (q + q) = 1 := by
  unfold ConvS3Real.s3_sgn
  rw [show q + q = 2 * q by omega]
  rw [pow_mul]
  norm_num

/-- sgn T = 1 при T чётном (T = q + q). -/
lemma xkn_sgn_T_of_even (p k : ℕ) (hT : Even (xkn_T p k)) :
    ConvS3Real.s3_sgn (xkn_T p k) = 1 := by
  rcases hT with ⟨q, hq⟩
  rw [hq]
  exact xkn_sgn_add_self q

/-- sgn succ: (−1)^{i+1} = −(−1)^i. -/
lemma xkn_sgn_succ (i : ℕ) : ConvS3Real.s3_sgn (i + 1) = -ConvS3Real.s3_sgn i := by
  unfold ConvS3Real.s3_sgn
  rw [pow_succ]
  ring

-- ============================================================
-- 3. ОСТАТКИ И КЛАССЫ В ZMod p (T = (p−1)/k)
-- ============================================================

/-- Класс остатка: (r_i : ZMod p) = (b : ZMod p)^i. -/
lemma xkn_r_class (p b i : ℕ) :
    ((ConvS3Real.r3_r p b i : ℕ) : ZMod p) = (b : ZMod p) ^ i := by
  unfold ConvS3Real.r3_r
  rw [ConvS3Real.r3_zmod_mod_natCast]
  exact Nat.cast_pow b i

/-- b^T = 1 из orderOf (b : ZMod p) = T. -/
lemma xkn_pow_order (p b k : ℕ) [Fact p.Prime]
    (hord : orderOf (b : ZMod p) = (p - 1) / k) :
    (b : ZMod p) ^ xkn_T p k = 1 := by
  simpa [xkn_T, hord] using (pow_orderOf_eq_one (x := (b : ZMod p)))

/-- r_0 = 1 (p > 1). -/
lemma xkn_r_zero (p b : ℕ) (hp : 1 < p) : ConvS3Real.r3_r p b 0 = 1 := by
  unfold ConvS3Real.r3_r
  simp
  exact Nat.mod_eq_of_lt hp

/-- r_T = 1: остаток периода возвращается в начало (b^T ≡ 1 (mod p)). -/
lemma xkn_r_T (p b k : ℕ) [Fact p.Prime]
    (hord : orderOf (b : ZMod p) = (p - 1) / k) :
    ConvS3Real.r3_r p b (xkn_T p k) = 1 := by
  have hcl : ((ConvS3Real.r3_r p b (xkn_T p k) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
    calc
      ((ConvS3Real.r3_r p b (xkn_T p k) : ℕ) : ZMod p) = (b : ZMod p) ^ xkn_T p k :=
        xkn_r_class p b (xkn_T p k)
      _ = ((1 : ℕ) : ZMod p) := by simpa using (xkn_pow_order p b k hord)
  have hmod : ConvS3Real.r3_r p b (xkn_T p k) ≡ 1 [MOD p] := by
    exact (ZMod.natCast_eq_natCast_iff (ConvS3Real.r3_r p b (xkn_T p k)) 1 p).mp hcl
  exact Nat.ModEq.eq_of_lt_of_lt hmod
    (ConvS3Real.r3_r_lt p b (xkn_T p k) (Fact.out : p.Prime).pos)
    (Nat.Prime.one_lt (Fact.out : p.Prime))

/-- r_{i+1} = r_{(i+1) mod T} при i < T (обёртка индекса: только i+1 = T нетривиально). -/
lemma xkn_r_wrap (p b k : ℕ) [Fact p.Prime]
    (hord : orderOf (b : ZMod p) = (p - 1) / k) {i : ℕ} (hi : i < xkn_T p k) :
    ConvS3Real.r3_r p b ((i + 1) % xkn_T p k) = ConvS3Real.r3_r p b (i + 1) := by
  by_cases hlt : i + 1 < xkn_T p k
  · rw [Nat.mod_eq_of_lt hlt]
  · have heq : i + 1 = xkn_T p k := by
      have hle : i + 1 ≤ xkn_T p k := Nat.succ_le_of_lt hi
      omega
    rw [heq, Nat.mod_self]
    have hrT : ConvS3Real.r3_r p b (xkn_T p k) = 1 := xkn_r_T p b k hord
    have hr0 : ConvS3Real.r3_r p b 0 = 1 := xkn_r_zero p b (Nat.Prime.one_lt (Fact.out : p.Prime))
    rw [hrT, hr0]

/-- sgn((i+1) mod T) = sgn(i+1) при i < T (T чётно). -/
lemma xkn_sgn_wrap (p k : ℕ) (hT : Even (xkn_T p k)) {i : ℕ}
    (hi : i < xkn_T p k) :
    ConvS3Real.s3_sgn ((i + 1) % xkn_T p k) = ConvS3Real.s3_sgn (i + 1) := by
  by_cases hlt : i + 1 < xkn_T p k
  · rw [Nat.mod_eq_of_lt hlt]
  · have heq : i + 1 = xkn_T p k := by
      have hle : i + 1 ≤ xkn_T p k := Nat.succ_le_of_lt hi
      omega
    rw [heq, Nat.mod_self]
    have hT1 : ConvS3Real.s3_sgn (xkn_T p k) = 1 := xkn_sgn_T_of_even p k hT
    have h0 : ConvS3Real.s3_sgn 0 = 1 := by rfl
    rw [hT1, h0]

-- ============================================================
-- 4. (б) ЦЕЛОЧИСЛЕННАЯ СВЁРТКА: p·X_k = (b+1)·S_H
-- (Циклический сдвиг i ↦ (i+1) mod T на Finset.range T: сумма инвариантна —
-- используем общую лемму XAltHalf.xah_shift_sum из B2 (x_alt_half.lean),
-- как это делал порт k=2 → k=4 в x_alt_k4.lean.)
-- ============================================================

/-- Цифра-идентичность (в ℤ): p·d_i = b·r_i − r_{i+1} при i < T
(из длинного деления r3_longdiv: b·r_i = d_i·p + r_{i+1}; T ≤ p−1 ⟹ i < p−1). -/
lemma xkn_digit_int (p b k : ℕ) [Fact p.Prime] {i : ℕ}
    (hi : i < xkn_T p k) :
    (p : ℤ) * ((ConvS3Real.r3_d p b i : ℕ) : ℤ) =
      ((b * ConvS3Real.r3_r p b i : ℕ) : ℤ) - ((ConvS3Real.r3_r p b (i + 1) : ℕ) : ℤ) := by
  have hil : i < p - 1 := lt_of_lt_of_le hi (xkn_T_le_pred p k)
  have hld := (ConvS3Real.r3_longdiv p b (by exact (Fact.out : p.Prime).pos) i hil).1
  -- hld : b·r_i = d_i·p + r_{i+1}
  have hz : ((b * ConvS3Real.r3_r p b i : ℕ) : ℤ) =
      ((ConvS3Real.r3_d p b i * p : ℕ) : ℤ) + ((ConvS3Real.r3_r p b (i + 1) : ℕ) : ℤ) := by
    exact_mod_cast hld
  have h1 : ((ConvS3Real.r3_d p b i * p : ℕ) : ℤ) =
      (ConvS3Real.r3_d p b i : ℤ) * (p : ℤ) := by rw [Nat.cast_mul]
  have h2 : ((b * ConvS3Real.r3_r p b i : ℕ) : ℤ) =
      (b : ℤ) * (ConvS3Real.r3_r p b i : ℤ) := by rw [Nat.cast_mul]
  calc
    (p : ℤ) * ((ConvS3Real.r3_d p b i : ℕ) : ℤ)
        = (ConvS3Real.r3_d p b i : ℤ) * (p : ℤ) := by ring
    _ = ((ConvS3Real.r3_d p b i * p : ℕ) : ℤ) := by rw [h1]
    _ = ((b * ConvS3Real.r3_r p b i : ℕ) : ℤ) - ((ConvS3Real.r3_r p b (i + 1) : ℕ) : ℤ) := by
          rw [hz]
          ring
    _ = (b : ℤ) * (ConvS3Real.r3_r p b i : ℤ)
          - ((ConvS3Real.r3_r p b (i + 1) : ℕ) : ℤ) := by rw [h2]

/-- Терм-обёртка: sgn(i)·r_{i+1} = −(sgn((i+1) mod T)·r_{((i+1) mod T)}) при i < T. -/
lemma xkn_term_wrap (p b k : ℕ) [Fact p.Prime] (hT : Even (xkn_T p k))
    (hord : orderOf (b : ZMod p) = (p - 1) / k) {i : ℕ} (hi : i < xkn_T p k) :
    ConvS3Real.s3_sgn i * ((ConvS3Real.r3_r p b (i + 1) : ℕ) : ℤ) =
      -(ConvS3Real.s3_sgn ((i + 1) % xkn_T p k) *
        ((ConvS3Real.r3_r p b ((i + 1) % xkn_T p k) : ℕ) : ℤ)) := by
  calc
    ConvS3Real.s3_sgn i * ((ConvS3Real.r3_r p b (i + 1) : ℕ) : ℤ)
        = -(ConvS3Real.s3_sgn (i + 1) * ((ConvS3Real.r3_r p b (i + 1) : ℕ) : ℤ)) := by
          rw [xkn_sgn_succ]
          ring
    _ = -(ConvS3Real.s3_sgn ((i + 1) % xkn_T p k) *
          ((ConvS3Real.r3_r p b ((i + 1) % xkn_T p k) : ℕ) : ℤ)) := by
          rw [← xkn_sgn_wrap p k hT hi, ← xkn_r_wrap p b k hord hi]

/-- Σ_{i<T} sgn(i)·r_{i+1} = −S_H (циклический сдвиг + чётность T). -/
lemma xkn_shift_neg (p b k : ℕ) [Fact p.Prime] (hk : 1 ≤ k) (hkp : k ∣ p - 1)
    (hT : Even (xkn_T p k)) (hord : orderOf (b : ZMod p) = (p - 1) / k) :
    (∑ i ∈ Finset.range (xkn_T p k),
        ConvS3Real.s3_sgn i * ((ConvS3Real.r3_r p b (i + 1) : ℕ) : ℤ)) = -xkn_SH k p b := by
  calc
    (∑ i ∈ Finset.range (xkn_T p k),
        ConvS3Real.s3_sgn i * ((ConvS3Real.r3_r p b (i + 1) : ℕ) : ℤ))
        = ∑ i ∈ Finset.range (xkn_T p k),
            -(ConvS3Real.s3_sgn ((i + 1) % xkn_T p k) *
              ((ConvS3Real.r3_r p b ((i + 1) % xkn_T p k) : ℕ) : ℤ)) := by
          apply Finset.sum_congr rfl
          intro i hi
          exact xkn_term_wrap p b k hT hord (Finset.mem_range.mp hi)
    _ = -(∑ i ∈ Finset.range (xkn_T p k),
            ConvS3Real.s3_sgn ((i + 1) % xkn_T p k) *
              ((ConvS3Real.r3_r p b ((i + 1) % xkn_T p k) : ℕ) : ℤ)) := by
          rw [Finset.sum_neg_distrib]
    _ = -(∑ i ∈ Finset.range (xkn_T p k),
            ConvS3Real.s3_sgn i * ((ConvS3Real.r3_r p b i : ℕ) : ℤ)) := by
          congr 1
          exact XAltHalf.xah_shift_sum (xkn_T p k) (xkn_T_pos p k hk hkp)
            (fun i : ℕ => ConvS3Real.s3_sgn i * ((ConvS3Real.r3_r p b i : ℕ) : ℤ))
    _ = -xkn_SH k p b := rfl

/-- **(б) ОБЩАЯ целочисленная свёртка DFT-3 (k-й рептенд, порт xah_convolve_int
(k=2, B2) и x4_convolve_int (k=4, B4) на произвольный k)**:
(p:ℤ)·X_k = ((b+1:ℕ):ℤ)·S_H.
Доказательство — то же, что для k = 2/4: p·X = Σ sgn(i)·(b·r_i − r_{i+1})
[цифра-идентичность, i < T ≤ p−1] = b·S_H − Σ sgn(i)·r_{i+1}
= b·S_H + S_H [xkn_shift_neg: обёртка r_T = r_0 + чётность T + циклический сдвиг]
= (b+1)·S_H. Гипотезы: p простое, 1 ≤ k, k | p−1 (⟹ 0 < T),
T = (p−1)/k чётно (для знаковой обёртки), ord_p(b) = T. -/
theorem kn_convolve (k p b : ℕ) [Fact p.Prime] (hk : 1 ≤ k) (hkp : k ∣ p - 1)
    (hT : Even (xkn_T p k)) (hord : orderOf (b : ZMod p) = (p - 1) / k) :
    (p : ℤ) * xkn_X k p b = ((b + 1 : ℕ) : ℤ) * xkn_SH k p b := by
  unfold xkn_X
  calc
    (p : ℤ) * (∑ i ∈ Finset.range (xkn_T p k),
        ConvS3Real.s3_sgn i * ((ConvS3Real.r3_d p b i : ℕ) : ℤ))
        = ∑ i ∈ Finset.range (xkn_T p k),
            (p : ℤ) * (ConvS3Real.s3_sgn i * ((ConvS3Real.r3_d p b i : ℕ) : ℤ)) := by
          rw [Finset.mul_sum]
    _ = ∑ i ∈ Finset.range (xkn_T p k),
            ConvS3Real.s3_sgn i *
              (((b * ConvS3Real.r3_r p b i : ℕ) : ℤ)
                - ((ConvS3Real.r3_r p b (i + 1) : ℕ) : ℤ)) := by
          apply Finset.sum_congr rfl
          intro i hi
          have hi' : i < xkn_T p k := Finset.mem_range.mp hi
          have hd := xkn_digit_int p b k hi'
          calc
            (p : ℤ) * (ConvS3Real.s3_sgn i * ((ConvS3Real.r3_d p b i : ℕ) : ℤ))
                = ConvS3Real.s3_sgn i * ((p : ℤ) * ((ConvS3Real.r3_d p b i : ℕ) : ℤ)) := by
                  ring
            _ = ConvS3Real.s3_sgn i *
                  (((b * ConvS3Real.r3_r p b i : ℕ) : ℤ)
                    - ((ConvS3Real.r3_r p b (i + 1) : ℕ) : ℤ)) := by
                  rw [hd]
    _ = ∑ i ∈ Finset.range (xkn_T p k),
            ((b : ℤ) * (ConvS3Real.s3_sgn i * ((ConvS3Real.r3_r p b i : ℕ) : ℤ))
              - ConvS3Real.s3_sgn i * ((ConvS3Real.r3_r p b (i + 1) : ℕ) : ℤ)) := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [Nat.cast_mul]
          ring
    _ = (b : ℤ) * (∑ i ∈ Finset.range (xkn_T p k),
            ConvS3Real.s3_sgn i * ((ConvS3Real.r3_r p b i : ℕ) : ℤ))
        - ∑ i ∈ Finset.range (xkn_T p k),
            ConvS3Real.s3_sgn i * ((ConvS3Real.r3_r p b (i + 1) : ℕ) : ℤ) := by
          rw [Finset.sum_sub_distrib]
          rw [← Finset.mul_sum]
    _ = (b : ℤ) * xkn_SH k p b - (-xkn_SH k p b) := by
          rw [xkn_shift_neg p b k hk hkp hT hord]
          rfl
    _ = ((b + 1 : ℕ) : ℤ) * xkn_SH k p b := by
          have hb1 : ((b + 1 : ℕ) : ℤ) = (b : ℤ) + 1 := by
            rw [Nat.cast_add]
            norm_num
          rw [hb1]
          ring

-- ============================================================
-- 5. ЧИСЛЕННЫЕ СВИДЕТЕЛИ (native_decide; k = 1..4)
-- ============================================================

/-- Свидетель (k = 3, p = 43, b = 2): T = 14; остатки r_i = 2^i mod 43 (i < 14). -/
example : (List.range 14).map (ConvS3Real.r3_r 43 2) =
    [1, 2, 4, 8, 16, 32, 21, 42, 41, 39, 35, 27, 11, 22] := by
  native_decide

/-- Свидетель: цифры периода 1/43 (base 2): d_i = ⌊2·r_i/43⌋. -/
example : (List.range 14).map (ConvS3Real.r3_d 43 2) =
    [0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 0, 1] := by
  native_decide

/-- Период замыкается: 2^14 ≡ 1 (mod 43) (T = 14 чётно). -/
example : (2 : ZMod 43) ^ 14 = 1 := by
  native_decide

/-- Свидетель X_3(1/43, base 2) = Σ_{i<14} (−1)^i·d_i = −3 (DFT-3 k=3:
p·X = (b+1)·S_H: 43·(−3) = 3·(−43)). -/
example : xkn_X 3 43 2 = -3 := by
  native_decide

/-- Свидетель S_H(43, 2) = Σ_{i<14} (−1)^i·r_i = −43. -/
example : xkn_SH 3 43 2 = -43 := by
  native_decide

/-- Свидетель свёртки (б) для (k, p, b) = (3, 43, 2): 43·(−3) = 3·(−43). -/
example : (43 : ℤ) * xkn_X 3 43 2 = (3 : ℤ) * xkn_SH 3 43 2 := by
  native_decide

/-- Свидетель (k = 4, p = 281, b = 2): T = 70 (ср. B4: x4_X 281 2 = −3). -/
example : xkn_T 281 4 = 70 := by
  native_decide

/-- Период замыкается: 2^70 ≡ 1 (mod 281). -/
example : (2 : ZMod 281) ^ 70 = 1 := by
  native_decide

/-- Свидетель X_4(1/281, base 2) = −3 (согласовано с x_alt_k4: x4_X 281 2 = −3). -/
example : xkn_X 4 281 2 = -3 := by
  native_decide

/-- Свидетель S_H(281, 2) = −281 (свёртка: 281·(−3) = 3·(−281)). -/
example : xkn_SH 4 281 2 = -281 := by
  native_decide

/-- Свидетель свёртки (б) для (k, p, b) = (4, 281, 2): 281·(−3) = 3·(−281). -/
example : (281 : ℤ) * xkn_X 4 281 2 = (3 : ℤ) * xkn_SH 4 281 2 := by
  native_decide

/-- Согласование с B2 (x_alt_half.lean): X_{k=2} — та же знакопеременная сумма
XAltHalf.xah_X (тот же период (p−1)/2, те же r3_d/r3_r/s3_sgn). -/
example : xkn_X 2 13 10 = XAltHalf.xah_X 13 10 := by
  native_decide

/-- Согласование: S_H для k=2 — та же сумма XAltHalf.xah_SH. -/
example : xkn_SH 2 13 10 = XAltHalf.xah_SH 13 10 := by
  native_decide

/-- Свидетель (k = 2, p = 13, b = 10): X = −11, S_H = −13 (свёртка: 13·(−11) = 11·(−13)). -/
example : xkn_X 2 13 10 = -11 := by
  native_decide

example : xkn_SH 2 13 10 = -13 := by
  native_decide

example : (13 : ℤ) * xkn_X 2 13 10 = (11 : ℤ) * xkn_SH 2 13 10 := by
  native_decide

/-- Свидетель (k = 1, p = 23, b = 5): T = 22 (full reptend, p ≡ 3 (mod 4));
остатки r_i = 5^i mod 23 (i < 22). -/
example : (List.range 22).map (ConvS3Real.r3_r 23 5) =
    [1, 5, 2, 10, 4, 20, 8, 17, 16, 11, 9, 22, 18, 21, 13, 19, 3, 15, 6, 7, 12, 14] := by
  native_decide

/-- Свидетель: цифры периода 1/23 (base 5): d_i = ⌊5·r_i/23⌋. -/
example : (List.range 22).map (ConvS3Real.r3_d 23 5) =
    [0, 1, 0, 2, 0, 4, 1, 3, 3, 2, 1, 4, 3, 4, 2, 4, 0, 3, 1, 1, 2, 3] := by
  native_decide

/-- Период замыкается: 5^22 ≡ 1 (mod 23). -/
example : (5 : ZMod 23) ^ 22 = 1 := by
  native_decide

/-- Свидетель X_1(1/23, base 5) = −18 (DFT-3 k=1: p·X = (b+1)·S_H: 23·(−18) = 6·(−69);
ср. Girstmair-семейство x_alt_convolve для full рептендов). -/
example : xkn_X 1 23 5 = -18 := by
  native_decide

/-- Свидетель S_H(23, 5) = −69. -/
example : xkn_SH 1 23 5 = -69 := by
  native_decide

/-- Свидетель свёртки (б) для (k, p, b) = (1, 23, 5): 23·(−18) = 6·(−69). -/
example : (23 : ℤ) * xkn_X 1 23 5 = (6 : ℤ) * xkn_SH 1 23 5 := by
  native_decide

-- ============================================================
-- 6. ПРИМЕНЕНИЯ kn_convolve К КОНКРЕТНЫМ (k, p, b): k = 1, 2, 3, 4
-- (проверка выполнимости гипотез: Fact p.Prime-инстансы, чётность T,
-- orderOf (b : ZMod p) = T через проверку степеней — helper xkn_orderOf_eq_of_pow)
-- ============================================================

instance xkn_instPrime23 : Fact (Nat.Prime 23) := ⟨by norm_num⟩
instance xkn_instPrime13 : Fact (Nat.Prime 13) := ⟨by norm_num⟩
instance xkn_instPrime43 : Fact (Nat.Prime 43) := ⟨by norm_num⟩
instance xkn_instPrime281 : Fact (Nat.Prime 281) := ⟨by norm_num⟩

/-- orderOf (b : ZMod p) = N по проверке степеней: b^N = 1 (N ≠ 0) и
b^d ≠ 1 для всех собственных делителей d | N, d < N. -/
lemma xkn_orderOf_eq_of_pow {p b N : ℕ} (hN : N ≠ 0)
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

/-- Чётность T для (k = 1, p = 23): T = (23−1)/1 = 22 = 11 + 11. -/
lemma xkn_Even_T_23_1 : Even (xkn_T 23 1) := by
  unfold xkn_T
  exact ⟨11, by norm_num⟩

/-- Чётность T для (k = 2, p = 13): T = (13−1)/2 = 6 = 3 + 3. -/
lemma xkn_Even_T_13_2 : Even (xkn_T 13 2) := by
  unfold xkn_T
  exact ⟨3, by norm_num⟩

/-- Чётность T для (k = 3, p = 43): T = (43−1)/3 = 14 = 7 + 7. -/
lemma xkn_Even_T_43_3 : Even (xkn_T 43 3) := by
  unfold xkn_T
  exact ⟨7, by norm_num⟩

/-- Чётность T для (k = 4, p = 281): T = (281−1)/4 = 70 = 35 + 35. -/
lemma xkn_Even_T_281_4 : Even (xkn_T 281 4) := by
  unfold xkn_T
  exact ⟨35, by norm_num⟩

/-- ord_23(5) = 22: 5²² = 1, а 5^d ≠ 1 (mod 23) для собственных d | 22 (d = 1, 2, 11). -/
lemma xkn_hord_23_5 : orderOf (5 : ZMod 23) = 22 := by
  refine xkn_orderOf_eq_of_pow (p := 23) (b := 5) (N := 22) (by norm_num) ?_ ?_
  · decide
  · intro d hd hlt
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd (by norm_num)
    have hcases : d = 1 ∨ d = 2 ∨ d = 11 := by
      interval_cases d <;> norm_num at hd <;> decide
    rcases hcases with rfl | rfl | rfl
    · decide
    · decide
    · decide

/-- ord_13(10) = 6: 10⁶ = 1, а 10^d ≠ 1 (mod 13) для собственных d | 6 (d = 1, 2, 3). -/
lemma xkn_hord_13_10 : orderOf (10 : ZMod 13) = 6 := by
  refine xkn_orderOf_eq_of_pow (p := 13) (b := 10) (N := 6) (by norm_num) ?_ ?_
  · decide
  · intro d hd hlt
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd (by norm_num)
    have hcases : d = 1 ∨ d = 2 ∨ d = 3 := by
      interval_cases d <;> norm_num at hd <;> decide
    rcases hcases with rfl | rfl | rfl
    · decide
    · decide
    · decide

/-- ord_43(2) = 14: 2¹⁴ = 1, а 2^d ≠ 1 (mod 43) для собственных d | 14 (d = 1, 2, 7). -/
lemma xkn_hord_43_2 : orderOf (2 : ZMod 43) = 14 := by
  refine xkn_orderOf_eq_of_pow (p := 43) (b := 2) (N := 14) (by norm_num) ?_ ?_
  · decide
  · intro d hd hlt
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd (by norm_num)
    have hcases : d = 1 ∨ d = 2 ∨ d = 7 := by
      interval_cases d <;> norm_num at hd <;> decide
    rcases hcases with rfl | rfl | rfl
    · decide
    · decide
    · decide

/-- ord_281(2) = 70: 2⁷⁰ = 1, а 2^d ≠ 1 (mod 281) для собственных d | 70
(d = 1, 2, 5, 7, 10, 14, 35). -/
lemma xkn_hord_281_2 : orderOf (2 : ZMod 281) = 70 := by
  refine xkn_orderOf_eq_of_pow (p := 281) (b := 2) (N := 70) (by norm_num) ?_ ?_
  · decide
  · intro d hd hlt
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd (by norm_num)
    have hcases : d = 1 ∨ d = 2 ∨ d = 5 ∨ d = 7 ∨ d = 10 ∨ d = 14 ∨ d = 35 := by
      interval_cases d <;> norm_num at hd <;> decide
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide

/-- Применение kn_convolve (k = 1, p = 23, b = 5): 23·X_1 = 6·S_H. -/
example : (23 : ℤ) * xkn_X 1 23 5 = (6 : ℤ) * xkn_SH 1 23 5 := by
  exact kn_convolve 1 23 5 (by norm_num) (by norm_num) xkn_Even_T_23_1 xkn_hord_23_5

/-- Применение kn_convolve (k = 2, p = 13, b = 10): 13·X_2 = 11·S_H. -/
example : (13 : ℤ) * xkn_X 2 13 10 = (11 : ℤ) * xkn_SH 2 13 10 := by
  exact kn_convolve 2 13 10 (by norm_num) (by norm_num) xkn_Even_T_13_2 xkn_hord_13_10

/-- Применение kn_convolve (k = 3, p = 43, b = 2): 43·X_3 = 3·S_H. -/
example : (43 : ℤ) * xkn_X 3 43 2 = (3 : ℤ) * xkn_SH 3 43 2 := by
  exact kn_convolve 3 43 2 (by norm_num) (by norm_num) xkn_Even_T_43_3 xkn_hord_43_2

/-- Применение kn_convolve (k = 4, p = 281, b = 2): 281·X_4 = 3·S_H. -/
example : (281 : ℤ) * xkn_X 4 281 2 = (3 : ℤ) * xkn_SH 4 281 2 := by
  exact kn_convolve 4 281 2 (by norm_num) (by norm_num) xkn_Even_T_281_4 xkn_hord_281_2

-- ============================================================
-- М3 (B4-final): ПОРТ x_alt_kn_final.lean (namespace XAltKnFinal)
-- в XAltKn — самодостаточная (1/k)-сборка DFT-3 (x_alt_kn.lean не может
-- импортировать final: цикл). Всё ниже — дословный порт тела final
-- (те же имена в namespace XAltKn; конфликтов нет — XAltKnFinal не открыт).
-- 0 sorry/axiom/admit. Только полные имена.
-- ============================================================

set_option linter.style.haveILetI false

-- ============================================================
-- 1. ОПРЕДЕЛЕНИЯ (общие для произвольного k)
-- ============================================================

/-- H := {r_i : i < T} ⊆ ZMod p — множество остатков k-го рептенда (T = (p−1)/k,
представители подгруппы ⟨b⟩ порядка T). -/
def xkf_Himg (k p b : ℕ) : Finset (ZMod p) :=
  (Finset.range (XAltKn.xkn_T p k)).image
    (fun i : ℕ => (ConvS3Real.r3_r p b i : ZMod p))

/-- S_H,ψ := Σ_{a ∈ H} ψ(a)·(a.val) — ψ-сумма по подгруппе остатков. -/
def xkf_SHimg (k p b : ℕ) [Fact p.Prime] (ψ : MulChar (ZMod p) ℂ) : ℂ :=
  ∑ a ∈ xkf_Himg k p b, ψ a * (a.val : ℂ)

/-- B₁,χ := (1/p)·Σ_{a ∈ ZMod p} χ(a)·(a.val) — первое обобщённое число Бернулли
(обобщение XAltHalf.xah_B1 на произвольный характер χ; χ(0) = 0 автоматически,
слагаемое a = 0 равно нулю). -/
def xkn_B1 (p : ℕ) [Fact p.Prime] (χ : MulChar (ZMod p) ℂ) : ℂ :=
  (p : ℂ)⁻¹ * ∑ a : ZMod p, χ a * (a.val : ℂ)

/-- S_all,χ := Σ_{a ∈ ZMod p} χ(a)·(a.val) — полная χ-сумма (p·B₁,χ). -/
def xkn_Sall (p : ℕ) [Fact p.Prime] (χ : MulChar (ZMod p) ℂ) : ℂ :=
  ∑ a : ZMod p, χ a * (a.val : ℂ)

/-- Sψk := Σ_{a ∈ ZMod p} (Σ_{j<k} ψ(a)^{1+2j})·a.val — «проекция» полной суммы
на подгруппу H через сумму по нечётным степеням ψ^{1}, ψ^{3}, …, ψ^{2k−1}. -/
def xkf_Sψk (k p : ℕ) [Fact p.Prime] (ψ : MulChar (ZMod p) ℂ) : ℂ :=
  ∑ a : ZMod p, (∑ j ∈ Finset.range k, (ψ ^ (1 + 2 * j)) a) * (a.val : ℂ)

-- ============================================================
-- 2. ШАГ 2: ψ(r_i) = (−1)^i и МОСТ S_H = S_H,ψ
-- ============================================================

/-- ψ(r_i) = (−1)^i: значение характера на остатке периода (ψ(b) = −1). -/
lemma xkf_psi_class (p b i : ℕ) (ψ : MulChar (ZMod p) ℂ) (hψb : ψ (b : ZMod p) = -1) :
    ψ ((ConvS3Real.r3_r p b i : ℕ) : ZMod p) = (-1 : ℂ) ^ i := by
  calc
    ψ ((ConvS3Real.r3_r p b i : ℕ) : ZMod p) = ψ ((b : ZMod p) ^ i) := by
      rw [XAltKn.xkn_r_class p b i]
    _ = ψ (b : ZMod p) ^ i := by rw [map_pow]
    _ = (-1 : ℂ) ^ i := by rw [hψb]

/-- ((−1 : ℂ)^i)² = 1. -/
lemma xkf_sgn_c_sq (i : ℕ) : ((-1 : ℂ) ^ i) ^ 2 = 1 := by
  calc
    ((-1 : ℂ) ^ i) ^ 2 = (-1 : ℂ) ^ (i + i) := by rw [pow_two, ← pow_add]
    _ = (-1 : ℂ) ^ (2 * i) := by congr 1; omega
    _ = ((-1 : ℂ) ^ 2) ^ i := by rw [← pow_mul]
    _ = 1 := by simp

/-- Инъективность степеней: g^i = g^j, i,j < T ⟹ i = j (порядок g равен T;
T = (p−1)/k > 0 из 1 ≤ k и k | p−1). -/
lemma xkf_pow_inj (p b k : ℕ) [Fact p.Prime] (hk : 1 ≤ k) (hkp : k ∣ p - 1)
    (hord : orderOf (b : ZMod p) = (p - 1) / k) {i j : ℕ}
    (hi : i < XAltKn.xkn_T p k) (hj : j < XAltKn.xkn_T p k)
    (h : (b : ZMod p) ^ i = (b : ZMod p) ^ j) : i = j := by
  have hTpos : 0 < XAltKn.xkn_T p k := XAltKn.xkn_T_pos p k hk hkp
  have hfin : IsOfFinOrder (b : ZMod p) := by
    rw [← orderOf_pos_iff, hord]
    simpa [XAltKn.xkn_T] using hTpos
  have hcong : i ≡ j [MOD XAltKn.xkn_T p k] := by
    simpa [XAltKn.xkn_T, hord] using (hfin.pow_eq_pow_iff_modEq).mp h
  exact Nat.ModEq.eq_of_lt_of_lt hcong hi hj

/-- Инъективность остатков: r_i = r_j, i,j < T ⟹ i = j. -/
lemma xkf_r_inj (p b k : ℕ) [Fact p.Prime] (hk : 1 ≤ k) (hkp : k ∣ p - 1)
    (hord : orderOf (b : ZMod p) = (p - 1) / k) {i j : ℕ}
    (hi : i < XAltKn.xkn_T p k) (hj : j < XAltKn.xkn_T p k)
    (h : ConvS3Real.r3_r p b i = ConvS3Real.r3_r p b j) : i = j := by
  have hz0 : ((ConvS3Real.r3_r p b i : ℕ) : ZMod p) = ((ConvS3Real.r3_r p b j : ℕ) : ZMod p) :=
    congrArg (fun t : ℕ => (t : ZMod p)) h
  have hpow : (b : ZMod p) ^ i = (b : ZMod p) ^ j := by
    simpa [XAltKn.xkn_r_class] using hz0
  exact xkf_pow_inj p b k hk hkp hord hi hj hpow

/-- Set.InjOn-форма инъективности i ↦ (r_i : ZMod p) на range T. -/
lemma xkf_cast_injOn (p b k : ℕ) [Fact p.Prime] (hk : 1 ≤ k) (hkp : k ∣ p - 1)
    (hord : orderOf (b : ZMod p) = (p - 1) / k) :
    Set.InjOn (fun i : ℕ => (ConvS3Real.r3_r p b i : ZMod p))
      (Finset.range (XAltKn.xkn_T p k) : Set ℕ) := by
  intro i hi j hj h
  have hi' : i < XAltKn.xkn_T p k := by simpa using hi
  have hj' : j < XAltKn.xkn_T p k := by simpa using hj
  have hr : ConvS3Real.r3_r p b i = ConvS3Real.r3_r p b j := by
    have hv := congrArg ZMod.val h
    have hp : 0 < p := (Fact.out : p.Prime).pos
    simpa [XAltHalf.xah_r_val p b i hp, XAltHalf.xah_r_val p b j hp] using hv
  exact xkf_r_inj p b k hk hkp hord hi' hj' hr

/-- **(Шаг 2: мост)** S_H,ψ = S_H (в ℂ): ψ-сумма по подгруппе остатков равна
знакопеременной сумме остатков: переиндексация i ↦ r_i (биекция на range T,
xkf_cast_injOn) + ψ(r_i) = (−1)^i (xkf_psi_class). -/
theorem xkf_SHimg_eq_SH (k p b : ℕ) [Fact p.Prime] (hk : 1 ≤ k) (hkp : k ∣ p - 1)
    (hord : orderOf (b : ZMod p) = (p - 1) / k) (ψ : MulChar (ZMod p) ℂ)
    (hψb : ψ (b : ZMod p) = -1) :
    xkf_SHimg k p b ψ = (XAltKn.xkn_SH k p b : ℂ) := by
  unfold xkf_SHimg
  calc
    (∑ a ∈ xkf_Himg k p b, ψ a * (a.val : ℂ))
        = ∑ i ∈ Finset.range (XAltKn.xkn_T p k),
            ψ ((ConvS3Real.r3_r p b i : ℕ) : ZMod p)
              * (((ConvS3Real.r3_r p b i : ℕ) : ZMod p).val : ℂ) := by
          rw [xkf_Himg]
          exact (Finset.sum_image
            (f := fun a : ZMod p => ψ a * (a.val : ℂ))
            (g := fun i : ℕ => (ConvS3Real.r3_r p b i : ZMod p))
            (s := Finset.range (XAltKn.xkn_T p k))
            (xkf_cast_injOn p b k hk hkp hord))
    _ = ∑ i ∈ Finset.range (XAltKn.xkn_T p k),
            ψ ((ConvS3Real.r3_r p b i : ℕ) : ZMod p)
              * ((ConvS3Real.r3_r p b i : ℕ) : ℂ) := by
          apply Finset.sum_congr rfl
          intro i _hi
          have hp : 0 < p := (Fact.out : p.Prime).pos
          rw [XAltHalf.xah_r_val p b i hp]
    _ = ∑ i ∈ Finset.range (XAltKn.xkn_T p k),
            ((ConvS3Real.s3_sgn i : ℤ) : ℂ) * ((ConvS3Real.r3_r p b i : ℕ) : ℂ) := by
          apply Finset.sum_congr rfl
          intro i _hi
          rw [xkf_psi_class p b i ψ hψb, ← XAltHalf.xah_sgn_c_cast i]
    _ = (XAltKn.xkn_SH k p b : ℂ) := by
          unfold XAltKn.xkn_SH
          rw [Int.cast_sum]
          apply Finset.sum_congr rfl
          intro i _hi
          norm_num

-- ============================================================
-- 3. ШАГ 3 (маленькие леммы): значения и геометрическая сумма в ℂ
-- ============================================================

/-- Показатель 1+2j не равен нулю (для MulChar.pow_apply'). -/
lemma xkf_exp_ne_zero (j : ℕ) : 1 + 2 * j ≠ 0 := by omega

/-- 2·k ≠ 0 при 1 ≤ k. -/
lemma xkf_two_mul_ne_zero {k : ℕ} (hk : 1 ≤ k) : 2 * k ≠ 0 := by omega

/-- z² = 1 ⟹ z^{1+2j} = z (j — любое). -/
lemma xkf_odd_pow_eq_self {z : ℂ} (hz : z ^ 2 = 1) (j : ℕ) : z ^ (1 + 2 * j) = z := by
  have hs : z ^ (2 * j) = (z ^ 2) ^ j := pow_mul z 2 j
  calc
    z ^ (1 + 2 * j) = z * z ^ (2 * j) := by rw [pow_add, pow_one]
    _ = z * (z ^ 2) ^ j := by rw [hs]
    _ = z * 1 ^ j := by rw [hz]
    _ = z := by simp

/-- Разложение нечётной степени: z^{1+2j} = z·(z²)^j (всегда). -/
lemma xkf_odd_pow_split (z : ℂ) (j : ℕ) : z ^ (1 + 2 * j) = z * (z ^ 2) ^ j := by
  have hs : z ^ (2 * j) = (z ^ 2) ^ j := pow_mul z 2 j
  calc
    z ^ (1 + 2 * j) = z * z ^ (2 * j) := by rw [pow_add, pow_one]
    _ = z * (z ^ 2) ^ j := by rw [hs]

/-- Геометрическая сумма (в ℂ): (Σ_{j<n} q^j)·(1 − q) = 1 − q^n. -/
lemma xkf_geom_sum_mul (q : ℂ) (n : ℕ) :
    (∑ j ∈ Finset.range n, q ^ j) * (1 - q) = 1 - q ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ]
      rw [pow_succ]
      rw [add_mul, ih]
      ring

/-- q^k = 1, q ≠ 1 ⟹ Σ_{j<k} q^j = 0 (в ℂ: (1−q)·Σ = 1−q^k = 0; k = 0:
пустая сумма тоже 0). -/
lemma xkf_geom_sum_zero {k : ℕ} {q : ℂ} (hq : q ≠ 1) (hqk : q ^ k = 1) :
    (∑ j ∈ Finset.range k, q ^ j) = 0 := by
  have hm := xkf_geom_sum_mul q k
  have h1mq : 1 - q ≠ 0 := by
    intro h
    exact hq (Eq.symm (sub_eq_zero.mp h))
  have hz : (∑ j ∈ Finset.range k, q ^ j) * (1 - q) = 0 := by
    rw [hm, hqk]
    norm_num
  exact (mul_eq_zero.mp hz).resolve_right h1mq

-- ============================================================
-- 4. ШАГ 3 (поэлементно): Σ_{j<k} ψ(a)^{1+2j} = k·ψ(a) на H, = 0 вне H
-- ============================================================

/-- Значения ψ на H: (ψ a)² = 1 (ψ(r_i) = (−1)^i). -/
lemma xkf_mem_psi_sq (p b k : ℕ) (ψ : MulChar (ZMod p) ℂ) (hψb : ψ (b : ZMod p) = -1)
    {a : ZMod p} (ha : a ∈ xkf_Himg k p b) : (ψ a) ^ 2 = 1 := by
  rcases Finset.mem_image.mp ha with ⟨i, _hi, rfl⟩
  have hpsi := xkf_psi_class p b i ψ hψb
  rw [hpsi]
  exact xkf_sgn_c_sq i

/-- **(Шаг 3, на H)** Σ_{j<k} (ψ^{1+2j})(a) = k·ψ(a) для a ∈ H: все значения
ψ(a)^{1+2j} = ψ(a) (так как (ψ a)² = 1). -/
lemma xkf_char_sum_mem (p b k : ℕ) (ψ : MulChar (ZMod p) ℂ) (hψb : ψ (b : ZMod p) = -1)
    {a : ZMod p} (ha : a ∈ xkf_Himg k p b) :
    (∑ j ∈ Finset.range k, (ψ ^ (1 + 2 * j)) a) = (k : ℂ) * ψ a := by
  have hz2 : (ψ a) ^ 2 = 1 := xkf_mem_psi_sq p b k ψ hψb ha
  calc
    (∑ j ∈ Finset.range k, (ψ ^ (1 + 2 * j)) a)
        = ∑ j ∈ Finset.range k, ψ a := by
          apply Finset.sum_congr rfl
          intro j _hj
          calc
            (ψ ^ (1 + 2 * j)) a = (ψ a) ^ (1 + 2 * j) :=
              MulChar.pow_apply' ψ (xkf_exp_ne_zero j) a
            _ = ψ a := xkf_odd_pow_eq_self hz2 j
    _ = (k : ℂ) * ψ a := by
          rw [Finset.sum_const, Finset.card_range]
          simp [nsmul_eq_mul]

/-- **(Шаг 3, вне H)** Σ_{j<k} (ψ^{1+2j})(a) = 0 для a ∉ H, a ≠ 0:
q := (ψ a)² ≠ 1 (hψker: ядро ψ² = H), q^k = (ψ a)^{2k} = 1 (порядок ψ = 2k)
⟹ геометрическая сумма равна 0, и ψ(a)·Σ_j q^j = 0. -/
lemma xkf_char_sum_not_mem (p b k : ℕ) [Fact p.Prime] (hk : 1 ≤ k)
    (ψ : MulChar (ZMod p) ℂ)
    (hψker : ∀ a : ZMod p, (ψ ^ 2) a = 1 ↔ a ∈ xkf_Himg k p b)
    (hψord : orderOf ψ = 2 * k)
    {a : ZMod p} (ha0 : a ≠ 0) (ha : a ∉ xkf_Himg k p b) :
    (∑ j ∈ Finset.range k, (ψ ^ (1 + 2 * j)) a) = 0 := by
  have hn2 : ¬ (ψ ^ 2) a = 1 := by
    intro h
    exact ha ((hψker a).mp h)
  have hq : (ψ a) ^ 2 ≠ 1 := by
    intro hq1
    apply hn2
    rw [MulChar.pow_apply' ψ (by norm_num : (2 : ℕ) ≠ 0) a]
    exact hq1
  have hqk : ((ψ a) ^ 2) ^ k = 1 := by
    calc
      ((ψ a) ^ 2) ^ k = (ψ a) ^ (2 * k) := by rw [pow_mul]
      _ = (ψ ^ (2 * k)) a := (MulChar.pow_apply' ψ (xkf_two_mul_ne_zero hk) a).symm
      _ = 1 := by
            have hp1 : ψ ^ (2 * k) = 1 := by
              simpa [hψord] using (pow_orderOf_eq_one (x := ψ))
            have hval : (ψ ^ (2 * k)) a = (1 : MulChar (ZMod p) ℂ) a :=
              congrArg (fun χ : MulChar (ZMod p) ℂ => χ a) hp1
            rw [hval]
            change MulChar.trivial (ZMod p) ℂ a = 1
            rw [MulChar.trivial_apply]
            simp [ha0]
  have hsum0 : (∑ j ∈ Finset.range k, ((ψ a) ^ 2) ^ j) = 0 :=
    xkf_geom_sum_zero (k := k) (q := (ψ a) ^ 2) hq hqk
  calc
    (∑ j ∈ Finset.range k, (ψ ^ (1 + 2 * j)) a)
        = ∑ j ∈ Finset.range k, (ψ a) ^ (1 + 2 * j) := by
          apply Finset.sum_congr rfl
          intro j _hj
          exact MulChar.pow_apply' ψ (xkf_exp_ne_zero j) a
    _ = ∑ j ∈ Finset.range k, (ψ a) * ((ψ a) ^ 2) ^ j := by
          apply Finset.sum_congr rfl
          intro j _hj
          exact xkf_odd_pow_split (ψ a) j
    _ = (ψ a) * (∑ j ∈ Finset.range k, ((ψ a) ^ 2) ^ j) := by
          rw [Finset.mul_sum]
    _ = 0 := by rw [hsum0]; ring

-- ============================================================
-- 5. ШАГ 4–5: Sψk = k·S_H,ψ и Фубини Sψk = p·Σ_j B₁,ψ^{1+2j}
-- ============================================================

/-- **(Шаги 3–5)** Sψk := Σ_a (Σ_{j<k} ψ(a)^{1+2j})·a.val = k·S_H,ψ:
разбиение Σ_a на a ∈ H (вклад k·ψ(a)·a.val) и дополнение (вклад 0:
a = 0 — val = 0; a ≠ 0 — xkf_char_sum_not_mem). -/
theorem xkf_Sψk_eq_k_mul_SHimg (k p b : ℕ) [Fact p.Prime] (hk : 1 ≤ k)
    (ψ : MulChar (ZMod p) ℂ) (hψb : ψ (b : ZMod p) = -1)
    (hψker : ∀ a : ZMod p, (ψ ^ 2) a = 1 ↔ a ∈ xkf_Himg k p b)
    (hψord : orderOf ψ = 2 * k) :
    xkf_Sψk k p ψ = (k : ℂ) * xkf_SHimg k p b ψ := by
  classical
  unfold xkf_Sψk
  have hsplit (F : ZMod p → ℂ) :
      (∑ a : ZMod p, F a) =
        (∑ a ∈ xkf_Himg k p b, F a)
          + ∑ a ∈ (Finset.univ.filter (fun a : ZMod p => a ∉ xkf_Himg k p b)), F a := by
    exact XAltHalf.xah_sum_split p (xkf_Himg k p b) F
  have hH : (∑ a ∈ xkf_Himg k p b,
        (∑ j ∈ Finset.range k, (ψ ^ (1 + 2 * j)) a) * (a.val : ℂ))
      = (k : ℂ) * xkf_SHimg k p b ψ := by
    calc
      (∑ a ∈ xkf_Himg k p b,
            (∑ j ∈ Finset.range k, (ψ ^ (1 + 2 * j)) a) * (a.val : ℂ))
          = ∑ a ∈ xkf_Himg k p b, (k : ℂ) * (ψ a * (a.val : ℂ)) := by
            apply Finset.sum_congr rfl
            intro a ha
            rw [xkf_char_sum_mem p b k ψ hψb ha]
            ring
      _ = (k : ℂ) * (∑ a ∈ xkf_Himg k p b, ψ a * (a.val : ℂ)) := by
            rw [Finset.mul_sum]
      _ = (k : ℂ) * xkf_SHimg k p b ψ := by rfl
  have hC : (∑ a ∈ (Finset.univ.filter (fun a : ZMod p => a ∉ xkf_Himg k p b)),
        (∑ j ∈ Finset.range k, (ψ ^ (1 + 2 * j)) a) * (a.val : ℂ)) = 0 := by
    rw [Finset.sum_eq_zero]
    intro a ha
    have haC : a ∉ xkf_Himg k p b := (Finset.mem_filter.mp ha).2
    by_cases ha0 : a = 0
    · subst a
      simp
    · rw [xkf_char_sum_not_mem p b k hk ψ hψker hψord ha0 haC]
      ring
  calc
    (∑ a : ZMod p, (∑ j ∈ Finset.range k, (ψ ^ (1 + 2 * j)) a) * (a.val : ℂ))
        = (∑ a ∈ xkf_Himg k p b,
              (∑ j ∈ Finset.range k, (ψ ^ (1 + 2 * j)) a) * (a.val : ℂ))
          + ∑ a ∈ (Finset.univ.filter (fun a : ZMod p => a ∉ xkf_Himg k p b)),
              (∑ j ∈ Finset.range k, (ψ ^ (1 + 2 * j)) a) * (a.val : ℂ) :=
            hsplit (fun a : ZMod p =>
              (∑ j ∈ Finset.range k, (ψ ^ (1 + 2 * j)) a) * (a.val : ℂ))
    _ = (k : ℂ) * xkf_SHimg k p b ψ + 0 := by rw [hH, hC]
    _ = (k : ℂ) * xkf_SHimg k p b ψ := by ring

/-- S_all,χ = p·B₁,χ. -/
lemma xkf_sall_eq_p_mul_B1 (p : ℕ) [Fact p.Prime] (χ : MulChar (ZMod p) ℂ) :
    xkn_Sall p χ = (p : ℂ) * xkn_B1 p χ := by
  unfold xkn_Sall xkn_B1
  have hpz : (p : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.Prime.ne_zero (Fact.out : p.Prime))
  rw [← mul_assoc, mul_inv_cancel₀ hpz, one_mul]

/-- **(Шаг 5: Фубини)** Sψk = p·Σ_{j<k} B₁,ψ^{1+2j}: перестановка сумм
Σ_a Σ_j = Σ_j Σ_a и S_all,χ = p·B₁,χ для χ = ψ^{1+2j}. -/
theorem xkf_Sψk_eq_p_mul_sum_B1 (p k : ℕ) [Fact p.Prime] (ψ : MulChar (ZMod p) ℂ) :
    xkf_Sψk k p ψ =
      (p : ℂ) * (∑ j ∈ Finset.range k, xkn_B1 p (ψ ^ (1 + 2 * j))) := by
  have hsw : (∑ a : ZMod p, ∑ j ∈ Finset.range k,
        (ψ ^ (1 + 2 * j)) a * (a.val : ℂ))
      = ∑ j ∈ Finset.range k, (∑ a : ZMod p,
          (ψ ^ (1 + 2 * j)) a * (a.val : ℂ)) := by
    simpa using (Finset.sum_comm (s := (Finset.univ : Finset (ZMod p)))
      (t := Finset.range k)
      (f := fun a : ZMod p => fun j : ℕ =>
        (ψ ^ (1 + 2 * j)) a * (a.val : ℂ)))
  calc
    xkf_Sψk k p ψ
        = ∑ a : ZMod p, (∑ j ∈ Finset.range k,
            (ψ ^ (1 + 2 * j)) a * (a.val : ℂ)) := by
          unfold xkf_Sψk
          apply Finset.sum_congr rfl
          intro a _ha
          rw [Finset.sum_mul]
    _ = ∑ j ∈ Finset.range k, (∑ a : ZMod p,
          (ψ ^ (1 + 2 * j)) a * (a.val : ℂ)) := hsw
    _ = ∑ j ∈ Finset.range k, xkn_Sall p (ψ ^ (1 + 2 * j)) := by rfl
    _ = ∑ j ∈ Finset.range k, (p : ℂ) * xkn_B1 p (ψ ^ (1 + 2 * j)) := by
          apply Finset.sum_congr rfl
          intro j _hj
          exact xkf_sall_eq_p_mul_B1 p (ψ ^ (1 + 2 * j))
    _ = (p : ℂ) * (∑ j ∈ Finset.range k, xkn_B1 p (ψ ^ (1 + 2 * j))) := by
          rw [Finset.mul_sum]

-- ============================================================
-- 6. ШАГ 6 (ФИНАЛ): kn_main — (1/k)-теорема DFT-3
-- ============================================================

/-- **(ФИНАЛ DFT-3, ОБЩАЯ (1/k)-теорема для произвольного k)**: для k-го
рептенда 1/p (ord_p(b) = T = (p−1)/k, T чётно, 1 ≤ k, k | p−1) и комплексного
характера ψ ПОРЯДКА 2k (hψord) с ψ(b) = −1 (hψb) и ядром ψ² равным подгруппе
остатков (hψker: (ψ²)(a) = 1 ⟺ a ∈ {r_i}):

    X_k = Σ_{i<T} (−1)^i·d_i = ((b+1:ℕ):ℂ)·((k:ℂ)⁻¹)·Σ_{j<k} B₁,ψ^{1+2j},
    B₁,χ = (1/p)·Σ_a χ(a)·a.val.

(Это — реестровая форма DFT-3  X = (1/k)·Σ_j B₁,ψ^{1+2j}·(b − ψ(b)^{1+2j})
с ψ(b)^{1+2j} = −1:  b − (−1) = b+1.)
Цепочка: p·X = (b+1)·S_H (XAltKn.kn_convolve); S_H = S_H,ψ (xkf_SHimg_eq_SH);
k·S_H,ψ = Sψk (xkf_Sψk_eq_k_mul_SHimg); Sψk = p·Σ_j B₁,ψ^{1+2j}
(xkf_Sψk_eq_p_mul_sum_B1). -/
theorem kn_main (k p b : ℕ) [Fact p.Prime] (hk : 1 ≤ k) (hkp : k ∣ p - 1)
    (hT : Even (XAltKn.xkn_T p k))
    (hord : orderOf (b : ZMod p) = (p - 1) / k)
    (ψ : MulChar (ZMod p) ℂ) (hψb : ψ (b : ZMod p) = -1)
    (hψker : ∀ a : ZMod p, (ψ ^ 2) a = 1 ↔ a ∈ xkf_Himg k p b)
    (hψord : orderOf ψ = 2 * k) :
    (XAltKn.xkn_X k p b : ℂ) =
      ((b + 1 : ℕ) : ℂ) * ((k : ℂ)⁻¹) *
        (∑ j ∈ Finset.range k, xkn_B1 p (ψ ^ (1 + 2 * j))) := by
  have hpz : (p : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.Prime.ne_zero (Fact.out : p.Prime))
  have hkz : (k : ℂ) ≠ 0 := by
    have hk0 : k ≠ 0 := by omega
    exact_mod_cast hk0
  have h1 : (p : ℂ) * (XAltKn.xkn_X k p b : ℂ) =
      ((b + 1 : ℕ) : ℂ) * (XAltKn.xkn_SH k p b : ℂ) := by
    exact_mod_cast (XAltKn.kn_convolve k p b hk hkp hT hord)
  have hSH : xkf_SHimg k p b ψ = (XAltKn.xkn_SH k p b : ℂ) :=
    xkf_SHimg_eq_SH k p b hk hkp hord ψ hψb
  have hSk : xkf_Sψk k p ψ = (k : ℂ) * xkf_SHimg k p b ψ :=
    xkf_Sψk_eq_k_mul_SHimg k p b hk ψ hψb hψker hψord
  have hFu : xkf_Sψk k p ψ =
      (p : ℂ) * (∑ j ∈ Finset.range k, xkn_B1 p (ψ ^ (1 + 2 * j))) :=
    xkf_Sψk_eq_p_mul_sum_B1 p k ψ
  have hSk' : xkf_SHimg k p b ψ = (k : ℂ)⁻¹ * xkf_Sψk k p ψ := by
    rw [hSk]
    field_simp [hkz]
  have hM : (p : ℂ) * (XAltKn.xkn_X k p b : ℂ) =
      (p : ℂ) * ((((b + 1 : ℕ) : ℂ) * ((k : ℂ)⁻¹)) *
        (∑ j ∈ Finset.range k, xkn_B1 p (ψ ^ (1 + 2 * j)))) := by
    calc
      (p : ℂ) * (XAltKn.xkn_X k p b : ℂ)
          = ((b + 1 : ℕ) : ℂ) * (XAltKn.xkn_SH k p b : ℂ) := h1
      _ = ((b + 1 : ℕ) : ℂ) * xkf_SHimg k p b ψ := by rw [← hSH]
      _ = ((b + 1 : ℕ) : ℂ) * ((k : ℂ)⁻¹ * xkf_Sψk k p ψ) := by rw [hSk']
      _ = ((b + 1 : ℕ) : ℂ) * ((k : ℂ)⁻¹ *
            ((p : ℂ) * (∑ j ∈ Finset.range k,
              xkn_B1 p (ψ ^ (1 + 2 * j))))) := by rw [hFu]
      _ = (p : ℂ) * ((((b + 1 : ℕ) : ℂ) * ((k : ℂ)⁻¹)) *
            (∑ j ∈ Finset.range k, xkn_B1 p (ψ ^ (1 + 2 * j)))) := by ring
  have hX : (XAltKn.xkn_X k p b : ℂ) =
      (((b + 1 : ℕ) : ℂ) * ((k : ℂ)⁻¹)) *
        (∑ j ∈ Finset.range k, xkn_B1 p (ψ ^ (1 + 2 * j))) :=
    mul_left_cancel₀ hpz hM
  exact hX

-- ============================================================
-- 7. СВИДЕТЕЛЬ k = 5 (p = 11, b = 10): T = 2 (новое k = 5, вне x_alt_kn)
-- ============================================================

instance xkf_instPrime11 : Fact (Nat.Prime 11) := ⟨by norm_num⟩

/-- Чётность T для (k = 5, p = 11): T = (11−1)/5 = 2 = 1 + 1. -/
lemma xkf_Even_T_11_5 : Even (XAltKn.xkn_T 11 5) := by
  unfold XAltKn.xkn_T
  exact ⟨1, by norm_num⟩

/-- ord_11(10) = 2: 10² = 1, а 10^1 ≠ 1 (mod 11). -/
lemma xkf_hord_11_10 : orderOf (10 : ZMod 11) = 2 := by
  refine XAltKn.xkn_orderOf_eq_of_pow (p := 11) (b := 10) (N := 2) (by norm_num) ?_ ?_
  · decide
  · intro d hd hlt
    have hle : d ≤ 2 := Nat.le_of_dvd (by norm_num : (0 : ℕ) < 2) hd
    have hcases : d = 0 ∨ d = 1 := by omega
    rcases hcases with hd0 | hd1
    · subst d
      norm_num at hd
    · subst d
      decide

/-- Свидетель (k = 5, p = 11, b = 10): T = 2, X_5 = Σ_{i<2} (−1)^i·d_i = −9
(период 1/11 в базе 10: 09: цифры 0, 9). -/
example : XAltKn.xkn_X 5 11 10 = -9 := by
  native_decide

/-- Свидетель S_H(11, 10) = 1 − 10 = −9. -/
example : XAltKn.xkn_SH 5 11 10 = -9 := by
  native_decide

/-- Применение kn_convolve (k = 5, p = 11, b = 10): 11·X_5 = 11·S_H. -/
example : (11 : ℤ) * XAltKn.xkn_X 5 11 10 = (11 : ℤ) * XAltKn.xkn_SH 5 11 10 := by
  exact XAltKn.kn_convolve 5 11 10 (by norm_num) (by norm_num) xkf_Even_T_11_5 xkf_hord_11_10

-- ============================================================
-- 8. ПЛАН СНЯТИЯ hψker (НЕ доказано в этом файле — требует цикличности)
-- ============================================================
/-!
План (для будущего файла; 0 sorry — здесь только формулировка-комментарий):

ker(ψ²) = H:  (ψ²)(a) = 1 ⟺ a ∈ H = {r_i} для всех a : ZMod p.
(a) H ⊆ ker: a = r_i ⟹ ψ(a) = ψ(b)^i = (−1)^i ⟹ (ψ²)(a) = 1 — уже доказано
    (xkf_mem_psi_sq + pow_apply').
(b) ker ⊆ H: пусть a ≠ 0 (случай 0: (ψ²)(0) = 0 ≠ 1, 0 ∉ H — xah-леммы
    xah_zero_not_mem_Himg-типа), a = g^i для генератора g единиц
    (ZMod.isCyclic_units_prime (Fact.out : p.Prime) ⟹ IsCyclic.exists_generator).
    b = g^{k·e'} (порядок b = T = (p−1)/k: выразить b через g и показать
    делимость показателя на k: orderOf (g^e) = (p−1)/gcd(p−1,e) = (p−1)/k
    ⟹ gcd(p−1,e) = k — арифметика ℕ).
    ψ(g) =: ζ, порядок ζ = 2k (ψ(g) имеет тот же порядок: если бы (ψ(g))^m = 1,
    m < 2k, то ψ^m тривиален на ⟨g⟩ = все единицы ⟹ ψ^m = 1 ⟹ 2k | m).
    (ψ²)(a) = ψ(a)² = ζ^{2si} = 1 ⟺ 2k | 2si ⟺ k | si ⟺ k | i (gcd(s,k) = 1,
    т.к. порядок ζ^{2s} равен k) ⟺ a ∈ ⟨g^k⟩ = ⟨b⟩ = H.
  Ключевые кирпичи mathlib: ZMod.isCyclic_units_prime, IsCyclic.exists_generator,
  MulChar.eq_iff (равенство характеров по генератору), Subgroup.zpowers,
  orderOf-арифметика, ZMod.card_units.
-/

-- ============================================================
-- 9. СНЯТИЕ ГИПОТЕЗЫ hψker: ker(ψ²) = H из цикличности (ZMod p)ˣ
-- ============================================================
/-!
(Добавлено 08.09.2026, M3.) Реализация плана раздела 8. МАТЕМАТИКА:
  G = (ZMod p)ˣ циклическая: g — генератор (IsCyclic.exists_generator),
  orderOf (g : ZMod p) = p−1 (xknf_gen_order_monoid, xah11-паттерн).
  T := xkn_T p k = (p−1)/k, Himg = {r_i : i < T} = {b^i : i < T} — подгруппа ⟨b⟩.
  Доказываем равенство Finset'ов Himg = A := {g^{k·j} : j < T}:
    • b = g^{n0} (b — единица: zpowers-членство генератора, int→nat);
      k | n0: b^T = g^{n0·T} = 1 и orderOf g = p−1 = k·T ⟹ k·T | n0·T
      ⟹ (сокращение на T) k | n0 ⟹ b = (g^k)^{m0} ⟹ {b^i} ⊆ A
      (показатель m0·i редуцируется по mod T: (g^k)^T = 1);
    • |Himg| = T (xkf_cast_injOn), |A| = T (инъективность j ↦ g^{k·j} на
      j < T: orderOf g = p−1 и k·j < k·T = p−1 + ModEq.eq_of_lt_of_lt)
      ⟹ равенство (Finset.eq_of_subset_of_card_le).
  Порядок значения на генераторе: orderOf (ψ(g : ZMod p)) = orderOf ψ = 2k
  (z^m = 1 ⟺ ψ^m = 1 на генераторе — MulChar.eq_iff: xknf_psi_gen_order).
  ker ⊆ H: (ψ²)(a) = 1, a ≠ 0 (ψ(0) = 0), a = g^n (xknf_unit_pow_rep),
  ζ := ψ(g): (ψa)² = (ζ^n)² = ζ^{2n} = 1 ⟹ 2k | 2n ⟹ k | n ⟹ a = (g^k)^m
  ⟹ a = (g^k)^r, r < T (редукция mod T) ⟹ a ∈ A = Himg.
  H ⊆ ker: a ∈ Himg ⟹ (ψa)² = 1 (xkf_mem_psi_sq: ψ(r_i) = (−1)^i).
  0-случай: (ψ²)(0) = 0 ≠ 1, 0 ∉ Himg (b^i ≠ 0).
  ИТОГ: kn_main_ker — hψker-вывод; kn_main_clean — kn_main без hψker.
0 sorry/axiom/admit. Только полные имена.
-/

set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

/-- Порядок генератора g в группе единиц равен p−1. -/
lemma xknf_gen_order (p : ℕ) [Fact p.Prime] {g : (ZMod p)ˣ}
    (hg : ∀ x : (ZMod p)ˣ, x ∈ Subgroup.zpowers g) : orderOf g = p - 1 := by
  rw [orderOf_eq_card_of_forall_mem_zpowers hg]
  rw [Nat.card_eq_fintype_card]
  exact ZMod.card_units p

/-- Порядок (g : ZMod p) в моноиде поля равен p−1. -/
lemma xknf_gen_order_monoid (p : ℕ) [Fact p.Prime] {g : (ZMod p)ˣ}
    (hg : ∀ x : (ZMod p)ˣ, x ∈ Subgroup.zpowers g) : orderOf (g : ZMod p) = p - 1 := by
  rw [orderOf_units]
  exact xknf_gen_order p hg

/-- Значение единичного характера на единице: (1-характер)(g) = 1. -/
lemma xknf_trivial_val (p : ℕ) [Fact p.Prime] (g : (ZMod p)ˣ) :
    (1 : MulChar (ZMod p) ℂ) (g : ZMod p) = 1 := by
  change MulChar.trivial (ZMod p) ℂ (g : ZMod p) = 1
  rw [MulChar.trivial_apply]
  have hgne : (g : ZMod p) ≠ 0 := (isUnit_iff_ne_zero).mp ⟨g, rfl⟩
  simp [hgne]

/-- Порядок значения характера на генераторе: orderOf (ψ (g : ZMod p)) = orderOf ψ
(характер определяется значением на генераторе: z^m = 1 ⟹ ψ^m = 1 по MulChar.eq_iff). -/
lemma xknf_psi_gen_order (p k : ℕ) [Fact p.Prime] {g : (ZMod p)ˣ}
    (hg : ∀ x : (ZMod p)ˣ, x ∈ Subgroup.zpowers g) (ψ : MulChar (ZMod p) ℂ)
    (hψord : orderOf ψ = 2 * k) : orderOf (ψ (g : ZMod p)) = 2 * k := by
  have hz2k : (ψ (g : ZMod p)) ^ (2 * k) = 1 := by
    have hp1 : ψ ^ (2 * k) = 1 := by
      simpa [hψord] using (pow_orderOf_eq_one (x := ψ))
    calc
      (ψ (g : ZMod p)) ^ (2 * k) = (ψ ^ (2 * k)) (g : ZMod p) :=
        (MulChar.pow_apply_coe ψ (2 * k) g).symm
      _ = 1 := by
        rw [hp1]
        exact xknf_trivial_val p g
  have hA : orderOf (ψ (g : ZMod p)) ∣ 2 * k :=
    (orderOf_dvd_iff_pow_eq_one (x := ψ (g : ZMod p))).mpr hz2k
  let m : ℕ := orderOf (ψ (g : ZMod p))
  have hB : 2 * k ∣ m := by
    have hzm : (ψ (g : ZMod p)) ^ m = 1 := by
      dsimp [m]
      exact pow_orderOf_eq_one (x := ψ (g : ZMod p))
    have hmain : (ψ ^ m) (g : ZMod p) = (1 : MulChar (ZMod p) ℂ) (g : ZMod p) := by
      calc
        (ψ ^ m) (g : ZMod p) = (ψ (g : ZMod p)) ^ m := MulChar.pow_apply_coe ψ m g
        _ = 1 := hzm
        _ = (1 : MulChar (ZMod p) ℂ) (g : ZMod p) := (xknf_trivial_val p g).symm
    have hψm : ψ ^ m = 1 := by
      exact (MulChar.eq_iff (R := ZMod p) (R' := ℂ) hg (ψ ^ m)
        (1 : MulChar (ZMod p) ℂ)).mpr hmain
    have hd : orderOf ψ ∣ m := (orderOf_dvd_iff_pow_eq_one (x := ψ)).mpr hψm
    simpa [hψord] using hd
  exact Nat.dvd_antisymm hA (by simpa [m] using hB)

/-- Представление степенями генератора: каждая единица x (как элемент ZMod p)
есть натуральная степень (g : ZMod p)^n (перевод ℤ-показателя zpowers-членства
в натуральный: положительный — напрямую, отрицательный — через g⁻¹ = g^{p−2}). -/
lemma xknf_unit_pow_rep (p : ℕ) [Fact p.Prime] {g : (ZMod p)ˣ}
    (hg : ∀ x : (ZMod p)ˣ, x ∈ Subgroup.zpowers g) (x : (ZMod p)ˣ) :
    ∃ n : ℕ, (x : ZMod p) = (g : ZMod p) ^ n := by
  rcases hg x with ⟨m, hm⟩
  rcases Int.eq_nat_or_neg m with ⟨t, mt | mt⟩
  · subst m
    refine ⟨t, ?_⟩
    calc
      (x : ZMod p) = ((g ^ (t : ℤ) : (ZMod p)ˣ) : ZMod p) := by rw [← hm]
      _ = (g : ZMod p) ^ t := by
        rw [zpow_natCast]
        exact Units.val_pow_eq_pow_val (a := g) (n := t)
  · subst m
    have hgord : orderOf g = p - 1 := xknf_gen_order p hg
    refine ⟨(p - 2) * t, ?_⟩
    have hgt : g ^ (p - 1) = 1 := by
      simpa [hgord] using (pow_orderOf_eq_one (x := g))
    have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    have hginv : g⁻¹ = g ^ (p - 2) := by
      apply inv_eq_of_mul_eq_one_right
      calc
        g * g ^ (p - 2) = g ^ 1 * g ^ (p - 2) := by rw [pow_one]
        _ = g ^ (1 + (p - 2)) := by rw [pow_add]
        _ = g ^ (p - 1) := by congr 1; omega
        _ = 1 := hgt
    calc
      (x : ZMod p) = ((g ^ (-(t : ℤ)) : (ZMod p)ˣ) : ZMod p) := by rw [← hm]
      _ = (g : ZMod p) ^ ((p - 2) * t) := by
        have hgu : g ^ (-(t : ℤ)) = g ^ ((p - 2) * t) := by
          calc
            g ^ (-(t : ℤ)) = (g ^ t)⁻¹ := by rw [zpow_neg, zpow_natCast]
            _ = (g⁻¹) ^ t := (inv_pow g t).symm
            _ = (g ^ (p - 2)) ^ t := by rw [hginv]
            _ = g ^ ((p - 2) * t) := by rw [pow_mul]
        rw [hgu]
        exact Units.val_pow_eq_pow_val (a := g) (n := (p - 2) * t)

/-- Редукция показателя по модулю T при x^T = 1: x^m = x^{m % T}. -/
lemma xknf_pow_mod {M : Type*} [Monoid M] (x : M) (T m : ℕ) (hT : x ^ T = 1) :
    x ^ m = x ^ (m % T) := by
  calc
    x ^ m = x ^ ((m / T) * T + m % T) := by
      congr 1
      calc
        m = T * (m / T) + m % T := (Nat.div_add_mod m T).symm
        _ = (m / T) * T + m % T := by rw [Nat.mul_comm]
    _ = x ^ ((m / T) * T) * x ^ (m % T) := by rw [pow_add]
    _ = 1 * x ^ (m % T) := by
      congr 1
      calc
        x ^ ((m / T) * T) = x ^ (T * (m / T)) := by congr 1; exact Nat.mul_comm (m / T) T
        _ = (x ^ T) ^ (m / T) := pow_mul x T (m / T)
        _ = 1 ^ (m / T) := by rw [hT]
        _ = 1 := by simp
    _ = x ^ (m % T) := by simp

/-- A := {g^{k·j} : j < T} — «g^k-подгруппа» в виде Finset'а степеней ZMod p. -/
def xknf_gen_sub (p k : ℕ) (g : (ZMod p)ˣ) : Finset (ZMod p) :=
  (Finset.range (XAltKn.xkn_T p k)).image (fun j : ℕ => (g : ZMod p) ^ (k * j))

/-- (b : ZMod p) ≠ 0: b^T = 1 и T > 0 (порядок b равен T = (p−1)/k). -/
lemma xknf_b_ne_zero (p b k : ℕ) [Fact p.Prime] (hk : 1 ≤ k) (hkp : k ∣ p - 1)
    (hord : orderOf (b : ZMod p) = (p - 1) / k) : (b : ZMod p) ≠ 0 := by
  have hTpos : 0 < XAltKn.xkn_T p k := XAltKn.xkn_T_pos p k hk hkp
  intro hz
  have hbT : (b : ZMod p) ^ XAltKn.xkn_T p k = 1 := by
    simpa [XAltKn.xkn_T, hord] using (pow_orderOf_eq_one (x := (b : ZMod p)))
  rw [hz] at hbT
  rw [zero_pow (ne_of_gt hTpos)] at hbT
  haveI : Fact (1 < p) := ⟨Nat.Prime.one_lt (Fact.out : p.Prime)⟩
  exact one_ne_zero hbT.symm

/-- 0 ∉ Himg: все r_i = b^i ≠ 0 (b ≠ 0). -/
lemma xknf_zero_not_mem_Himg (p b k : ℕ) [Fact p.Prime] (hk : 1 ≤ k) (hkp : k ∣ p - 1)
    (hord : orderOf (b : ZMod p) = (p - 1) / k) : (0 : ZMod p) ∉ xkf_Himg k p b := by
  intro hz
  rcases Finset.mem_image.mp hz with ⟨i, _hi, hfi⟩
  have hpow : (b : ZMod p) ^ i ≠ 0 := pow_ne_zero i (xknf_b_ne_zero p b k hk hkp hord)
  apply hpow
  calc
    (b : ZMod p) ^ i = ((ConvS3Real.r3_r p b i : ℕ) : ZMod p) :=
      (XAltKn.xkn_r_class p b i).symm
    _ = 0 := hfi

/-- |Himg| = T: инъективность i ↦ r_i на range T (xkf_cast_injOn). -/
lemma xknf_Himg_card (p b k : ℕ) [Fact p.Prime] (hk : 1 ≤ k) (hkp : k ∣ p - 1)
    (hord : orderOf (b : ZMod p) = (p - 1) / k) :
    (xkf_Himg k p b).card = XAltKn.xkn_T p k := by
  classical
  unfold xkf_Himg
  rw [Finset.card_image_of_injOn (xkf_cast_injOn p b k hk hkp hord)]
  exact Finset.card_range (XAltKn.xkn_T p k)

/-- (g^k)^T = 1: (g^k)^T = g^{k·T} = g^{p−1} = 1 (orderOf (g : ZMod p) = p−1,
k·T = p−1 из k | p−1). -/
lemma xknf_gk_pow_T (p k : ℕ) [Fact p.Prime] (hkp : k ∣ p - 1)
    {g : (ZMod p)ˣ} (hg : ∀ x : (ZMod p)ˣ, x ∈ Subgroup.zpowers g) :
    ((g : ZMod p) ^ k) ^ XAltKn.xkn_T p k = 1 := by
  have hgord : orderOf (g : ZMod p) = p - 1 := xknf_gen_order_monoid p hg
  have hTk : XAltKn.xkn_T p k * k = p - 1 := by
    unfold XAltKn.xkn_T
    exact Nat.div_mul_cancel hkp
  calc
    ((g : ZMod p) ^ k) ^ XAltKn.xkn_T p k = (g : ZMod p) ^ (k * XAltKn.xkn_T p k) :=
      (pow_mul (g : ZMod p) k (XAltKn.xkn_T p k)).symm
    _ = (g : ZMod p) ^ (p - 1) := by
      congr 1
      rw [Nat.mul_comm]
      exact hTk
    _ = 1 := by
      simpa [hgord] using (pow_orderOf_eq_one (x := (g : ZMod p)))

/-- |A| = T: инъективность j ↦ (g : ZMod p)^{k·j} на j < T (orderOf g = p−1,
k·j < k·T = p−1, pow_eq_pow_iff_modEq + ModEq.eq_of_lt_of_lt). -/
lemma xknf_gen_sub_card (p k : ℕ) [Fact p.Prime] (hk : 1 ≤ k) (hkp : k ∣ p - 1)
    {g : (ZMod p)ˣ} (hg : ∀ x : (ZMod p)ˣ, x ∈ Subgroup.zpowers g) :
    (xknf_gen_sub p k g).card = XAltKn.xkn_T p k := by
  classical
  unfold xknf_gen_sub
  rw [Finset.card_image_of_injOn]
  · exact Finset.card_range (XAltKn.xkn_T p k)
  · intro i hi j hj h
    have hgord : orderOf (g : ZMod p) = p - 1 := xknf_gen_order_monoid p hg
    have hfin : IsOfFinOrder (g : ZMod p) := by
      rw [← orderOf_pos_iff, hgord]
      have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
      omega
    have hcong : k * i ≡ k * j [MOD p - 1] := by
      simpa [hgord] using ((hfin.pow_eq_pow_iff_modEq).mp h)
    have hb1 : k * i < p - 1 := by
      have hi' : i < XAltKn.xkn_T p k := by simpa using hi
      have hlt : k * i < k * XAltKn.xkn_T p k :=
        Nat.mul_lt_mul_of_pos_left hi' (by omega : k > 0)
      have hTk : XAltKn.xkn_T p k * k = p - 1 := by
        unfold XAltKn.xkn_T
        exact Nat.div_mul_cancel hkp
      rwa [Nat.mul_comm k (XAltKn.xkn_T p k), hTk] at hlt
    have hb2 : k * j < p - 1 := by
      have hj' : j < XAltKn.xkn_T p k := by simpa using hj
      have hlt : k * j < k * XAltKn.xkn_T p k :=
        Nat.mul_lt_mul_of_pos_left hj' (by omega : k > 0)
      have hTk : XAltKn.xkn_T p k * k = p - 1 := by
        unfold XAltKn.xkn_T
        exact Nat.div_mul_cancel hkp
      rwa [Nat.mul_comm k (XAltKn.xkn_T p k), hTk] at hlt
    have heq : k * i = k * j := Nat.ModEq.eq_of_lt_of_lt hcong hb1 hb2
    exact Nat.mul_left_cancel (by omega : 0 < k) heq

/-- Himg ⊆ A: b = g^{n0} (zpowers), k | n0 (b^T = g^{n0·T} = 1, p−1 = k·T | n0·T
⟹ сокращение на T), b = (g^k)^{m0} ⟹ b^i = (g^k)^{m0·i} = (g^k)^{(m0·i)%T} ∈ A. -/
lemma xknf_Himg_sub_gen_sub (p b k : ℕ) [Fact p.Prime] (hk : 1 ≤ k) (hkp : k ∣ p - 1)
    (hord : orderOf (b : ZMod p) = (p - 1) / k) {g : (ZMod p)ˣ}
    (hg : ∀ x : (ZMod p)ˣ, x ∈ Subgroup.zpowers g) :
    xkf_Himg k p b ⊆ xknf_gen_sub p k g := by
  classical
  intro a ha
  rcases Finset.mem_image.mp ha with ⟨i, _hi, hfi⟩
  have hTpos : 0 < XAltKn.xkn_T p k := XAltKn.xkn_T_pos p k hk hkp
  have hbne : (b : ZMod p) ≠ 0 := xknf_b_ne_zero p b k hk hkp hord
  rcases xknf_unit_pow_rep p hg (Units.mk0 (b : ZMod p) hbne) with ⟨n0, hn0⟩
  have hn0' : (b : ZMod p) = (g : ZMod p) ^ n0 := by simpa using hn0
  have hkn0 : k ∣ n0 := by
    have hbT : (b : ZMod p) ^ XAltKn.xkn_T p k = 1 := by
      simpa [XAltKn.xkn_T, hord] using (pow_orderOf_eq_one (x := (b : ZMod p)))
    have hpowT : (g : ZMod p) ^ (n0 * XAltKn.xkn_T p k) = 1 := by
      have h1 : ((g : ZMod p) ^ n0) ^ XAltKn.xkn_T p k = 1 := by
        rwa [hn0'] at hbT
      simpa [pow_mul] using h1
    have hd : p - 1 ∣ n0 * XAltKn.xkn_T p k := by
      have hd0 : orderOf (g : ZMod p) ∣ n0 * XAltKn.xkn_T p k :=
        (orderOf_dvd_iff_pow_eq_one (x := (g : ZMod p))).mpr hpowT
      rwa [xknf_gen_order_monoid p hg] at hd0
    have hTk : XAltKn.xkn_T p k * k = p - 1 := by
      unfold XAltKn.xkn_T
      exact Nat.div_mul_cancel hkp
    have hd' : XAltKn.xkn_T p k * k ∣ XAltKn.xkn_T p k * n0 := by
      rw [← hTk] at hd
      rwa [Nat.mul_comm n0 (XAltKn.xkn_T p k)] at hd
    exact Nat.dvd_of_mul_dvd_mul_left hTpos hd'
  rcases hkn0 with ⟨m0, hm0⟩
  have hbkm : (b : ZMod p) = ((g : ZMod p) ^ k) ^ m0 := by
    calc
      (b : ZMod p) = (g : ZMod p) ^ n0 := hn0'
      _ = (g : ZMod p) ^ (k * m0) := by rw [hm0]
      _ = ((g : ZMod p) ^ k) ^ m0 := pow_mul (g : ZMod p) k m0
  have hai : a = (b : ZMod p) ^ i := by
    rw [← hfi]
    exact XAltKn.xkn_r_class p b i
  have hkT : ((g : ZMod p) ^ k) ^ XAltKn.xkn_T p k = 1 := xknf_gk_pow_T p k hkp hg
  let r : ℕ := (m0 * i) % XAltKn.xkn_T p k
  have hrlt : r < XAltKn.xkn_T p k := by
    simpa [r] using Nat.mod_lt (m0 * i) hTpos
  have hred : ((g : ZMod p) ^ k) ^ (m0 * i) = ((g : ZMod p) ^ k) ^ r := by
    simpa [r] using xknf_pow_mod ((g : ZMod p) ^ k) (XAltKn.xkn_T p k) (m0 * i) hkT
  have har : (g : ZMod p) ^ (k * r) = a := by
    calc
      (g : ZMod p) ^ (k * r) = ((g : ZMod p) ^ k) ^ r := pow_mul (g : ZMod p) k r
      _ = ((g : ZMod p) ^ k) ^ (m0 * i) := hred.symm
      _ = (((g : ZMod p) ^ k) ^ m0) ^ i := pow_mul ((g : ZMod p) ^ k) m0 i
      _ = (b : ZMod p) ^ i := by rw [hbkm]
      _ = a := hai.symm
  unfold xknf_gen_sub
  exact Finset.mem_image.mpr ⟨r, Finset.mem_range.mpr hrlt, har⟩

/-- Himg = A: включение (xknf_Himg_sub_gen_sub) + равные кардинальности T. -/
theorem xknf_Himg_eq_gen_sub (p b k : ℕ) [Fact p.Prime] (hk : 1 ≤ k) (hkp : k ∣ p - 1)
    (hord : orderOf (b : ZMod p) = (p - 1) / k) {g : (ZMod p)ˣ}
    (hg : ∀ x : (ZMod p)ˣ, x ∈ Subgroup.zpowers g) :
    xkf_Himg k p b = xknf_gen_sub p k g := by
  classical
  have hsub := xknf_Himg_sub_gen_sub p b k hk hkp hord hg
  have hcard : (xknf_gen_sub p k g).card ≤ (xkf_Himg k p b).card := by
    rw [xknf_gen_sub_card p k hk hkp hg, xknf_Himg_card p b k hk hkp hord]
  exact Finset.eq_of_subset_of_card_le hsub hcard

/-- **(hψker-вывод)** Для характера ψ ПОРЯДКА 2k (hψord) с ψ(b) = −1 (hψb) и
ord_p(b) = T = (p−1)/k (hord, 1 ≤ k, k | p−1):

    ker(ψ²) = H:  ∀ a : ZMod p,  (ψ²)(a) = 1 ⟺ a ∈ xkf_Himg k p b.

Доказательство (генератор g группы (ZMod p)ˣ): ker ⊆ H — a = g^n
(xknf_unit_pow_rep), ζ := ψ(g) с orderOf ζ = 2k (xknf_psi_gen_order):
(ψa)² = ζ^{2n} = 1 ⟹ 2k | 2n ⟹ k | n ⟹ a = (g^k)^r, r < T (xknf_pow_mod)
⟹ a ∈ A = Himg (xknf_Himg_eq_gen_sub); H ⊆ ker — xkf_mem_psi_sq;
случай a = 0: ψ(0) = 0 и 0 ∉ Himg (xknf_zero_not_mem_Himg). -/
theorem kn_main_ker (k p b : ℕ) [Fact p.Prime] (hk : 1 ≤ k) (hkp : k ∣ p - 1)
    (hord : orderOf (b : ZMod p) = (p - 1) / k) (ψ : MulChar (ZMod p) ℂ)
    (hψb : ψ (b : ZMod p) = -1) (hψord : orderOf ψ = 2 * k) :
    ∀ a : ZMod p, (ψ ^ 2) a = 1 ↔ a ∈ xkf_Himg k p b := by
  classical
  intro a
  constructor
  · intro ha1
    have ha0 : a ≠ 0 := by
      intro hz
      subst hz
      have hm : (ψ ^ 2) (0 : ZMod p) = 0 :=
        MulChar.map_nonunit (ψ ^ 2) (by simp : ¬ IsUnit (0 : ZMod p))
      rw [hm] at ha1
      exact zero_ne_one (α := ℂ) ha1
    letI : IsCyclic (ZMod p)ˣ := ZMod.isCyclic_units_prime (Fact.out : p.Prime)
    rcases IsCyclic.exists_generator (α := (ZMod p)ˣ) with ⟨g, hg⟩
    have hzord : orderOf (ψ (g : ZMod p)) = 2 * k := xknf_psi_gen_order p k hg ψ hψord
    rcases xknf_unit_pow_rep p hg (Units.mk0 a ha0) with ⟨n, hn⟩
    have han : a = (g : ZMod p) ^ n := by simpa using hn
    have hz2n : (ψ (g : ZMod p)) ^ (2 * n) = 1 := by
      calc
        (ψ (g : ZMod p)) ^ (2 * n) = ((ψ (g : ZMod p)) ^ 2) ^ n :=
          pow_mul (ψ (g : ZMod p)) 2 n
        _ = ((ψ ^ 2) (g : ZMod p)) ^ n := by
              congr 1
              exact (MulChar.pow_apply' ψ (by norm_num : (2 : ℕ) ≠ 0) (g : ZMod p)).symm
        _ = 1 := by
              calc
                ((ψ ^ 2) (g : ZMod p)) ^ n = (ψ ^ 2) ((g : ZMod p) ^ n) :=
                  (map_pow (ψ ^ 2) (g : ZMod p) n).symm
                _ = (ψ ^ 2) a := by rw [← han]
                _ = 1 := ha1
    have hdvd : 2 * k ∣ 2 * n := by
      have hd : orderOf (ψ (g : ZMod p)) ∣ 2 * n :=
        (orderOf_dvd_iff_pow_eq_one (x := ψ (g : ZMod p))).mpr hz2n
      rwa [hzord] at hd
    have hkn : k ∣ n := by
      rcases hdvd with ⟨q, hq⟩
      refine ⟨q, ?_⟩
      have hq' : 2 * n = 2 * (k * q) := by
        calc
          2 * n = (2 * k) * q := hq
          _ = 2 * (k * q) := by rw [Nat.mul_assoc]
      exact mul_left_cancel₀ (by norm_num : (2 : ℕ) ≠ 0) hq'
    rcases hkn with ⟨m, hm⟩
    have ham : a = ((g : ZMod p) ^ k) ^ m := by
      calc
        a = (g : ZMod p) ^ n := han
        _ = (g : ZMod p) ^ (k * m) := by rw [hm]
        _ = ((g : ZMod p) ^ k) ^ m := pow_mul (g : ZMod p) k m
    have hTpos : 0 < XAltKn.xkn_T p k := XAltKn.xkn_T_pos p k hk hkp
    let r : ℕ := m % XAltKn.xkn_T p k
    have hrlt : r < XAltKn.xkn_T p k := by
      simpa [r] using Nat.mod_lt m hTpos
    have hkT : ((g : ZMod p) ^ k) ^ XAltKn.xkn_T p k = 1 := xknf_gk_pow_T p k hkp hg
    have hmr : a = ((g : ZMod p) ^ k) ^ r := by
      have hred : ((g : ZMod p) ^ k) ^ m = ((g : ZMod p) ^ k) ^ (m % XAltKn.xkn_T p k) :=
        xknf_pow_mod ((g : ZMod p) ^ k) (XAltKn.xkn_T p k) m hkT
      calc
        a = ((g : ZMod p) ^ k) ^ m := ham
        _ = ((g : ZMod p) ^ k) ^ r := by simpa [r] using hred
    have hEq : xkf_Himg k p b = xknf_gen_sub p k g := xknf_Himg_eq_gen_sub p b k hk hkp hord hg
    rw [hEq]
    unfold xknf_gen_sub
    refine Finset.mem_image.mpr ⟨r, Finset.mem_range.mpr hrlt, ?_⟩
    calc
      (g : ZMod p) ^ (k * r) = ((g : ZMod p) ^ k) ^ r := pow_mul (g : ZMod p) k r
      _ = a := hmr.symm
  · intro hmem
    calc
      (ψ ^ 2) a = (ψ a) ^ 2 := MulChar.pow_apply' ψ (by norm_num : (2 : ℕ) ≠ 0) a
      _ = 1 := xkf_mem_psi_sq p b k ψ hψb hmem

/-- **(ЧИСТЫЙ ФИНАЛ DFT-3, ОБЩАЯ (1/k)-теорема для произвольного k)**: гипотеза
hψker снята — для характера ψ ПОРЯДКА 2k (hψord) с ψ(b) = −1 (hψb) и
ord_p(b) = T = (p−1)/k (hord), T чётно (hT), 1 ≤ k, k | p−1:

    X_k = Σ_{i<T} (−1)^i·d_i = ((b+1:ℕ):ℂ)·((k:ℂ)⁻¹)·Σ_{j<k} B₁,ψ^{1+2j}.

Сборка: kn_main_ker (hψker из hψord) + kn_main (разделы 2–6). -/
theorem kn_main_clean (k p b : ℕ) [Fact p.Prime] (hk : 1 ≤ k) (hkp : k ∣ p - 1)
    (hT : Even (XAltKn.xkn_T p k))
    (hord : orderOf (b : ZMod p) = (p - 1) / k)
    (ψ : MulChar (ZMod p) ℂ) (hψb : ψ (b : ZMod p) = -1)
    (hψord : orderOf ψ = 2 * k) :
    (XAltKn.xkn_X k p b : ℂ) =
      ((b + 1 : ℕ) : ℂ) * ((k : ℂ)⁻¹) *
        (∑ j ∈ Finset.range k, xkn_B1 p (ψ ^ (1 + 2 * j))) := by
  exact kn_main k p b hk hkp hT hord ψ hψb
    (kn_main_ker k p b hk hkp hord ψ hψb hψord) hψord


-- ============================================================
-- 7. (M3, B4-final) РЕЕСТРОВАЯ ФОРМА: xk_rhs И УПРОЩЕНИЕ ПРИ ψ(b) = −1
-- ============================================================

/-- (−1)^{1+2j} = −1 (в ℂ). -/
lemma xk_neg_one_pow_odd (j : ℕ) : (-1 : ℂ) ^ (1 + 2 * j) = -1 := by
  have h2j : (-1 : ℂ) ^ (2 * j) = 1 := by
    calc
      (-1 : ℂ) ^ (2 * j) = ((-1 : ℂ) ^ 2) ^ j := by rw [pow_mul]
      _ = 1 := by norm_num
  calc
    (-1 : ℂ) ^ (1 + 2 * j) = (-1 : ℂ) * (-1 : ℂ) ^ (2 * j) := by
      rw [pow_add, pow_one]
    _ = -1 := by
      rw [h2j]
      norm_num

/-- Реестровая форма RHS теоремы DFT-3 (x_alt_theorem_proof.md, theorems.md разд. IV):
(1/k)·Σ_{j<k} B₁,ψ^{1+2j}·(b − ψ(b)^{1+2j}),  B₁,χ = xkn_B1 p χ (обобщённое число
Бернулли: (1/p)·Σ_a χ(a)·a). При ψ(b) = −1 даёт ((b+1)/k)·Σ_j B₁,ψ^{1+2j}
(xk_rhs_simplify) — в точности RHS теорем kn_main/kn_main_clean (разделы 2–6). -/
def xk_rhs (k p b : ℕ) [Fact p.Prime] (ψ : MulChar (ZMod p) ℂ) : ℂ :=
  ((k : ℂ)⁻¹) *
    ∑ j ∈ Finset.range k,
      xkn_B1 p (ψ ^ (1 + 2 * j)) * ((b : ℂ) - (ψ (b : ZMod p)) ^ (1 + 2 * j))

/-- **(Реестровое упрощение)** ψ(b) = −1 ⟹ xk_rhs = ((b+1:ℕ):ℂ)·(1/k)·Σ_{j<k}B₁,ψ^{1+2j}:
ψ(b)^{1+2j} = (−1)^{1+2j} = −1 (xk_neg_one_pow_odd) ⟹ b − ψ(b)^{1+2j} = b+1. -/
theorem xk_rhs_simplify (k p b : ℕ) [Fact p.Prime] (ψ : MulChar (ZMod p) ℂ)
    (hψb : ψ (b : ZMod p) = -1) :
    xk_rhs k p b ψ =
      ((b + 1 : ℕ) : ℂ) * ((k : ℂ)⁻¹) *
        (∑ j ∈ Finset.range k, xkn_B1 p (ψ ^ (1 + 2 * j))) := by
  have hfac : ((b + 1 : ℕ) : ℂ) = (b : ℂ) + 1 := by
    rw [Nat.cast_add]
    norm_num
  have hterm : ∀ j : ℕ,
      xkn_B1 p (ψ ^ (1 + 2 * j)) * ((b : ℂ) - (ψ (b : ZMod p)) ^ (1 + 2 * j))
        = xkn_B1 p (ψ ^ (1 + 2 * j)) * ((b + 1 : ℕ) : ℂ) := by
    intro j
    have hpow : (ψ (b : ZMod p)) ^ (1 + 2 * j) = -1 := by
      rw [hψb]
      exact xk_neg_one_pow_odd j
    congr 1
    rw [hpow, hfac]
    ring
  unfold xk_rhs
  calc
    ((k : ℂ)⁻¹) * (∑ j ∈ Finset.range k,
          xkn_B1 p (ψ ^ (1 + 2 * j)) * ((b : ℂ) - (ψ (b : ZMod p)) ^ (1 + 2 * j)))
        = ((k : ℂ)⁻¹) * (∑ j ∈ Finset.range k,
            xkn_B1 p (ψ ^ (1 + 2 * j)) * ((b + 1 : ℕ) : ℂ)) := by
          congr 1
          apply Finset.sum_congr rfl
          intro j _hj
          exact hterm j
    _ = ((k : ℂ)⁻¹) * ((∑ j ∈ Finset.range k,
            xkn_B1 p (ψ ^ (1 + 2 * j))) * ((b + 1 : ℕ) : ℂ)) := by
          congr 1
          rw [← Finset.sum_mul]
    _ = ((b + 1 : ℕ) : ℂ) * ((k : ℂ)⁻¹) *
          (∑ j ∈ Finset.range k, xkn_B1 p (ψ ^ (1 + 2 * j))) := by
          ring

-- ============================================================
-- 8. (M3) БЕЗУСЛОВНОЕ СУЩЕСТВОВАНИЕ ХАРАКТЕРА: xk_exists
--    (x² = 1, x ≠ 1 ⟹ x = −1;  ψ(b) = −1 из orderOf ψ = 2k, порядков и чётности T)
-- ============================================================

/-- x² = 1, x ≠ 1 ⟹ x = −1 (в поле; (x−1)·(x+1) = 0). -/
lemma xk_sq_neg_one {F : Type*} [Field F] {x : F} (hx2 : x ^ 2 = 1) (hx1 : x ≠ 1) :
    x = -1 := by
  have hm : (x - 1) * (x + 1) = 0 := by
    calc
      (x - 1) * (x + 1) = x ^ 2 - 1 := by ring
      _ = 0 := by rw [hx2]; norm_num
  rcases mul_eq_zero.mp hm with h | h
  · exfalso
    exact hx1 (sub_eq_zero.mp h)
  · exact eq_neg_of_add_eq_zero_left h

/-- **(hψb-вывод)** ψ(b) = −1 для ЛЮБОГО характера ψ ПОРЯДКА 2k (hψord) при
ord_p(b) = T = (p−1)/k, T чётно (hT: T = q+q), 1 ≤ k, k | p−1.
Доказательство (порт k=3-паттерна xah3e_psi_b_neg_one на произвольный k):
  g — генератор (ZMod p)ˣ, ζ := ψ(g), orderOf ζ = 2k ⟹ ζ^k = −1;
  b = g^e (e — «дискретный логарифм»); b^q = −1 = g^{k·q} (b^{2q} = b^T = 1,
  g^{2kq} = g^{p−1} = 1 и порядки T и p−1 ⟹ полустепени ≠ 1);
  ⟹ e·q ≡ k·q (mod p−1 = 2kq) ⟹ e ≡ k (mod 2k) ⟹ e = (2k)·c + k
  ⟹ ψ(b) = ζ^e = (ζ^{2k})^c·ζ^k = −1. -/
theorem xk_psi_b_neg_one (k p b : ℕ) [Fact p.Prime] (hk : 1 ≤ k) (hkp : k ∣ p - 1)
    (hT : Even (XAltKn.xkn_T p k)) (hord : orderOf (b : ZMod p) = (p - 1) / k)
    {ψ : MulChar (ZMod p) ℂ} (hψord : orderOf ψ = 2 * k) : ψ (b : ZMod p) = -1 := by
  classical
  rcases hT with ⟨q, hq⟩
  have hTpos : 0 < XAltKn.xkn_T p k := XAltKn.xkn_T_pos p k hk hkp
  have hqpos : 0 < q := by
    have : 0 < q + q := by simpa [hq] using hTpos
    omega
  have hk0 : 0 < k := by omega
  have hp2 : p - 1 = 2 * (k * q) := by
    calc
      p - 1 = (XAltKn.xkn_T p k) * k := by
        unfold XAltKn.xkn_T
        exact (Nat.div_mul_cancel hkp).symm
      _ = (q + q) * k := by rw [hq]
      _ = 2 * (k * q) := by ring
  letI : IsCyclic (ZMod p)ˣ := ZMod.isCyclic_units_prime (Fact.out : p.Prime)
  rcases IsCyclic.exists_generator (α := (ZMod p)ˣ) with ⟨g, hg⟩
  have hgord : orderOf (g : ZMod p) = p - 1 := xknf_gen_order_monoid p hg
  have hgfin : IsOfFinOrder (g : ZMod p) := by
    rw [← orderOf_pos_iff, hgord]
    have hp2l : 2 ≤ p := (Fact.out : p.Prime).two_le
    omega
  -- ζ := ψ(g): порядок 2k ⟹ ζ^{2k} = 1 и ζ^k = −1
  have hzord : orderOf (ψ (g : ZMod p)) = 2 * k := xknf_psi_gen_order p k hg ψ hψord
  have hz2k : (ψ (g : ZMod p)) ^ (2 * k) = 1 := by
    simpa [hzord] using (pow_orderOf_eq_one (x := ψ (g : ZMod p)))
  have hzk_ne : (ψ (g : ZMod p)) ^ k ≠ 1 := by
    intro h1
    have hd : orderOf (ψ (g : ZMod p)) ∣ k :=
      (orderOf_dvd_iff_pow_eq_one (x := ψ (g : ZMod p))).mpr h1
    rw [hzord] at hd
    have hle : 2 * k ≤ k := Nat.le_of_dvd hk0 hd
    omega
  have hzk_neg : (ψ (g : ZMod p)) ^ k = -1 := by
    have hsq : ((ψ (g : ZMod p)) ^ k) ^ 2 = 1 := by
      calc
        ((ψ (g : ZMod p)) ^ k) ^ 2 = (ψ (g : ZMod p)) ^ (2 * k) := by
          rw [← pow_mul]
          congr 1
          omega
        _ = 1 := hz2k
    exact xk_sq_neg_one hsq hzk_ne
  -- представление b = g^e
  have hb0 : (b : ZMod p) ≠ 0 := xknf_b_ne_zero p b k hk hkp hord
  let u : (ZMod p)ˣ := Units.mk0 (b : ZMod p) hb0
  rcases xknf_unit_pow_rep p hg u with ⟨e, he⟩
  have hbc : (b : ZMod p) = (g : ZMod p) ^ e := by
    simpa [u] using he
  -- b^q = −1: (b^q)² = b^{2q} = b^T = 1 и b^q ≠ 1 (порядок T = q+q)
  have hbT : (b : ZMod p) ^ XAltKn.xkn_T p k = 1 := xkn_pow_order p b k hord
  have hbq_sq : ((b : ZMod p) ^ q) ^ 2 = 1 := by
    calc
      ((b : ZMod p) ^ q) ^ 2 = (b : ZMod p) ^ (q + q) := by
        rw [pow_two, ← pow_add]
      _ = 1 := by
        rw [← hq]
        exact hbT
  have hbq_ne : (b : ZMod p) ^ q ≠ 1 := by
    intro h1
    have hd : orderOf (b : ZMod p) ∣ q :=
      (orderOf_dvd_iff_pow_eq_one (x := (b : ZMod p))).mpr h1
    have hdT : XAltKn.xkn_T p k ∣ q := by simpa [XAltKn.xkn_T, hord] using hd
    have hd' : q + q ∣ q := by simpa [hq] using hdT
    have hle : q + q ≤ q := Nat.le_of_dvd hqpos hd'
    omega
  have hbq_neg : (b : ZMod p) ^ q = -1 := xk_sq_neg_one hbq_sq hbq_ne
  -- g^{kq} = −1: (g^{kq})² = g^{2kq} = g^{p−1} = 1 и g^{kq} ≠ 1 (kq < p−1)
  have hgT : (g : ZMod p) ^ (p - 1) = 1 := by
    simpa [hgord] using (pow_orderOf_eq_one (x := (g : ZMod p)))
  have hgq_sq : ((g : ZMod p) ^ (k * q)) ^ 2 = 1 := by
    calc
      ((g : ZMod p) ^ (k * q)) ^ 2 = (g : ZMod p) ^ (k * q + k * q) := by
        rw [pow_two, ← pow_add]
      _ = (g : ZMod p) ^ (p - 1) := by
        congr 1
        calc
          k * q + k * q = 2 * (k * q) := by ring
          _ = p - 1 := hp2.symm
      _ = 1 := hgT
  have hgq_pos : 0 < k * q := Nat.mul_pos hk0 hqpos
  have hgq_ne : (g : ZMod p) ^ (k * q) ≠ 1 := by
    intro h1
    have hd : orderOf (g : ZMod p) ∣ k * q :=
      (orderOf_dvd_iff_pow_eq_one (x := (g : ZMod p))).mpr h1
    rw [hgord] at hd
    have hle : p - 1 ≤ k * q := Nat.le_of_dvd hgq_pos hd
    have hlt : k * q < p - 1 := by
      calc
        k * q < k * q + k * q := Nat.lt_add_of_pos_left hgq_pos
        _ = p - 1 := by
          calc
            k * q + k * q = 2 * (k * q) := by ring
            _ = p - 1 := hp2.symm
    exact (not_lt_of_ge hle) hlt
  have hgq_neg : (g : ZMod p) ^ (k * q) = -1 := xk_sq_neg_one hgq_sq hgq_ne
  -- e·q ≡ k·q (mod p−1 = 2kq) ⟹ e ≡ k (mod 2k)
  have heqpow : (g : ZMod p) ^ (e * q) = (g : ZMod p) ^ (k * q) := by
    calc
      (g : ZMod p) ^ (e * q) = ((g : ZMod p) ^ e) ^ q := by rw [pow_mul]
      _ = (b : ZMod p) ^ q := by rw [← hbc]
      _ = -1 := hbq_neg
      _ = (g : ZMod p) ^ (k * q) := hgq_neg.symm
  have hcong1 : e * q ≡ k * q [MOD p - 1] := by
    simpa [hgord] using (hgfin.pow_eq_pow_iff_modEq).mp heqpow
  have hcong2 : e * q ≡ k * q [MOD 2 * (k * q)] := by
    simpa [hp2] using hcong1
  have hcong3 : e * q ≡ k * q [MOD (2 * k) * q] := by
    simpa [Nat.mul_assoc] using hcong2
  have hcong4 : q * e ≡ q * k [MOD q * (2 * k)] := by
    simpa [mul_comm, mul_left_comm, mul_assoc] using hcong3
  have hcong5 : e ≡ k [MOD 2 * k] :=
    Nat.ModEq.mul_left_cancel' (by omega : q ≠ 0) hcong4
  have hem : e % (2 * k) = k := by
    unfold Nat.ModEq at hcong5
    have hklt : k < 2 * k := by omega
    rw [hcong5, Nat.mod_eq_of_lt hklt]
  let c : ℕ := e / (2 * k)
  have he3 : e = (2 * k) * c + k := by
    have hdm : e = (2 * k) * (e / (2 * k)) + e % (2 * k) :=
      (Nat.div_add_mod e (2 * k)).symm
    rw [hem] at hdm
    simpa [c] using hdm
  calc
    ψ (b : ZMod p) = ψ ((g : ZMod p) ^ e) := by rw [hbc]
    _ = (ψ (g : ZMod p)) ^ e := map_pow ψ (g : ZMod p) e
    _ = -1 := by
      rw [he3, pow_add, pow_mul, hz2k, hzk_neg]
      norm_num

/-- **(M3: БЕЗУСЛОВНОЕ существование ψ)** 2k | p−1 (из k | p−1 и чётности
T = (p−1)/k) ⟹ существует комплексный характер ψ ПОРЯДКА 2k (hψord:
MulChar.exists_mulChar_orderOf + примитивный корень exp(2πi/2k)) с ψ(b) = −1
(автоматически из порядка — xk_psi_b_neg_one). Все гипотезы о ψ сняты. -/
theorem xk_exists (k p b : ℕ) [Fact p.Prime] (hk : 1 ≤ k) (hkp : k ∣ p - 1)
    (hT : Even (XAltKn.xkn_T p k)) (hord : orderOf (b : ZMod p) = (p - 1) / k) :
    ∃ ψ : MulChar (ZMod p) ℂ, orderOf ψ = 2 * k ∧ ψ (b : ZMod p) = -1 := by
  have hTev : Even (XAltKn.xkn_T p k) := hT
  rcases hTev with ⟨q, hq⟩
  have hTpos : 0 < XAltKn.xkn_T p k := XAltKn.xkn_T_pos p k hk hkp
  have hqpos : 0 < q := by
    have : 0 < q + q := by simpa [hq] using hTpos
    omega
  have hp2 : p - 1 = 2 * (k * q) := by
    calc
      p - 1 = (XAltKn.xkn_T p k) * k := by
        unfold XAltKn.xkn_T
        exact (Nat.div_mul_cancel hkp).symm
      _ = (q + q) * k := by rw [hq]
      _ = 2 * (k * q) := by ring
  have hdivc : 2 * k ∣ p - 1 := by
    rw [hp2]
    exact ⟨q, by ring⟩
  rcases (MulChar.exists_mulChar_orderOf (F := ZMod p) (R := ℂ) (n := 2 * k)
      (by simpa [ZMod.card] using hdivc)
      (Complex.isPrimitiveRoot_exp (2 * k) (by omega : (2 * k) ≠ 0))) with ⟨ψ, hψord⟩
  refine ⟨ψ, hψord, ?_⟩
  exact xk_psi_b_neg_one k p b hk hkp hT hord hψord

-- ============================================================
-- 9. (M3) ОБЩАЯ (1/k)-ТЕОРЕМА В РЕЕСТРОВОЙ ФОРМЕ И БЕЗУСЛОВНЫЙ ФИНАЛ
-- ============================================================

/-- **(xk_general_theorem: ОБЩАЯ (1/k)-теорема DFT-3, реестровая форма)**:
для k-го рептенда 1/p (1 ≤ k, k | p−1, T = (p−1)/k чётно, ord_p(b) = T) и
характера ψ порядка 2k (hψord) с ψ(b) = −1 (hψb):

    X_k = Σ_{i<T} (−1)^i·d_i = (1/k)·Σ_{j<k} B₁,ψ^{1+2j}·(b − ψ(b)^{1+2j}).

Сборка: kn_main_clean (разделы 2–6: X = ((b+1)/k)·Σ_j B₁,ψ^{1+2j}) +
xk_rhs_simplify (реестровая форма при ψ(b) = −1). -/
theorem xk_general_theorem (k p b : ℕ) [Fact p.Prime] (hk : 1 ≤ k) (hkp : k ∣ p - 1)
    (hT : Even (XAltKn.xkn_T p k)) (hord : orderOf (b : ZMod p) = (p - 1) / k)
    (ψ : MulChar (ZMod p) ℂ) (hψb : ψ (b : ZMod p) = -1) (hψord : orderOf ψ = 2 * k) :
    (XAltKn.xkn_X k p b : ℂ) = xk_rhs k p b ψ := by
  calc
    (XAltKn.xkn_X k p b : ℂ)
        = ((b + 1 : ℕ) : ℂ) * ((k : ℂ)⁻¹) *
            (∑ j ∈ Finset.range k, xkn_B1 p (ψ ^ (1 + 2 * j))) := by
          exact kn_main_clean k p b hk hkp hT hord ψ hψb hψord
    _ = xk_rhs k p b ψ := (xk_rhs_simplify k p b ψ hψb).symm

/-- **(M3: БЕЗУСЛОВНЫЙ ФИНАЛ DFT-3, общий k)** 1 ≤ k, k | p−1,
T = (p−1)/k чётно, ord_p(b) = T ⟹ ∃ характер ψ (порядка 2k, автоматически
ψ(b) = −1) с X_k = (1/k)·Σ_{j<k} B₁,ψ^{1+2j}·(b − ψ(b)^{1+2j}).
Все гипотезы о ψ сняты (xk_exists + xk_general_theorem). -/
theorem xk_exists_formula (k p b : ℕ) [Fact p.Prime] (hk : 1 ≤ k) (hkp : k ∣ p - 1)
    (hT : Even (XAltKn.xkn_T p k)) (hord : orderOf (b : ZMod p) = (p - 1) / k) :
    ∃ ψ : MulChar (ZMod p) ℂ,
      orderOf ψ = 2 * k ∧ (XAltKn.xkn_X k p b : ℂ) = xk_rhs k p b ψ := by
  rcases xk_exists k p b hk hkp hT hord with ⟨ψ, hψord, hψb⟩
  refine ⟨ψ, hψord, ?_⟩
  exact xk_general_theorem k p b hk hkp hT hord ψ hψb hψord

/-- Свидетель (k = 3, p = 43, b = 2): X_3 = −3 = xk_rhs для ψ порядка 6. -/
example : ∃ ψ : MulChar (ZMod 43) ℂ,
    orderOf ψ = 2 * 3 ∧ (XAltKn.xkn_X 3 43 2 : ℂ) = xk_rhs 3 43 2 ψ := by
  exact xk_exists_formula 3 43 2 (by norm_num) (by norm_num) xkn_Even_T_43_3 xkn_hord_43_2

/-- Свидетель (k = 4, p = 281, b = 2): X_4 = −3 = xk_rhs для ψ порядка 8. -/
example : ∃ ψ : MulChar (ZMod 281) ℂ,
    orderOf ψ = 2 * 4 ∧ (XAltKn.xkn_X 4 281 2 : ℂ) = xk_rhs 4 281 2 ψ := by
  exact xk_exists_formula 4 281 2 (by norm_num) (by norm_num) xkn_Even_T_281_4 xkn_hord_281_2

/-- Свидетель (k = 2, p = 13, b = 10): X_2 = −11 = xk_rhs для ψ порядка 4. -/
example : ∃ ψ : MulChar (ZMod 13) ℂ,
    orderOf ψ = 2 * 2 ∧ (XAltKn.xkn_X 2 13 10 : ℂ) = xk_rhs 2 13 10 ψ := by
  exact xk_exists_formula 2 13 10 (by norm_num) (by norm_num) xkn_Even_T_13_2 xkn_hord_13_10

/-- Свидетель (k = 5, p = 11, b = 10): X_5 = −9 = xk_rhs для ψ порядка 10. -/
example : ∃ ψ : MulChar (ZMod 11) ℂ,
    orderOf ψ = 2 * 5 ∧ (XAltKn.xkn_X 5 11 10 : ℂ) = xk_rhs 5 11 10 ψ := by
  exact xk_exists_formula 5 11 10 (by norm_num) (by norm_num) xkf_Even_T_11_5 xkf_hord_11_10

/-- Свидетель (k = 1, p = 23, b = 5): X_1 = −18 = xk_rhs для ψ порядка 2. -/
example : ∃ ψ : MulChar (ZMod 23) ℂ,
    orderOf ψ = 2 * 1 ∧ (XAltKn.xkn_X 1 23 5 : ℂ) = xk_rhs 1 23 5 ψ := by
  exact xk_exists_formula 1 23 5 (by norm_num) (by norm_num) xkn_Even_T_23_1 xkn_hord_23_5


end XAltKn
