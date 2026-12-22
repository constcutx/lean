import conv_s3_real
import orbit_symmetry
import witness_sumhalf

set_option maxHeartbeats 2000000

/-!
# dft1_sum.lean — DFT-1: СУММА ЦИФР ПОЛНОГО ПЕРИОДА 1/p (нулевая гармоника)

Задача DFT-1 (M1/S1-сборка): для full-reptend p (ord_p(b) = p−1 = T) с
p ≡ 3 (mod 4) сумма цифр полного периода дроби 1/p в базе b равна
S = Σ_{i<T} d_i = (b−1)·(p−1)/2  (в ℤ), где d_i = ⌊b·r_i/p⌋,
r_i = b^i mod p (цифры длинного деления, ConvS3Real.r3_d/r3_r).

МАТЕМАТИКА: T = p−1 чётно (p нечётно), m = T/2 = (p−1)/2. Половинки периода
комплементарны (Миди): b^m ≡ −1 (mod p) — os_pow_half_eq_neg_one (orderOf = p−1
= 2m, m > 0) — и os_digit_shift_h (Теорема H из orbit_symmetry) даёт
поразрядный комплемент d_{i+m} = b−1−d_i; затем готовая лемма-ядро
WitnessSumHalf.wsh_sum_complement превращает комплемент в сумму:
Σ_{i<2m} d_i = m·(b−1).

Сборка (namespace Dft1Sum, префикс dft1_):
  dft1_three_le_of_mod_four   : p % 4 = 3 → 3 ≤ p            (чистая арифметика)
  dft1_period_split           : p % 4 = 3 → p−1 = 2·((p−1)/2)
  dft1_half_pos               : p % 4 = 3 → 0 < (p−1)/2
  dft1_coprime_of_hord        : orderOf (b : ZMod p) = p−1 → Nat.Coprime b p
                                (b^T = 1 ⟹ b ≠ 0 в ZMod p ⟹ p ∤ b ⟹ gcd = 1)
  dft1_digit_le               : цифры ограничены: d_i ≤ b−1
  dft1_digit_complement       : b^m = −1 (в ZMod p) ⟹ d_{i+m} = b−1−d_i
                                (мостит OrbitSymmetry.os_digit_shift_h на
                                ConvS3Real.r3_d — определения os_d ≡ r3_d)
  dft1_digit_complement_nat    : b^m % p = p−1 (в ℕ) ⟹ d_{(m+i)} = b−1−d_i
  dft1_sum_full  (ГЛАВНАЯ)    : full-reptend p, p % 4 = 3, orderOf = p−1:
                                Σ_{i < p−1} r3_d p b i = (b−1)·((p−1)/2) (в ℤ)
  свидетели (decide): p=7,b=10 (1/7 = 0.(142857), S = 27 = 9·6/2) и
                      p=11,b=2 (1/11 в базе 2, S = 5 = 1·10/2).

Переиспользование: wsh_sum_complement (WitnessSumHalf), os_pow_half_eq_neg_one +
os_digit_shift_h (OrbitSymmetry, Теорема H), r3_d/r3_r (ConvS3Real). 0 sorry.
-/

namespace Dft1Sum

noncomputable section

open scoped BigOperators
open ConvS3Real OrbitSymmetry WitnessSumHalf

-- ============================================================
-- 1. ЧИСТАЯ АРИФМЕТИКА ПЕРИОДА (p % 4 = 3 ⟹ T = p−1 = 2m, m = (p−1)/2)
-- ============================================================

/-- p % 4 = 3 → 3 ≤ p (p = 4·(p/4)+3 ≥ 3). -/
lemma dft1_three_le_of_mod_four (p : ℕ) (hp4 : p % 4 = 3) : 3 ≤ p := by
  have hpmod : p = 4 * (p / 4) + 3 := by
    calc
      p = 4 * (p / 4) + p % 4 := (Nat.div_add_mod p 4).symm
      _ = 4 * (p / 4) + 3 := by rw [hp4]
  omega

/-- p % 4 = 3 → p−1 = 2·((p−1)/2) (T = p−1 чётно, m = T/2).
p % 2 = 1: p = 2·(p/2)+1 ⟹ p−1 = 2·(p/2), и (p−1)/2 = p/2. -/
lemma dft1_period_split (p : ℕ) (hp4 : p % 4 = 3) : p - 1 = 2 * ((p - 1) / 2) := by
  have hpodd : p % 2 = 1 := Nat.odd_of_mod_four_eq_three hp4
  have hpe : p - 1 = 2 * (p / 2) := by
    have hdm : 2 * (p / 2) + p % 2 = p := Nat.div_add_mod p 2
    rw [hpodd] at hdm
    omega
  have hdiv : (p - 1) / 2 = p / 2 := by
    rw [hpe]
    apply os_nat_div_eq (d := 2) (s := 0)
    · norm_num
    · rw [Nat.mul_comm]
      norm_num
  calc
    p - 1 = 2 * (p / 2) := hpe
    _ = 2 * ((p - 1) / 2) := by rw [hdiv]

/-- m = (p−1)/2 > 0: p ≥ 3 ⟹ 2 ≤ p−1 ⟹ 0 < (p−1)/2. -/
lemma dft1_half_pos (p : ℕ) (hp4 : p % 4 = 3) : 0 < (p - 1) / 2 := by
  have hpge : 3 ≤ p := dft1_three_le_of_mod_four p hp4
  have h : 2 ≤ p - 1 := by
    simpa using (Nat.sub_le_sub_right hpge 1)
  exact Nat.div_pos (a := p - 1) (b := 2) h (by norm_num)

-- ============================================================
-- 2. ИЗ orderOf = p−1 СЛЕДУЕТ gcd(b,p) = 1 И 0 < b
-- ============================================================

/-- Full-reptend b взаимно просто с p: orderOf (b : ZMod p) = p−1 ⟹ b^(p−1) = 1
⟹ (b : ZMod p) ≠ 0 (0^e = 0 ≠ 1 при e ≥ 1) ⟹ p ∤ b ⟹ (p простое) gcd b p = 1. -/
lemma dft1_coprime_of_hord (p b : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3)
    (hord : orderOf (b : ZMod p) = p - 1) : Nat.Coprime b p := by
  have hpow1 : (b : ZMod p) ^ (p - 1) = 1 := by
    simpa [hord] using (pow_orderOf_eq_one (x := (b : ZMod p)))
  have hpos : 0 < p - 1 := by
    have hpge : 3 ≤ p := dft1_three_le_of_mod_four p hp4
    exact Nat.sub_pos_of_lt (by omega : 1 < p)
  have hbne : (b : ZMod p) ≠ 0 := by
    intro hb0
    have h1 : (1 : ZMod p) = 0 := by
      calc
        (1 : ZMod p) = (b : ZMod p) ^ (p - 1) := hpow1.symm
        _ = (0 : ZMod p) ^ (p - 1) := by rw [hb0]
        _ = 0 := zero_pow (ne_of_gt hpos)
    exact a2_one_ne_zero_zmod p h1
  have hnot : ¬ p ∣ b := by
    intro hpd
    have hz : (b : ZMod p) = 0 := by
      rcases hpd with ⟨k, hk⟩
      rw [hk, Nat.cast_mul, ZMod.natCast_self]
      simp
    exact hbne hz
  have hdvd : Nat.gcd b p ∣ p := Nat.gcd_dvd_right b p
  rcases Nat.Prime.eq_one_or_self_of_dvd (Fact.out : p.Prime) (Nat.gcd b p) hdvd with h1 | hpp
  · exact h1
  · exfalso
    have hpb : p ∣ b := by
      simpa [hpp] using (Nat.gcd_dvd_left b p)
    exact hnot hpb

-- ============================================================
-- 3. ЦИФРЫ ОГРАНИЧЕНЫ: d_i = ⌊b·r_i/p⌋ ≤ b−1
-- ============================================================

/-- Цифра длинного деления меньше базы: r_i < p ⟹ b·r_i < b·p ⟹ (b·r_i)/p < b,
откуда d_i ≤ b−1 (0 < b). -/
lemma dft1_digit_le (p b : ℕ) (hp : 0 < p) (hb : 0 < b) (i : ℕ) : r3_d p b i ≤ b - 1 := by
  unfold r3_d
  have hr : r3_r p b i < p := r3_r_lt p b i hp
  have hmul : b * r3_r p b i < b * p := Nat.mul_lt_mul_of_pos_left hr hb
  have hdiv : (b * r3_r p b i) / p < b :=
    Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using hmul)
  omega

-- ============================================================
-- 4. КОМПЛЕМЕНТ РЕАЛЬНЫХ ЦИФР (Миди): b^m ≡ −1 ⟹ d_{i+m} = b−1−d_i
-- ============================================================

/-- Комплементарность реальных цифр периода 1/p: если (b : ZMod p)^m = −1
(т.е. b^m ≡ −1 mod p), то цифры d_i = ⌊b·r_i/p⌋ (r_i = b^i mod p) сдвигаются
в комплемент: d_{i+m} = (b−1) − d_i для ЛЮБОГО i (Теорема H orbit_symmetry:
os_digit_shift_h; os_d ≡ r3_d по определению). -/
lemma dft1_digit_complement (p b : ℕ) [Fact p.Prime] (hcop : Nat.Coprime b p)
    (hb : 0 < b) (m i : ℕ) (hbneg : (b : ZMod p) ^ m = -1) :
    r3_d p b (i + m) = b - 1 - r3_d p b i := by
  have hshift : os_d p b (i + m) = b - 1 - os_d p b i :=
    os_digit_shift_h p b hcop hb (h := m) (i := i) hbneg
  simpa [r3_d, r3_r, os_d, os_r] using hshift

/-- Натуральная форма комплемента: b^m % p = p−1 (т.е. b^m ≡ −1 (mod p), в ℕ)
влечёт тот же поразрядный комплемент цифр d_{(m+i)} = (b−1) − d_i
(индекс m+i — как в гипотезе wsh_sum_complement). Мост: b^m % p = p−1
⟹ (b : ZMod p)^m = −1 (каст остатка + (p−1) ≡ −1), затем ZMod-версия. -/
lemma dft1_digit_complement_nat (p b : ℕ) [Fact p.Prime] (hcop : Nat.Coprime b p)
    (hb : 0 < b) (m i : ℕ) (hbmod : b ^ m % p = p - 1) :
    r3_d p b (m + i) = b - 1 - r3_d p b i := by
  have hzneg : (b : ZMod p) ^ m = -1 := by
    calc
      (b : ZMod p) ^ m = ((b ^ m : ℕ) : ZMod p) := by rw [Nat.cast_pow]
      _ = ((b ^ m % p : ℕ) : ZMod p) := (os_mod_zmod p (b ^ m)).symm
      _ = ((p - 1 : ℕ) : ZMod p) := by rw [hbmod]
      _ = -1 := by
        have h1le : 1 ≤ p := by
          have h1p : 1 < p := Nat.Prime.one_lt (Fact.out : p.Prime)
          omega
        simpa using (os_zmod_p_sub_eq_neg p 1 h1le)
  rw [Nat.add_comm m i]
  exact dft1_digit_complement p b hcop hb m i hzneg

-- ============================================================
-- 5. ГЛАВНАЯ ТЕОРЕМА: S = Σ_{i<T} d_i = (b−1)·(p−1)/2 (full-reptend, p ≡ 3 mod 4)
-- ============================================================

/-- DFT-1 (сумма цифр полного периода): p простое, p % 4 = 3, b — примитивный
корень mod p (orderOf (b : ZMod p) = p−1 ⟹ T = p−1 — полный период). Тогда сумма
цифр периода дроби 1/p, Σ_{i < p−1} d_i (d_i = ⌊b·r_i/p⌋, r_i = b^i mod p —
длинное деление), равна (b−1)·((p−1)/2) в ℤ. Сборка: m := (p−1)/2:
p−1 = 2m (dft1_period_split), b^m = −1 (os_pow_half_eq_neg_one), комплемент
d_{i+m} = b−1−d_i (dft1_digit_complement, Миди), затем готовая лемма-ядро
wsh_sum_complement: Σ_{i<2m} d_i = m·(b−1). -/
theorem dft1_sum_full (p b : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3)
    (hord : orderOf (b : ZMod p) = p - 1) :
    (∑ i ∈ Finset.range (p - 1), (r3_d p b i : ℤ))
      = ((b - 1 : ℕ) : ℤ) * (((p - 1) / 2 : ℕ) : ℤ) := by
  let m : ℕ := (p - 1) / 2
  have hpT : p - 1 = 2 * m := by
    dsimp [m]
    exact dft1_period_split p hp4
  have hmpos : 0 < m := by
    dsimp [m]
    exact dft1_half_pos p hp4
  have hcop : Nat.Coprime b p := dft1_coprime_of_hord p b hp4 hord
  have hb0 : 0 < b := by
    by_contra hb
    have hbz : b = 0 := by omega
    have hg' : Nat.gcd b p = 1 := hcop
    rw [hbz] at hg'
    have hp1 : p = 1 := (Nat.gcd_zero_left p).symm.trans hg'
    have hp2 : 2 ≤ p := Nat.Prime.two_le (Fact.out : p.Prime)
    omega
  have hb1 : 1 ≤ b := by omega
  have hbneg : (b : ZMod p) ^ m = -1 :=
    os_pow_half_eq_neg_one (p := p) (b := (b : ZMod p)) (T := p - 1) (h := m) hord hpT hmpos
  have hp0 : 0 < p := by
    have h1p : 1 < p := Nat.Prime.one_lt (Fact.out : p.Prime)
    omega
  have hdigit : ∀ i, i < m → r3_d p b i ≤ b - 1 := by
    intro i hi
    exact dft1_digit_le p b hp0 hb0 i
  have hcomp : ∀ i, i < m → r3_d p b (m + i) = b - 1 - r3_d p b i := by
    intro i hi
    rw [Nat.add_comm m i]
    exact dft1_digit_complement p b hcop hb0 m i hbneg
  have hsum : (∑ i ∈ Finset.range (2 * m), (r3_d p b i : ℤ))
      = (m : ℤ) * ((b : ℤ) - 1) :=
    wsh_sum_complement b m (r3_d p b) hb1 hdigit hcomp
  calc
    (∑ i ∈ Finset.range (p - 1), (r3_d p b i : ℤ))
        = ∑ i ∈ Finset.range (2 * m), (r3_d p b i : ℤ) := by rw [hpT]
    _ = (m : ℤ) * ((b : ℤ) - 1) := hsum
    _ = ((b - 1 : ℕ) : ℤ) * (((p - 1) / 2 : ℕ) : ℤ) := by
      have hcast : ((b - 1 : ℕ) : ℤ) = (b : ℤ) - 1 := by
        rw [Nat.cast_sub hb1]
        ring
      have hm : (m : ℤ) = (((p - 1) / 2 : ℕ) : ℤ) := by rfl
      rw [hm, hcast]
      ring

-- ============================================================
-- 6. СВИДЕТЕЛИ (decide): p = 7, b = 10 и p = 11, b = 2
-- ============================================================

/-- p = 7, b = 10: период 1/7 = 0.(142857), T = 6: S = 1+4+2+8+5+7 = 27
= (10−1)·(7−1)/2 = 9·3. -/
theorem dft1_witness_p7_b10 :
    (∑ i ∈ Finset.range 6, (r3_d 7 10 i : ℤ))
      = ((10 - 1 : ℕ) : ℤ) * (((7 - 1) / 2 : ℕ) : ℤ) := by
  decide

/-- p = 11, b = 2: период 1/11 в базе 2 (T = 10 бит), S = 5
= (2−1)·(11−1)/2 = 1·5. -/
theorem dft1_witness_p11_b2 :
    (∑ i ∈ Finset.range 10, (r3_d 11 2 i : ℤ))
      = ((2 - 1 : ℕ) : ℤ) * (((11 - 1) / 2 : ℕ) : ℤ) := by
  decide

end

end Dft1Sum

/-! ============================================================
7. ОСЛАБЛЕНИЕ (09.09): ГИПОТЕЗА p % 4 = 3 НЕ НУЖНА — dft1_sum_full_any
============================================================
Та же сборка для ЛЮБОГО нечётного full-reptend p (hp2 : p ≠ 2):
T = p−1 чётно для любого нечётного p (не только p ≡ 3 mod 4):
p = 2k+1 ⟹ p−1 = 2k, m = (p−1)/2 = k ⟹ p−1 = 2m
(dft1_period_split_any: только Odd p). b^m = −1 по-прежнему даёт
os_pow_half_eq_neg_one (её сигнатура НЕ требует p % 4: нужны лишь
orderOf = T, T = 2h, h > 0: b^{T/2}² = 1 и ≠ 1 ⟹ = −1), комплементарность
d_{i+m} = b−1−d_i — dft1_digit_complement (Миди), сумма — wsh_sum_complement.
МАТЕМАТИКА: (b/p) = −1 автоматически из orderOf = p−1: b^m ≠ 1 (иначе
orderOf | m < p−1), (b^m)² = 1 ⟹ b^m = −1; p % 4 ни при чём.
-/

namespace Dft1Sum

noncomputable section

open scoped BigOperators
open ConvS3Real OrbitSymmetry WitnessSumHalf

/-- p−1 = 2·((p−1)/2) для ЛЮБОГО нечётного p (без p % 4 = 3):
p = 2k+1 ⟹ p−1 = 2k и (p−1)/2 = k. -/
lemma dft1_period_split_any (p : ℕ) (hpodd : Odd p) : p - 1 = 2 * ((p - 1) / 2) := by
  rcases hpodd with ⟨k, hk⟩
  have hpe : p - 1 = 2 * k := by
    rw [hk]
    omega
  have hdiv : (p - 1) / 2 = k := by
    rw [hpe]
    apply os_nat_div_eq (d := 2) (s := 0)
    · norm_num
    · rw [Nat.mul_comm]
      norm_num
  calc
    p - 1 = 2 * k := hpe
    _ = 2 * ((p - 1) / 2) := by rw [hdiv]

/-- m = (p−1)/2 > 0: p ≥ 3 ⟹ 2 ≤ p−1 ⟹ 0 < (p−1)/2 (без p % 4 = 3). -/
lemma dft1_half_pos_any (p : ℕ) (hpge : 3 ≤ p) : 0 < (p - 1) / 2 := by
  have h : 2 ≤ p - 1 := by
    simpa using (Nat.sub_le_sub_right hpge 1)
  exact Nat.div_pos (a := p - 1) (b := 2) h (by norm_num)

/-- Full-reptend b взаимно просто с p (без p % 4 = 3): только orderOf = p−1
и простота p: p ≥ 2 ⟹ 0 < p−1 ⟹ b^(p−1) = 1 ≠ 0^(p−1) ⟹ b ≠ 0 в ZMod p. -/
lemma dft1_coprime_of_hord_any (p b : ℕ) [Fact p.Prime]
    (hord : orderOf (b : ZMod p) = p - 1) : Nat.Coprime b p := by
  have hpow1 : (b : ZMod p) ^ (p - 1) = 1 := by
    simpa [hord] using (pow_orderOf_eq_one (x := (b : ZMod p)))
  have hpos : 0 < p - 1 := by
    have h1p : 1 < p := Nat.Prime.one_lt (Fact.out : p.Prime)
    omega
  have hbne : (b : ZMod p) ≠ 0 := by
    intro hb0
    have h1 : (1 : ZMod p) = 0 := by
      calc
        (1 : ZMod p) = (b : ZMod p) ^ (p - 1) := hpow1.symm
        _ = (0 : ZMod p) ^ (p - 1) := by rw [hb0]
        _ = 0 := zero_pow (ne_of_gt hpos)
    exact a2_one_ne_zero_zmod p h1
  have hnot : ¬ p ∣ b := by
    intro hpd
    have hz : (b : ZMod p) = 0 := by
      rcases hpd with ⟨k, hk⟩
      rw [hk, Nat.cast_mul, ZMod.natCast_self]
      simp
    exact hbne hz
  have hdvd : Nat.gcd b p ∣ p := Nat.gcd_dvd_right b p
  rcases Nat.Prime.eq_one_or_self_of_dvd (Fact.out : p.Prime) (Nat.gcd b p) hdvd with h1 | hpp
  · exact h1
  · exfalso
    have hpb : p ∣ b := by
      simpa [hpp] using (Nat.gcd_dvd_left b p)
    exact hnot hpb

/-- ГЛАВНАЯ (ослабленная): DFT-1 БЕЗ p % 4 = 3 — p простое ≠ 2, b —
примитивный корень mod p (orderOf (b : ZMod p) = p−1). Тогда сумма цифр
полного периода дроби 1/p, Σ_{i < p−1} d_i, равна (b−1)·((p−1)/2) в ℤ.
m := (p−1)/2: p−1 = 2m (dft1_period_split_any: p нечётно), b^m = −1
(os_pow_half_eq_neg_one: orderOf = p−1 = 2m, m > 0), комплемент
d_{i+m} = b−1−d_i (dft1_digit_complement), затем wsh_sum_complement:
Σ_{i<2m} d_i = m·(b−1). Гипотеза p % 4 = 3 в оригинале использовалась ТОЛЬКО
для «p−1 чётно» и «m > 0» — обе следуют из p ≠ 2 (p нечётно, p ≥ 3). -/
theorem dft1_sum_full_any (p b : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (hord : orderOf (b : ZMod p) = p - 1) :
    (∑ i ∈ Finset.range (p - 1), (r3_d p b i : ℤ))
      = ((b - 1 : ℕ) : ℤ) * (((p - 1) / 2 : ℕ) : ℤ) := by
  let m : ℕ := (p - 1) / 2
  have hpodd : Odd p := Nat.Prime.odd_of_ne_two (Fact.out : p.Prime) hp2
  have hpT : p - 1 = 2 * m := by
    dsimp [m]
    exact dft1_period_split_any p hpodd
  have hmpos : 0 < m := by
    dsimp [m]
    have hpge : 3 ≤ p := by
      have hp2le : 2 ≤ p := Nat.Prime.two_le (Fact.out : p.Prime)
      omega
    exact dft1_half_pos_any p hpge
  have hcop : Nat.Coprime b p := dft1_coprime_of_hord_any p b hord
  have hb0 : 0 < b := by
    by_contra hb
    have hbz : b = 0 := by omega
    have hg' : Nat.gcd b p = 1 := hcop
    rw [hbz] at hg'
    have hp1 : p = 1 := (Nat.gcd_zero_left p).symm.trans hg'
    have hp2le : 2 ≤ p := Nat.Prime.two_le (Fact.out : p.Prime)
    omega
  have hb1 : 1 ≤ b := by omega
  have hbneg : (b : ZMod p) ^ m = -1 :=
    os_pow_half_eq_neg_one (p := p) (b := (b : ZMod p)) (T := p - 1) (h := m) hord hpT hmpos
  have hp0 : 0 < p := by
    have h1p : 1 < p := Nat.Prime.one_lt (Fact.out : p.Prime)
    omega
  have hdigit : ∀ i, i < m → r3_d p b i ≤ b - 1 := by
    intro i hi
    exact dft1_digit_le p b hp0 hb0 i
  have hcomp : ∀ i, i < m → r3_d p b (m + i) = b - 1 - r3_d p b i := by
    intro i hi
    rw [Nat.add_comm m i]
    exact dft1_digit_complement p b hcop hb0 m i hbneg
  have hsum : (∑ i ∈ Finset.range (2 * m), (r3_d p b i : ℤ))
      = (m : ℤ) * ((b : ℤ) - 1) :=
    wsh_sum_complement b m (r3_d p b) hb1 hdigit hcomp
  calc
    (∑ i ∈ Finset.range (p - 1), (r3_d p b i : ℤ))
        = ∑ i ∈ Finset.range (2 * m), (r3_d p b i : ℤ) := by rw [hpT]
    _ = (m : ℤ) * ((b : ℤ) - 1) := hsum
    _ = ((b - 1 : ℕ) : ℤ) * (((p - 1) / 2 : ℕ) : ℤ) := by
      have hcast : ((b - 1 : ℕ) : ℤ) = (b : ℤ) - 1 := by
        rw [Nat.cast_sub hb1]
        ring
      have hm : (m : ℤ) = (((p - 1) / 2 : ℕ) : ℤ) := by rfl
      rw [hm, hcast]
      ring

-- ============================================================
-- 8. СВИДЕТЕЛИ p = 17, b = 3 (full-reptend: ord_17(3) = 16)
-- ============================================================

/-- orderOf (b : ZMod p) = N по проверке степеней: b^N = 1 (N ≠ 0) и
b^d ≠ 1 для всех собственных делителей d | N, d < N. (копия паттерна
x_alt_kn.lean xkn_orderOf_eq_of_pow для конкретных свидетелей) -/
lemma dft1_orderOf_eq_of_pow {p b N : ℕ} (hN : N ≠ 0)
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

instance dft1_instPrime17 : Fact (Nat.Prime 17) := ⟨by norm_num⟩

/-- ord_17(3) = 16: 3¹⁶ = 1, а 3^d ≠ 1 (mod 17) для собственных d | 16
(d = 1, 2, 4, 8). -/
lemma dft1_hord_17_3 : orderOf (3 : ZMod 17) = 16 := by
  refine dft1_orderOf_eq_of_pow (p := 17) (b := 3) (N := 16) (by norm_num) ?_ ?_
  · decide
  · intro d hd hlt
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd (by norm_num)
    have hcases : d = 1 ∨ d = 2 ∨ d = 4 ∨ d = 8 := by
      interval_cases d <;> norm_num at hd <;> decide
    rcases hcases with rfl | rfl | rfl | rfl
    · decide
    · decide
    · decide
    · decide

/-- p = 17, b = 3 (полный период, T = 16): S = Σ d_i = 16 = (3−1)·(17−1)/2 = 2·8
(цифры 1/17 в базе 3: [0,0,1,1,2,0,2,1,2,2,1,1,0,2,0,1]). -/
theorem dft1_witness_p17_b3 :
    (∑ i ∈ Finset.range 16, (r3_d 17 3 i : ℤ))
      = ((3 - 1 : ℕ) : ℤ) * (((17 - 1) / 2 : ℕ) : ℤ) := by
  decide

/-- Свидетель-применение dft1_sum_full_any: p = 17 (≠ 2), b = 3, ord_17(3) = 16 —
ослабленная теорема даёт S = 16 (r3_d 17 3 ≡ r3_d (17−1)-периода). -/
theorem dft1_witness_p17_b3_full :
    (∑ i ∈ Finset.range (17 - 1), (r3_d 17 3 i : ℤ))
      = ((3 - 1 : ℕ) : ℤ) * (((17 - 1) / 2 : ℕ) : ℤ) := by
  simpa using
    (dft1_sum_full_any (p := 17) (b := 3) (hp2 := by norm_num) (hord := dft1_hord_17_3))

end

end Dft1Sum
