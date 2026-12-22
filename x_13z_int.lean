import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum.Basic

-- локальные инстансы (Fact/NeZero) внутри доказательств — намеренно;
-- линтер стиля here отключается, чтобы не шуметь.
set_option linter.style.haveILetI false

-- ============================================================
-- x_13z_int.lean — Int-форма леммы 13z (res-a2, волна 2).
-- Самодостаточный файл: import ТОЛЬКО Mathlib (никаких ath-файлов).
--
-- Содержание:
--   1) знак a2_sgn i = (−1 : ℤ)^i и его свойства (копия `sgn` из x_alt_finset);
--   2) ZMod-форма 13z (переформулировка XAltHminus.z13): для примитивного
--      корня b mod p (orderOf b = p−1), p простое, p % 4 = 3:
--      (−1 : ZMod p)^i = (legendreSym p r : ZMod p), где (r : ZMod p) = b^i;
--   3) ГЛАВНОЕ — Int-форма: a2_z13_int: sgn i = legendreSym p r КАК
--      РАВЕНСТВО В ℤ (оба элемента лежат в {−1, 1}, а отображение
--      {−1, 1} → ZMod p инъективно при 2 < p);
--   4) следствие для свёртки: a2_form: r_i := (b^i).val (канонический
--      остаток 0..p−1): a2_sgn i = legendreSym p (a2_rpow p b i);
--   5) частный случай i = (p−1)/2: a2_sgn_half_pm1: sgn ((p−1)/2) = −1.
-- ============================================================

namespace X13zInt

-- ============================================================
-- 1. Знак (a2_sgn i = (−1)^i)
-- ============================================================

/-- a2_sgn i = (−1)^i — знак (копия `sgn` из x_alt_finset.lean). -/
def a2_sgn (i : ℕ) : ℤ := (-1 : ℤ) ^ i

@[simp] theorem a2_sgn_zero : a2_sgn 0 = 1 := by
  unfold a2_sgn
  simp

theorem a2_sgn_two_mul (m : ℕ) : a2_sgn (2 * m) = 1 := by
  unfold a2_sgn
  rw [pow_mul]
  rw [show ((-1 : ℤ) ^ 2) = 1 by norm_num]
  simp

theorem a2_sgn_two_mul_add_one (m : ℕ) : a2_sgn (2 * m + 1) = -1 := by
  unfold a2_sgn
  rw [pow_succ]
  rw [show ((-1 : ℤ) ^ (2 * m)) = 1 by exact a2_sgn_two_mul m]
  norm_num

theorem a2_sgn_succ (i : ℕ) : a2_sgn (i + 1) = -a2_sgn i := by
  unfold a2_sgn
  rw [pow_succ]
  ring

/-- a2_sgn i ∈ {1, −1}. -/
theorem a2_sgn_eq_one_or_neg_one (i : ℕ) : a2_sgn i = 1 ∨ a2_sgn i = -1 := by
  induction i with
  | zero => left; simp [a2_sgn]
  | succ i ih =>
      rcases ih with hi | hi
      · right
        rw [a2_sgn_succ, hi]
      · left
        rw [a2_sgn_succ, hi]
        norm_num

/-- (sgn i : ZMod p) = (−1 : ZMod p)^i (тривиально: sgn = (−1 : ℤ)^i и cast). -/
theorem a2_sgn_zmod (p : ℕ) (i : ℕ) : (a2_sgn i : ZMod p) = (-1 : ZMod p) ^ i := by
  unfold a2_sgn
  rw [Int.cast_pow]
  congr 1
  norm_num

-- ============================================================
-- 2. Инъективность {−1, 1} ⊂ ℤ → ZMod p при 2 < p
-- ============================================================

/-- p % 4 = 3 → 2 < p. -/
theorem a2_two_lt_of_mod_four (p : ℕ) (hp4 : p % 4 = 3) : 2 < p := by
  have hpmod : p = 4 * (p / 4) + 3 := by
    calc
      p = 4 * (p / 4) + p % 4 := (Nat.div_add_mod p 4).symm
      _ = 4 * (p / 4) + 3 := by rw [hp4]
  have hge : 3 ≤ p := by
    rw [hpmod]
    exact Nat.le_add_left 3 (4 * (p / 4))
  omega

/-- Если x, y ∈ {1, −1} (в ℤ) равны в ZMod p и 2 < p, то x = y в ℤ:
отображение {−1, 1} → ZMod p инъективно (единственная «склейка» была бы
1 = −1, что невозможно при 2 < p: ZMod.neg_one_ne_one). -/
theorem a2_eq_of_zmod_eq (p : ℕ) {x y : ℤ} (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1)
    (hpgt : 2 < p) (hxy : (x : ZMod p) = (y : ZMod p)) : x = y := by
  haveI : Fact (2 < p) := ⟨hpgt⟩
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · rfl
  · exfalso
    exact ZMod.neg_one_ne_one (by simpa using hxy.symm)
  · exfalso
    exact ZMod.neg_one_ne_one (by simpa using hxy)
  · rfl

/-- (1 ≠ 0) в ZMod p для простого p (ZMod p нетривиален при 1 < p). -/
theorem a2_one_ne_zero_zmod (p : ℕ) [Fact p.Prime] : (1 : ZMod p) ≠ 0 := by
  haveI : Fact (1 < p) := ⟨Nat.Prime.one_lt (Fact.out : p.Prime)⟩
  exact one_ne_zero

/-- b^{p−1} = 1 для элемента b порядка p−1. -/
theorem a2_pow_order_eq_one (p : ℕ) {b : ZMod p} (hb : orderOf b = p - 1) :
    b ^ (p - 1) = 1 := by
  simpa [hb] using (pow_orderOf_eq_one (x := b))

/-- b^i ≠ 0: b^{p−1} = 1 (p ≥ 2) и 0^n = 0 при n ≥ 1, поэтому b^i ≠ 0. -/
theorem a2_b_pow_ne_zero (p : ℕ) [Fact p.Prime] {b : ZMod p} (hb : orderOf b = p - 1)
    (i : ℕ) : b ^ i ≠ 0 := by
  have hpow1 : b ^ (p - 1) = 1 := a2_pow_order_eq_one p hb
  have hp1 : 0 < p - 1 := by
    have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    omega
  intro h0
  have h1 : (b ^ i) ^ (p - 1) = 0 := by
    rw [h0]
    exact zero_pow (ne_of_gt hp1)
  have h2 : (b ^ i) ^ (p - 1) = 1 := by
    calc
      (b ^ i) ^ (p - 1) = b ^ (i * (p - 1)) := by rw [pow_mul]
      _ = b ^ ((p - 1) * i) := congrArg (fun e : ℕ => b ^ e) (mul_comm i (p - 1))
      _ = (b ^ (p - 1)) ^ i := by rw [← pow_mul]
      _ = 1 ^ i := by rw [hpow1]
      _ = 1 := by simp
  have hone : (1 : ZMod p) ≠ 0 := a2_one_ne_zero_zmod p
  exact hone ((h1.symm.trans h2).symm)

-- ============================================================
-- 3. ZMod-форма 13z (переформулировка XAltHminus: a2_*)
-- ============================================================

/-- p % 4 = 3 → p = 2·(p/2) + 1 (p нечётно). -/
theorem a2_odd_pow_half (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3) : p = 2 * (p / 2) + 1 := by
  have hdm : 2 * (p / 2) + p % 2 = p := Nat.div_add_mod p 2
  rw [Nat.odd_of_mod_four_eq_three hp4] at hdm
  exact hdm.symm

/-- Для примитивного корня b по модулю p (порядок p−1) и p ≡ 3 (mod 4):
b^{p/2} = b^{(p−1)/2} = −1 (единственный элемент порядка 2 — это −1). -/
theorem a2_pow_half_eq_neg_one (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3) {b : ZMod p}
    (hb : orderOf b = p - 1) : b ^ (p / 2) = -1 := by
  have hpdef : p = 2 * (p / 2) + 1 := a2_odd_pow_half p hp4
  have htwo : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hpm : p - 1 = 2 * (p / 2) := by omega
  have hpm' : (p / 2) * 2 = p - 1 := by
    have h := hpm
    rw [mul_comm 2 (p / 2)] at h
    exact h.symm
  have hmpos : 0 < p / 2 := by
    by_contra h
    have hp0 : p / 2 = 0 := Nat.eq_zero_of_not_pos h
    omega
  have hpow1 : b ^ (p - 1) = 1 := by
    simpa [hb] using (pow_orderOf_eq_one (x := b))
  -- y := b^{p/2}: y² = 1, y ≠ 1 ⟹ y = −1
  have hy2 : (b ^ (p / 2)) ^ 2 = 1 := by
    calc
      (b ^ (p / 2)) ^ 2 = b ^ ((p / 2) * 2) := (pow_mul b (p / 2) 2).symm
      _ = b ^ (p - 1) := congrArg (fun e : ℕ => b ^ e) hpm'
      _ = 1 := hpow1
  have hyne1 : b ^ (p / 2) ≠ 1 := by
    intro h1
    have hd : (p - 1) ∣ p / 2 := by
      rw [← hb]
      exact (orderOf_dvd_iff_pow_eq_one (x := b)).mpr h1
    have hle : p - 1 ≤ p / 2 := Nat.le_of_dvd hmpos hd
    omega
  have hfac : (b ^ (p / 2) - 1) * (b ^ (p / 2) + 1) = 0 := by
    calc
      (b ^ (p / 2) - 1) * (b ^ (p / 2) + 1) = (b ^ (p / 2)) ^ 2 - 1 := by ring
      _ = 0 := by rw [hy2]; norm_num
  rcases mul_eq_zero.mp hfac with h1 | h2
  · exact (hyne1 (sub_eq_zero.mp h1)).elim
  · simpa using (eq_neg_of_add_eq_zero_left h2)

/-- 13z (ZMod-форма, квадратичный характер): для примитивного корня b
(порядок p−1) и p ≡ 3 (mod 4): (−1)^i = χ(b^i) в ZMod p. -/
theorem a2_z13_quadraticChar (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3) {b : ZMod p}
    (hb : orderOf b = p - 1) (i : ℕ) :
    ((-1 : ZMod p) ^ i) = (quadraticChar (ZMod p) (b ^ i) : ZMod p) := by
  have hy := a2_pow_half_eq_neg_one p hp4 hb
  have hpodd : p % 2 = 1 := Nat.odd_of_mod_four_eq_three hp4
  have hF : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n p]
    rintro rfl
    norm_num at hpodd
  calc
    (-1 : ZMod p) ^ i = (b ^ (p / 2)) ^ i := by rw [← hy]
    _ = b ^ ((p / 2) * i) := by rw [pow_mul b (p / 2) i]
    _ = b ^ (i * (p / 2)) := by exact congrArg (fun e : ℕ => b ^ e) (mul_comm (p / 2) i)
    _ = (b ^ i) ^ (p / 2) := by rw [← pow_mul b i (p / 2)]
    _ = (quadraticChar (ZMod p) (b ^ i) : ZMod p) := by
      simpa [ZMod.card] using (quadraticChar_eq_pow_of_char_ne_two' hF (b ^ i)).symm

/-- 13z (ZMod-форма с символом Лежандра): (r : ZMod p) = b^i →
(−1 : ZMod p)^i = (r/p) в ZMod p. -/
theorem a2_z13_zmod (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3) {b : ZMod p}
    (hb : orderOf b = p - 1) (i : ℕ) {r : ℤ} (hr : (r : ZMod p) = b ^ i) :
    ((-1 : ZMod p) ^ i) = (legendreSym p r : ZMod p) := by
  unfold legendreSym
  rw [hr]
  exact a2_z13_quadraticChar p hp4 hb i

-- ============================================================
-- 4. ГЛАВНОЕ: Int-форма 13z (равенство в ℤ)
-- ============================================================

/-- Лемма 13z в ℤ: p простое, p % 4 = 3, b : ZMod p — примитивный корень
(orderOf b = p−1), r : ℤ с (r : ZMod p) = b^i. Тогда sgn i = (r/p)
(РАВЕНСТВО В ℤ; в XAltHminus.z13 доказано лишь равенство в ZMod p).
Доказательство: a2_z13_zmod даёт равенство в ZMod p; обе стороны лежат в
{−1, 1} (a2_sgn_eq_one_or_neg_one, legendreSym.eq_one_or_neg_one), а
a2_eq_of_zmod_eq переносит равенство в ℤ. -/
theorem a2_z13_int (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3) {b : ZMod p}
    (hb : orderOf b = p - 1) (i : ℕ) {r : ℤ} (hr : (r : ZMod p) = b ^ i) :
    a2_sgn i = legendreSym p r := by
  have hneq : (r : ZMod p) ≠ 0 := by
    rw [hr]
    exact a2_b_pow_ne_zero p hb i
  have hz : (a2_sgn i : ZMod p) = (legendreSym p r : ZMod p) := by
    calc
      (a2_sgn i : ZMod p) = (-1 : ZMod p) ^ i := a2_sgn_zmod p i
      _ = (legendreSym p r : ZMod p) := a2_z13_zmod p hp4 hb i hr
  have hx : a2_sgn i = 1 ∨ a2_sgn i = -1 := a2_sgn_eq_one_or_neg_one i
  have hy : legendreSym p r = 1 ∨ legendreSym p r = -1 := legendreSym.eq_one_or_neg_one p hneq
  have hgt : 2 < p := a2_two_lt_of_mod_four p hp4
  exact a2_eq_of_zmod_eq p hx hy hgt hz

-- ============================================================
-- 5. Следствие для свёртки: r_i := (b^i).val (канонический остаток 0..p−1)
-- ============================================================

/-- Канонический представитель b^i mod p: r_i = (b^i).val (0 ≤ r_i < p). -/
def a2_rpow (p : ℕ) (b : ZMod p) (i : ℕ) : ℤ := ((b ^ i).val : ℤ)

/-- (a2_rpow p b i : ZMod p) = b^i (val — представитель класса). -/
theorem a2_rpow_zmod (p : ℕ) [NeZero p] (b : ZMod p) (i : ℕ) :
    (a2_rpow p b i : ZMod p) = b ^ i := by
  unfold a2_rpow
  rw [Int.cast_natCast]
  exact ZMod.natCast_zmod_val (b ^ i)

/-- Следствие 13z для свёртки: sgn i = (r_i/p), r_i = (b^i).val —
т.е. «(−1)^i = (r_i/p)» для канонических остатков r_i = b^i mod p. -/
theorem a2_form (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3) {b : ZMod p}
    (hb : orderOf b = p - 1) (i : ℕ) : a2_sgn i = legendreSym p (a2_rpow p b i) := by
  letI : NeZero p := ⟨by
    have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    omega⟩
  exact a2_z13_int (p := p) (hp4 := hp4) (hb := hb) (i := i) (r := a2_rpow p b i)
    (a2_rpow_zmod p b i)

-- ============================================================
-- 6. Частный случай: i = (p−1)/2
-- ============================================================

/-- p % 4 = 3 → (p−1)/2 = 2·(p/4) + 1 (нечётно). -/
theorem a2_half_decomp (p : ℕ) (hp4 : p % 4 = 3) : (p - 1) / 2 = 2 * (p / 4) + 1 := by
  have hpmod : p = 4 * (p / 4) + 3 := by
    calc
      p = 4 * (p / 4) + p % 4 := (Nat.div_add_mod p 4).symm
      _ = 4 * (p / 4) + 3 := by rw [hp4]
  -- частное для (4q+3−1)/2 = 2q+1, q := p/4:
  have hdiv : (4 * (p / 4) + 3 - 1) / 2 = 2 * (p / 4) + 1 := by
    have hs1 : 4 * (p / 4) + 3 - 1 = 4 * (p / 4) + 2 := by omega
    rw [hs1]
    have hs2 : 4 * (p / 4) + 2 = (2 * (p / 4) + 1) * 2 := by ring
    rw [hs2]
    -- ((2q+1)·2)/2 = 2·(2q+1)/2 = 2q+1:
    rw [mul_comm (2 * (p / 4) + 1) 2]
    exact Nat.mul_div_right (2 * (p / 4) + 1) (by decide : 0 < 2)
  calc
    (p - 1) / 2 = (4 * (p / 4) + 3 - 1) / 2 := by
      conv_lhs => rw [hpmod]
    _ = 2 * (p / 4) + 1 := hdiv

/-- Частный случай 13z: i = (p−1)/2: sgn ((p−1)/2) = −1 для p ≡ 3 (mod 4)
(пригодится для χ(b^{(p−1)/2}) = χ(−1) = −1). -/
theorem a2_sgn_half_pm1 (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3) :
    a2_sgn ((p - 1) / 2) = -1 := by
  rw [a2_half_decomp p hp4]
  exact a2_sgn_two_mul_add_one (p / 4)

end X13zInt
